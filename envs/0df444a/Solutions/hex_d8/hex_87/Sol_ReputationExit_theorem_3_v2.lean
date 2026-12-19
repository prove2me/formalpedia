-- Prove2me | solution 1 for ReputationExit.theorem_3_v2
-- status  : ACCEPTED   (disprove)
-- author  : @Shuze Chen
-- created : 2026-12-18T17:07:22.547453+00:00
-- url     : https://prove2.me/submissions/d98b4418-41c7-4fe8-8ca8-afe4980166d5

import Definitions.hex_6a.hex_b2.Def_ReputationExit_ChainStore
import Definitions.hex_23.hex_cc.Def_ReputationExit_Discounted

set_option autoImplicit false



namespace ReputationExit.ValueAux

open Filter Topology Finset

lemma pmf_summable {C : Type*} (τ : PMF C) : Summable (fun c => (τ c).toReal) :=
  ENNReal.summable_toReal (by simp [PMF.tsum_coe])

lemma pmf_tsum_toReal {C : Type*} (τ : PMF C) : ∑' c, (τ c).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq (fun c => PMF.apply_ne_top τ c), PMF.tsum_coe]; simp

lemma w_summable {C : Type*} (τ : PMF C) (g : C → ℝ) (K : ℝ) (hg : ∀ c, |g c| ≤ K) :
    Summable (fun c => (τ c).toReal * g c) :=
  Summable.of_norm_bounded ((pmf_summable τ).mul_right K) (fun c => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_left (hg c) ENNReal.toReal_nonneg)

lemma w_const {C : Type*} (τ : PMF C) (k : ℝ) : ∑' c, (τ c).toReal * k = k := by
  rw [(pmf_summable τ).tsum_mul_right, pmf_tsum_toReal, one_mul]

lemma w_mono {C : Type*} (τ : PMF C) (g g' : C → ℝ) (K K' : ℝ) (hg : ∀ c, |g c| ≤ K)
    (hg' : ∀ c, |g' c| ≤ K') (hle : ∀ c, g c ≤ g' c) :
    ∑' c, (τ c).toReal * g c ≤ ∑' c, (τ c).toReal * g' c :=
  Summable.tsum_le_tsum (fun c => mul_le_mul_of_nonneg_left (hle c) ENNReal.toReal_nonneg)
    (w_summable τ g K hg) (w_summable τ g' K' hg')

lemma w_le_const {C : Type*} (τ : PMF C) (g : C → ℝ) (K k : ℝ) (hg : ∀ c, |g c| ≤ K)
    (hle : ∀ c, g c ≤ k) : ∑' c, (τ c).toReal * g c ≤ k := by
  calc _ ≤ ∑' c, (τ c).toReal * k := w_mono τ g (fun _ => k) K |k| hg (fun _ => le_refl _) hle
    _ = k := w_const τ k

lemma const_le_w {C : Type*} (τ : PMF C) (g : C → ℝ) (K k : ℝ) (hg : ∀ c, |g c| ≤ K)
    (hle : ∀ c, k ≤ g c) : k ≤ ∑' c, (τ c).toReal * g c := by
  calc k = ∑' c, (τ c).toReal * k := (w_const τ k).symm
    _ ≤ _ := w_mono τ (fun _ => k) g |k| K (fun _ => le_refl _) hg hle

lemma w_abs_le {C : Type*} (τ : PMF C) (g : C → ℝ) (K : ℝ) (hg : ∀ c, |g c| ≤ K) :
    |∑' c, (τ c).toReal * g c| ≤ K := by
  rw [abs_le]; constructor
  · exact const_le_w τ g K (-K) hg (fun c => (abs_le.mp (hg c)).1)
  · exact w_le_const τ g K K hg (fun c => (abs_le.mp (hg c)).2)

lemma w_add {C : Type*} (τ : PMF C) (g g' : C → ℝ) (K K' : ℝ) (hg : ∀ c, |g c| ≤ K)
    (hg' : ∀ c, |g' c| ≤ K') :
    ∑' c, (τ c).toReal * (g c + g' c) = ∑' c, (τ c).toReal * g c + ∑' c, (τ c).toReal * g' c := by
  simp_rw [mul_add]; exact (w_summable τ g K hg).tsum_add (w_summable τ g' K' hg')

lemma w_pure {C : Type*} (c0 : C) (g : C → ℝ) : ∑' c, ((PMF.pure c0) c).toReal * g c = g c0 := by
  rw [tsum_eq_single c0]
  · simp
  · intro c hc; simp [PMF.pure_apply, hc]

variable {R Y : Type*} [Fintype Y] (E : Env R Y)

/-- Standing bounds on an environment used by the value estimates. -/
structure Bounds (δ q B : ℝ) : Prop where
  hδ : 0 ≤ δ
  hq : 0 ≤ q
  hB : 0 ≤ B
  hss : ∀ r c y, 0 ≤ E.survSig r c y
  hsum : ∀ r c, ∑ y, E.survSig r c y ≤ q
  hpay : ∀ r c, |E.pay r c| ≤ B

lemma depth_succ (δ : ℝ) (τ : E.History → PMF E.C) (σS : E.History → R) (t : ℕ)
    (h : E.History) :
    E.depthValue δ τ σS (t + 1) h = δ * ∑' c, (τ h c).toReal *
      ∑ y, E.survSig (σS h) c y * E.depthValue δ τ σS t (h ++ [(y, c)]) := by
  simp only [Env.depthValue, Finset.mul_sum, mul_assoc]

lemma sum_ss_abs {δ q B : ℝ} (hb : Bounds E δ q B) (r : R) (c : E.C) (g : Y → ℝ) (K : ℝ)
    (hK : 0 ≤ K) (hg : ∀ y, |g y| ≤ K) : |∑ y, E.survSig r c y * g y| ≤ q * K := by
  calc |∑ y, E.survSig r c y * g y| ≤ ∑ y, |E.survSig r c y * g y| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ y, E.survSig r c y * K := by
        apply Finset.sum_le_sum; intro y _
        rw [abs_mul, abs_of_nonneg (hb.hss r c y)]
        exact mul_le_mul_of_nonneg_left (hg y) (hb.hss r c y)
    _ = (∑ y, E.survSig r c y) * K := by rw [Finset.sum_mul]
    _ ≤ q * K := mul_le_mul_of_nonneg_right (hb.hsum r c) hK

lemma depth_abs_le {δ q B : ℝ} (hb : Bounds E δ q B) (τ : E.History → PMF E.C)
    (σS : E.History → R) : ∀ t h, |E.depthValue δ τ σS t h| ≤ B * (δ * q) ^ t := by
  intro t
  induction t with
  | zero =>
    intro h
    simp only [Env.depthValue, Env.stageValue, pow_zero, mul_one]
    exact w_abs_le (τ h) _ B (fun c => hb.hpay _ c)
  | succ t ih =>
    intro h
    rw [depth_succ, abs_mul, abs_of_nonneg hb.hδ]
    have hK : 0 ≤ B * (δ * q) ^ t := mul_nonneg hb.hB (pow_nonneg (mul_nonneg hb.hδ hb.hq) _)
    have := w_abs_le (τ h)
      (fun c => ∑ y, E.survSig (σS h) c y * E.depthValue δ τ σS t (h ++ [(y, c)]))
      (q * (B * (δ * q) ^ t))
      (fun c => sum_ss_abs E hb (σS h) c (fun y => E.depthValue δ τ σS t (h ++ [(y, c)])) _ hK
        (fun y => ih _))
    calc δ * |_| ≤ δ * (q * (B * (δ * q) ^ t)) := mul_le_mul_of_nonneg_left this hb.hδ
      _ = B * (δ * q) ^ (t + 1) := by ring

/-- Partial sums of the continuation value. -/
noncomputable def psum (δ : ℝ) (τ : E.History → PMF E.C) (σS : E.History → R) (T : ℕ)
    (h : E.History) : ℝ :=
  ∑ t ∈ Finset.range T, E.depthValue δ τ σS t h

lemma psum_abs_le {δ q B : ℝ} (hb : Bounds E δ q B) (τ : E.History → PMF E.C)
    (σS : E.History → R) (T : ℕ) (h : E.History) :
    |psum E δ τ σS T h| ≤ ∑ t ∈ Finset.range T, B * (δ * q) ^ t :=
  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => depth_abs_le E hb τ σS t h)

lemma psum_succ {δ q B : ℝ} (hb : Bounds E δ q B) (τ : E.History → PMF E.C)
    (σS : E.History → R) (T : ℕ) (h : E.History) :
    psum E δ τ σS (T + 1) h = ∑' c, (τ h c).toReal * (E.pay (σS h) c +
      δ * ∑ y, E.survSig (σS h) c y * psum E δ τ σS T (h ++ [(y, c)])) := by
  set M : ℝ := ∑ t ∈ Finset.range T, B * (δ * q) ^ t
  have hM : 0 ≤ M := Finset.sum_nonneg fun t _ =>
    mul_nonneg hb.hB (pow_nonneg (mul_nonneg hb.hδ hb.hq) _)
  have hpb : ∀ c, |E.pay (σS h) c| ≤ B := fun c => hb.hpay _ c
  have hrest : ∀ c, |δ * ∑ y, E.survSig (σS h) c y * psum E δ τ σS T (h ++ [(y, c)])|
      ≤ δ * (q * M) := fun c => by
    rw [abs_mul, abs_of_nonneg hb.hδ]
    exact mul_le_mul_of_nonneg_left (sum_ss_abs E hb _ c
      (fun y => psum E δ τ σS T (h ++ [(y, c)])) M hM
      (fun y => psum_abs_le E hb τ σS T _)) hb.hδ
  rw [w_add (τ h) _ _ B (δ * (q * M)) hpb hrest]
  unfold psum
  rw [Finset.sum_range_succ']
  simp only [depth_succ]
  rw [add_comm]
  congr 1
  have hsum : ∀ x ∈ Finset.range T, Summable (fun c => (τ h c).toReal *
      ∑ y, E.survSig (σS h) c y * E.depthValue δ τ σS x (h ++ [(y, c)])) := fun x _ =>
    w_summable (τ h) _ (q * (B * (δ * q) ^ x)) (fun c => sum_ss_abs E hb (σS h) c
      (fun y => E.depthValue δ τ σS x (h ++ [(y, c)])) _
      (mul_nonneg hb.hB (pow_nonneg (mul_nonneg hb.hδ hb.hq) _))
      (fun y => depth_abs_le E hb τ σS x _))
  rw [← Finset.mul_sum, ← Summable.tsum_finsetSum hsum, ← tsum_mul_left]
  congr 1; funext c
  rw [← Finset.mul_sum]
  have : ∑ y, E.survSig (σS h) c y * ∑ t ∈ range T, E.depthValue δ τ σS t (h ++ [(y, c)]) =
      ∑ x ∈ range T, ∑ y, E.survSig (σS h) c y * E.depthValue δ τ σS x (h ++ [(y, c)]) := by
    simp_rw [Finset.mul_sum]; exact Finset.sum_comm
  rw [this]; ring

lemma bell_abs {δ q B : ℝ} (hb : Bounds E δ q B) (r : R) (W : E.History → ℝ) (h : E.History)
    (K : ℝ) (hK : 0 ≤ K) (hW : ∀ h', |W h'| ≤ K) (c : E.C) :
    |E.pay r c + δ * ∑ y, E.survSig r c y * W (h ++ [(y, c)])| ≤ B + δ * (q * K) := by
  refine (abs_add_le _ _).trans (add_le_add (hb.hpay r c) ?_)
  rw [abs_mul, abs_of_nonneg hb.hδ]
  exact mul_le_mul_of_nonneg_left (sum_ss_abs E hb r c _ K hK (fun y => hW _)) hb.hδ

lemma psum_le_V {δ q B : ℝ} (hb : Bounds E δ q B) (τ : E.History → PMF E.C)
    (σS : E.History → R) (V : E.History → ℝ) (K : ℝ) (hK : 0 ≤ K) (hV : ∀ h, |V h| ≤ K)
    (hbell : ∀ h, ∑' c, (τ h c).toReal * (E.pay (σS h) c +
      δ * ∑ y, E.survSig (σS h) c y * V (h ++ [(y, c)])) ≤ V h) :
    ∀ T h, psum E δ τ σS T h ≤ V h + K * (δ * q) ^ T := by
  have hdq : 0 ≤ δ * q := mul_nonneg hb.hδ hb.hq
  intro T
  induction T with
  | zero => intro h; simp [psum]; linarith [(abs_le.mp (hV h)).1]
  | succ T ih =>
    intro h
    rw [psum_succ E hb]
    set k := K * (δ * q) ^ T
    have hk : 0 ≤ k := mul_nonneg hK (pow_nonneg hdq _)
    set M : ℝ := ∑ t ∈ Finset.range T, B * (δ * q) ^ t
    have hM : 0 ≤ M := Finset.sum_nonneg fun t _ => mul_nonneg hb.hB (pow_nonneg hdq _)
    have hVk : ∀ h', |V h' + k| ≤ K + k := fun h' =>
      (abs_add_le _ _).trans (add_le_add (hV h') (abs_of_nonneg hk).le)
    have h1 := w_mono (τ h) _ _ (B + δ * (q * M)) (B + δ * (q * (K + k)))
      (bell_abs E hb (σS h) (psum E δ τ σS T) h M hM (fun h' => psum_abs_le E hb τ σS T h'))
      (bell_abs E hb (σS h) (fun h' => V h' + k) h (K + k) (add_nonneg hK hk) hVk)
      (fun c => by
        gcongr with y _
        · exact hb.hδ
        · exact hb.hss _ _ _
        · exact ih _)
    refine h1.trans ?_
    have hsplit : ∀ c, E.pay (σS h) c + δ * ∑ y, E.survSig (σS h) c y * (V (h ++ [(y, c)]) + k)
        = (E.pay (σS h) c + δ * ∑ y, E.survSig (σS h) c y * V (h ++ [(y, c)])) +
          δ * ((∑ y, E.survSig (σS h) c y) * k) := fun c => by
      simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul]; ring
    simp_rw [hsplit]
    have hkb : ∀ c, |δ * ((∑ y, E.survSig (σS h) c y) * k)| ≤ δ * (q * k) := fun c => by
      rw [abs_mul, abs_of_nonneg hb.hδ, abs_mul, abs_of_nonneg hk,
        abs_of_nonneg (Finset.sum_nonneg fun y _ => hb.hss _ _ _)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hb.hsum _ _) hk) hb.hδ
    rw [w_add (τ h) _ _ (B + δ * (q * K)) (δ * (q * k))
      (bell_abs E hb (σS h) V h K hK hV) hkb]
    have h2 := w_le_const (τ h) _ (δ * (q * k)) (δ * (q * k)) hkb
      (fun c => le_trans (le_abs_self _) (hkb c))
    have h3 := hbell h
    have : δ * (q * k) = K * (δ * q) ^ (T + 1) := by simp only [k]; ring
    linarith

lemma V_le_psum {δ q B : ℝ} (hb : Bounds E δ q B) (τ : E.History → PMF E.C)
    (σS : E.History → R) (V : E.History → ℝ) (K : ℝ) (hK : 0 ≤ K) (hV : ∀ h, |V h| ≤ K)
    (hbell : ∀ h, V h ≤ ∑' c, (τ h c).toReal * (E.pay (σS h) c +
      δ * ∑ y, E.survSig (σS h) c y * V (h ++ [(y, c)]))) :
    ∀ T h, V h - K * (δ * q) ^ T ≤ psum E δ τ σS T h := by
  have hdq : 0 ≤ δ * q := mul_nonneg hb.hδ hb.hq
  intro T
  induction T with
  | zero => intro h; simp [psum]; linarith [(abs_le.mp (hV h)).2]
  | succ T ih =>
    intro h
    rw [psum_succ E hb]
    set k := K * (δ * q) ^ T
    have hk : 0 ≤ k := mul_nonneg hK (pow_nonneg hdq _)
    set M : ℝ := ∑ t ∈ Finset.range T, B * (δ * q) ^ t
    have hM : 0 ≤ M := Finset.sum_nonneg fun t _ => mul_nonneg hb.hB (pow_nonneg hdq _)
    have hVk : ∀ h', |V h' - k| ≤ K + k := fun h' =>
      (abs_sub _ _).trans (add_le_add (hV h') (abs_of_nonneg hk).le)
    have h1 := w_mono (τ h) _ _ (B + δ * (q * (K + k))) (B + δ * (q * M))
      (bell_abs E hb (σS h) (fun h' => V h' - k) h (K + k) (add_nonneg hK hk) hVk)
      (bell_abs E hb (σS h) (psum E δ τ σS T) h M hM (fun h' => psum_abs_le E hb τ σS T h'))
      (fun c => by
        gcongr with y _
        · exact hb.hδ
        · exact hb.hss _ _ _
        · exact ih _)
    refine le_trans ?_ h1
    have hsplit : ∀ c, E.pay (σS h) c + δ * ∑ y, E.survSig (σS h) c y * (V (h ++ [(y, c)]) - k)
        = (E.pay (σS h) c + δ * ∑ y, E.survSig (σS h) c y * V (h ++ [(y, c)])) +
          (-(δ * ((∑ y, E.survSig (σS h) c y) * k))) := fun c => by
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]; ring
    simp_rw [hsplit]
    have hkb : ∀ c, |-(δ * ((∑ y, E.survSig (σS h) c y) * k))| ≤ δ * (q * k) := fun c => by
      rw [abs_neg, abs_mul, abs_of_nonneg hb.hδ, abs_mul, abs_of_nonneg hk,
        abs_of_nonneg (Finset.sum_nonneg fun y _ => hb.hss _ _ _)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hb.hsum _ _) hk) hb.hδ
    rw [w_add (τ h) _ _ (B + δ * (q * K)) (δ * (q * k))
      (bell_abs E hb (σS h) V h K hK hV) hkb]
    have h2 := const_le_w (τ h) _ (δ * (q * k)) (-(δ * (q * k))) hkb
      (fun c => by have := hkb c; rw [abs_le] at this; exact this.1)
    have h3 := hbell h
    have : δ * (q * k) = K * (δ * q) ^ (T + 1) := by simp only [k]; ring
    linarith

lemma depth_summable {δ q B : ℝ} (hb : Bounds E δ q B) (hdq : δ * q < 1)
    (τ : E.History → PMF E.C) (σS : E.History → R) (h : E.History) :
    Summable (fun t => E.depthValue δ τ σS t h) :=
  Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (mul_nonneg hb.hδ hb.hq) hdq).mul_left B)
    (fun t => by rw [Real.norm_eq_abs]; exact depth_abs_le E hb τ σS t h)

lemma psum_tendsto {δ q B : ℝ} (hb : Bounds E δ q B) (hdq : δ * q < 1)
    (τ : E.History → PMF E.C) (σS : E.History → R) (h : E.History) :
    Tendsto (fun T => psum E δ τ σS T h) atTop (𝓝 (E.contValue δ τ σS h)) :=
  (depth_summable E hb hdq τ σS h).hasSum.tendsto_sum_nat

/-- Verification theorem (upper bound): a bounded supersolution of the Bellman equation bounds
the continuation value. -/
theorem cont_le_V {δ q B : ℝ} (hb : Bounds E δ q B) (hdq : δ * q < 1)
    (τ : E.History → PMF E.C) (σS : E.History → R) (V : E.History → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hV : ∀ h, |V h| ≤ K)
    (hbell : ∀ h, ∑' c, (τ h c).toReal * (E.pay (σS h) c +
      δ * ∑ y, E.survSig (σS h) c y * V (h ++ [(y, c)])) ≤ V h) (h : E.History) :
    E.contValue δ τ σS h ≤ V h := by
  have hlim : Tendsto (fun T : ℕ => V h + K * (δ * q) ^ T) atTop (𝓝 (V h + K * 0)) :=
    tendsto_const_nhds.add ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (mul_nonneg hb.hδ hb.hq) hdq).const_mul K)
  rw [mul_zero, add_zero] at hlim
  exact le_of_tendsto_of_tendsto' (psum_tendsto E hb hdq τ σS h) hlim
    (fun T => psum_le_V E hb τ σS V K hK hV hbell T h)

/-- Verification theorem (lower bound). -/
theorem V_le_cont {δ q B : ℝ} (hb : Bounds E δ q B) (hdq : δ * q < 1)
    (τ : E.History → PMF E.C) (σS : E.History → R) (V : E.History → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hV : ∀ h, |V h| ≤ K)
    (hbell : ∀ h, V h ≤ ∑' c, (τ h c).toReal * (E.pay (σS h) c +
      δ * ∑ y, E.survSig (σS h) c y * V (h ++ [(y, c)]))) (h : E.History) :
    V h ≤ E.contValue δ τ σS h := by
  have hlim : Tendsto (fun T : ℕ => V h - K * (δ * q) ^ T) atTop (𝓝 (V h - K * 0)) :=
    tendsto_const_nhds.sub ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (mul_nonneg hb.hδ hb.hq) hdq).const_mul K)
  rw [mul_zero, sub_zero] at hlim
  exact le_of_tendsto_of_tendsto' hlim (psum_tendsto E hb hdq τ σS h)
    (fun T => V_le_psum E hb τ σS V K hK hV hbell T h)

lemma psum_abs_le' {δ q B : ℝ} (hb : Bounds E δ q B) (hdq : δ * q < 1)
    (τ : E.History → PMF E.C) (σS : E.History → R) (T : ℕ) (h : E.History) :
    |psum E δ τ σS T h| ≤ ∑' t : ℕ, B * (δ * q) ^ t := by
  refine (psum_abs_le E hb τ σS T h).trans ?_
  exact Summable.sum_le_tsum _ (fun t _ => mul_nonneg hb.hB (pow_nonneg (mul_nonneg hb.hδ hb.hq) _))
    ((summable_geometric_of_lt_one (mul_nonneg hb.hδ hb.hq) hdq).mul_left B)

lemma cont_abs_le {δ q B : ℝ} (hb : Bounds E δ q B) (hdq : δ * q < 1)
    (τ : E.History → PMF E.C) (σS : E.History → R) (h : E.History) :
    |E.contValue δ τ σS h| ≤ ∑' t : ℕ, B * (δ * q) ^ t := by
  have hlim := psum_tendsto E hb hdq τ σS h
  have := (continuous_abs.tendsto _).comp hlim
  exact le_of_tendsto' this (fun T => psum_abs_le' E hb hdq τ σS T h)

/-- Bellman decomposition of the continuation value. -/
theorem cont_eq {δ q B : ℝ} (hb : Bounds E δ q B) (hdq : δ * q < 1)
    (τ : E.History → PMF E.C) (σS : E.History → R) (h : E.History) :
    E.contValue δ τ σS h = ∑' c, (τ h c).toReal * (E.pay (σS h) c +
      δ * ∑ y, E.survSig (σS h) c y * E.contValue δ τ σS (h ++ [(y, c)])) := by
  set M := ∑' t : ℕ, B * (δ * q) ^ t
  have hM : 0 ≤ M := tsum_nonneg fun t => mul_nonneg hb.hB (pow_nonneg (mul_nonneg hb.hδ hb.hq) _)
  have h1 : Tendsto (fun T => psum E δ τ σS (T + 1) h) atTop (𝓝 (E.contValue δ τ σS h)) :=
    (psum_tendsto E hb hdq τ σS h).comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun T => psum E δ τ σS (T + 1) h) atTop (𝓝 (∑' c, (τ h c).toReal *
      (E.pay (σS h) c + δ * ∑ y, E.survSig (σS h) c y * E.contValue δ τ σS (h ++ [(y, c)])))) := by
    simp_rw [psum_succ E hb]
    apply tendsto_tsum_of_dominated_convergence (bound := fun c => (τ h c).toReal * (B + δ * (q * M)))
      ((pmf_summable (τ h)).mul_right _)
    · intro c
      apply Tendsto.const_mul
      apply Tendsto.const_add
      apply Tendsto.const_mul
      apply tendsto_finsetSum
      intro y _
      exact (psum_tendsto E hb hdq τ σS _).const_mul _
    · apply Eventually.of_forall
      intro T c
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      exact mul_le_mul_of_nonneg_left (bell_abs E hb (σS h) (psum E δ τ σS T) h M hM
        (fun h' => psum_abs_le' E hb hdq τ σS T h') c) ENNReal.toReal_nonneg
  exact tendsto_nhds_unique h1 h2



lemma depth_congr_ext (δ : ℝ) (τ τ' : E.History → PMF E.C) (σS : E.History → R) (h : E.History)
    (hτ : ∀ g, τ (h ++ g) = τ' (h ++ g)) :
    ∀ t g, E.depthValue δ τ σS t (h ++ g) = E.depthValue δ τ' σS t (h ++ g) := by
  intro t
  induction t with
  | zero => intro g; simp only [Env.depthValue, Env.stageValue, hτ g]
  | succ t ih =>
    intro g
    simp only [Env.depthValue, hτ g]
    congr 1; congr 1; funext c; congr 1; funext y
    rw [List.append_assoc, ih]

lemma cont_congr_ext (δ : ℝ) (τ τ' : E.History → PMF E.C) (σS : E.History → R) (h : E.History)
    (hτ : ∀ g, τ (h ++ g) = τ' (h ++ g)) :
    E.contValue δ τ σS h = E.contValue δ τ' σS h := by
  unfold Env.contValue
  have := depth_congr_ext E δ τ τ' σS h hτ
  congr 1; funext t; simpa using this t []

/-- Lemma 1: consistency forces the belief `1` after any action other than `cstar`. -/
lemma belief_one (cstar : E.C) (p : ℝ) (hp : 0 < p) (σ : E.Strategy) (μ : E.History → ℝ)
    (hc : E.IsConsistent cstar p σ μ) (h : E.History) (hh : ∃ yc ∈ h, yc.2 ≠ cstar) :
    μ h = 1 := by
  obtain ⟨yc, hyc, hne⟩ := hh
  obtain ⟨τn, hpos, -, hlim⟩ := hc
  have hcom : E.actionLik (Env.committed cstar) h = 0 := by
    obtain ⟨s, hs⟩ := List.mem_iff_get.mp hyc
    unfold Env.actionLik
    apply Finset.prod_eq_zero (Finset.mem_univ s)
    simp only [Env.committed, hs]
    rw [PMF.pure_apply, if_neg hne]
    simp
  have hL : ∀ k, 0 < E.actionLik (τn k) h := by
    intro k
    unfold Env.actionLik
    apply Finset.prod_pos
    intro s _
    exact ENNReal.toReal_pos (hpos k _ _).ne' (PMF.apply_ne_top _ _)
  have hconst : ∀ k, E.actionPosterior p (τn k) cstar h = 1 := by
    intro k
    unfold Env.actionPosterior
    rw [hcom, mul_zero, add_zero]
    exact div_self (mul_pos hp (hL k)).ne'
  have := hlim h
  simp only [hconst] at this
  exact (tendsto_nhds_unique this tendsto_const_nhds)

lemma cont_nonneg {δ q B : ℝ} (hb : Bounds E δ q B) (hdq : δ * q < 1)
    (hpay : ∀ r c, 0 ≤ E.pay r c) (τ : E.History → PMF E.C) (σS : E.History → R)
    (h : E.History) : 0 ≤ E.contValue δ τ σS h := by
  have := V_le_cont E hb hdq τ σS (fun _ => 0) 0 le_rfl (fun _ => by simp)
    (fun h => by
      simp only [mul_zero, Finset.sum_const_zero, add_zero]
      exact const_le_w (τ h) _ B 0 (fun c => hb.hpay _ c) (fun c => hpay _ c)) h
  simpa using this


lemma depth_shift (δ : ℝ) (τ τ' : E.History → PMF E.C) (σS σS' : E.History → R)
    (h h' : E.History) (hτ : ∀ g, τ (h ++ g) = τ' (h' ++ g))
    (hs : ∀ g, σS (h ++ g) = σS' (h' ++ g)) :
    ∀ t g, E.depthValue δ τ σS t (h ++ g) = E.depthValue δ τ' σS' t (h' ++ g) := by
  intro t
  induction t with
  | zero => intro g; simp only [Env.depthValue, Env.stageValue, hτ g, hs g]
  | succ t ih =>
    intro g
    simp only [Env.depthValue, hτ g, hs g]
    congr 1; congr 1; funext c; congr 1; funext y
    rw [List.append_assoc, List.append_assoc, ih]

lemma cont_shift (δ : ℝ) (τ τ' : E.History → PMF E.C) (σS σS' : E.History → R)
    (h h' : E.History) (hτ : ∀ g, τ (h ++ g) = τ' (h' ++ g))
    (hs : ∀ g, σS (h ++ g) = σS' (h' ++ g)) :
    E.contValue δ τ σS h = E.contValue δ τ' σS' h' := by
  unfold Env.contValue
  have := depth_shift E δ τ τ' σS σS' h h' hτ hs
  congr 1; funext t; simpa using this t []


end ReputationExit.ValueAux



namespace ReputationExit.RV

open Filter Topology ReputationExit.ValueAux

noncomputable section

variable {R : Type*} (E : Env R Unit) (cs : E.C)

/-! ## Small helpers -/

def eps (n : ℕ) : ℝ := 1 / 2 * (1 / ((n : ℝ) + 1))

lemma eps_pos (n : ℕ) : 0 < eps n := by unfold eps; positivity
lemma eps_le (n : ℕ) : eps n ≤ 1 / 2 := by
  unfold eps
  have : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  linarith
lemma eps_tendsto : Tendsto eps atTop (𝓝 0) := by
  have := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (1 / 2 : ℝ)
  rw [mul_zero] at this; exact this

lemma clip_eq (β : ℝ) (h0 : 0 ≤ β) (h1 : β ≤ 1) : clip01 β = β := by
  unfold clip01; rw [min_eq_right h1, max_eq_right h0]

lemma coin_true' (β : ℝ) : (coin β true) = ENNReal.ofReal (clip01 β) := rfl
lemma coin_false' (β : ℝ) : (coin β false) = ENNReal.ofReal (1 - clip01 β) := rfl

lemma mixTwo_left' {C : Set ℝ} (β : ℝ) (h0 : 0 ≤ β) (h1 : β ≤ 1) (c d : C) (hcd : c ≠ d) :
    mixTwo β c d c = ENNReal.ofReal β := by
  unfold mixTwo
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  simp [hcd, coin_true', coin_false', clip_eq β h0 h1]

lemma mixTwo_right' {C : Set ℝ} (β : ℝ) (h0 : 0 ≤ β) (h1 : β ≤ 1) (c d : C) (hcd : c ≠ d) :
    mixTwo β c d d = ENNReal.ofReal (1 - β) := by
  unfold mixTwo
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  simp [hcd.symm, coin_true', coin_false', clip_eq β h0 h1]

/-! ## Revealed histories -/

/-- A history is revealed if it contains an action other than `cs`. -/
def Rev (h : E.History) : Prop := ∃ x ∈ h, x.2 ≠ cs

variable {E cs}

lemma rev_append (hz : E.zero ≠ cs) (hC : ∀ c : E.C, c = E.zero ∨ c = cs) (h : E.History)
    (c : E.C) : Rev E cs (h ++ [((), c)]) ↔ Rev E cs h ∨ c = E.zero := by
  unfold Rev
  constructor
  · rintro ⟨x, hx, hne⟩
    rcases List.mem_append.1 hx with hx | hx
    · exact Or.inl ⟨x, hx, hne⟩
    · rw [List.mem_singleton] at hx; subst hx
      right; rcases hC c with h' | h'
      · exact h'
      · exact absurd h' hne
  · rintro (⟨x, hx, hne⟩ | rfl)
    · exact ⟨x, List.mem_append_left _ hx, hne⟩
    · exact ⟨((), E.zero), by simp, hz⟩

lemma not_rev_nil : ¬ Rev E cs [] := by simp [Rev]

lemma get_cs {h : E.History} (hh : ¬ Rev E cs h) (s : Fin h.length) : (h.get s).2 = cs := by
  by_contra hne; exact hh ⟨h.get s, List.get_mem _ _, hne⟩

/-! ## Trembles -/

variable (E cs)

/-- The tremble: `0` with probability `1 - ε_n`, `cs` with probability `ε_n`. -/
def tr (n : ℕ) : E.History → PMF E.C := fun _ => mixTwo (1 - eps n) E.zero cs

variable {E cs}

lemma b0 (n : ℕ) : 0 ≤ 1 - eps n := by linarith [eps_le n]
lemma b1 (n : ℕ) : 1 - eps n ≤ 1 := by linarith [eps_pos n]

lemma tr_val (hz : E.zero ≠ cs) (hC : ∀ c : E.C, c = E.zero ∨ c = cs) (n : ℕ) (h : E.History)
    (c : E.C) : (tr E cs n h c).toReal = if c = E.zero then 1 - eps n else eps n := by
  unfold tr
  rcases hC c with rfl | rfl
  · rw [mixTwo_left' _ (b0 n) (b1 n) _ _ hz, ENNReal.toReal_ofReal (b0 n), if_pos rfl]
  · rw [mixTwo_right' _ (b0 n) (b1 n) _ _ hz, ENNReal.toReal_ofReal (by linarith [b1 n]),
      if_neg (Ne.symm hz)]
    ring

lemma tr_pos (hz : E.zero ≠ cs) (hC : ∀ c : E.C, c = E.zero ∨ c = cs) (n : ℕ) (h : E.History)
    (c : E.C) : 0 < tr E cs n h c := by
  have : 0 < (tr E cs n h c).toReal := by
    rw [tr_val hz hC]; split_ifs <;> linarith [eps_pos n, eps_le n]
  exact (ENNReal.toReal_pos_iff.mp this).1

lemma tr_le_one (hz : E.zero ≠ cs) (hC : ∀ c : E.C, c = E.zero ∨ c = cs) (n : ℕ)
    (h : E.History) (c : E.C) : (tr E cs n h c).toReal ≤ 1 := by
  rw [tr_val hz hC]; split_ifs <;> linarith [eps_pos n, eps_le n]

lemma lik_pos (hz : E.zero ≠ cs) (hC : ∀ c : E.C, c = E.zero ∨ c = cs) (n : ℕ)
    (h : E.History) : 0 < E.actionLik (tr E cs n) h := by
  unfold Env.actionLik
  exact Finset.prod_pos fun s _ =>
    ENNReal.toReal_pos (tr_pos hz hC n _ _).ne' (PMF.apply_ne_top _ _)

lemma lik_committed_rev {h : E.History} (hr : Rev E cs h) :
    E.actionLik (Env.committed cs) h = 0 := by
  obtain ⟨x, hx, hne⟩ := hr
  obtain ⟨s, hs⟩ := List.mem_iff_get.mp hx
  unfold Env.actionLik
  apply Finset.prod_eq_zero (Finset.mem_univ s)
  simp only [Env.committed, hs]
  rw [PMF.pure_apply, if_neg hne]; simp

lemma lik_committed_clean {h : E.History} (hr : ¬ Rev E cs h) :
    E.actionLik (Env.committed cs) h = 1 := by
  unfold Env.actionLik
  apply Finset.prod_eq_one
  intro s _
  have := get_cs hr s
  simp only [List.get_eq_getElem] at this
  simp [Env.committed, this]

lemma lik_tr_small (hz : E.zero ≠ cs) (hC : ∀ c : E.C, c = E.zero ∨ c = cs) (n : ℕ)
    {h : E.History} (hr : ¬ Rev E cs h) (hne : h ≠ []) :
    E.actionLik (tr E cs n) h ≤ eps n := by
  have hpos : 0 < h.length := List.length_pos_iff.mpr hne
  unfold Env.actionLik
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨0, hpos⟩ : Fin h.length))]
  have hf : (tr E cs n (h.take (⟨0, hpos⟩ : Fin h.length)) (h.get ⟨0, hpos⟩).2).toReal
      = eps n := by
    rw [tr_val hz hC, get_cs hr, if_neg (Ne.symm hz)]
  rw [hf]
  have hrest : ∏ s ∈ Finset.univ.erase (⟨0, hpos⟩ : Fin h.length),
      (tr E cs n (h.take s) (h.get s).2).toReal ≤ 1 :=
    Finset.prod_le_one (fun s _ => ENNReal.toReal_nonneg) (fun s _ => tr_le_one hz hC n _ _)
  nlinarith [eps_pos n]

lemma lik_pure_zero_clean (hz : E.zero ≠ cs) {h : E.History} (hr : ¬ Rev E cs h)
    (hne : h ≠ []) : E.actionLik (fun _ => PMF.pure E.zero) h = 0 := by
  have hpos : 0 < h.length := List.length_pos_iff.mpr hne
  unfold Env.actionLik
  apply Finset.prod_eq_zero (Finset.mem_univ ⟨0, hpos⟩)
  simp only [get_cs hr]
  rw [PMF.pure_apply, if_neg (Ne.symm hz)]; simp

/-! ## Beliefs -/

variable (E cs)

open Classical in
/-- Beliefs of the revealing profile: `1` after a revealing action, `p` at the root, `0` after
a nonempty record of `cs`. -/
def mu (p : ℝ) (h : E.History) : ℝ := if Rev E cs h then 1 else if h = [] then p else 0

variable {E cs}

lemma histProb_eq (hsig : ∀ r c y, E.sig r c y = 1) (τ : E.History → PMF E.C)
    (σS : E.History → R) (h : E.History) : E.histProb τ σS h = E.actionLik τ h := by
  unfold Env.histProb Env.stepProb Env.actionLik; simp [hsig]

lemma consistent (hz : E.zero ≠ cs) (hC : ∀ c : E.C, c = E.zero ∨ c = cs) {p : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (σ : E.Strategy) (hσ : ∀ g, σ.long g = PMF.pure E.zero) :
    E.IsConsistent cs p σ (mu E cs p) := by
  refine ⟨tr E cs, fun n g c => tr_pos hz hC n g c, fun g c => ?_, fun g => ?_⟩
  · rw [hσ]
    simp_rw [tr_val hz hC]
    by_cases hc : c = E.zero
    · simp only [hc, if_true, PMF.pure_apply, ENNReal.toReal_one]
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub eps_tendsto
    · simp only [hc, if_false, PMF.pure_apply, ENNReal.toReal_zero]
      exact eps_tendsto
  · by_cases hr : Rev E cs g
    · have : ∀ n, E.actionPosterior p (tr E cs n) cs g = 1 := fun n => by
        unfold Env.actionPosterior
        rw [lik_committed_rev hr, mul_zero, add_zero]
        exact div_self (mul_pos hp.1 (lik_pos hz hC n g)).ne'
      simp only [this, mu, hr, if_true]; exact tendsto_const_nhds
    · have hpost : ∀ n, E.actionPosterior p (tr E cs n) cs g =
          p * E.actionLik (tr E cs n) g / (p * E.actionLik (tr E cs n) g + (1 - p)) := fun n => by
        unfold Env.actionPosterior; rw [lik_committed_clean hr, mul_one]
      simp only [hpost]
      by_cases hne : g = []
      · subst hne
        simp only [mu, hr, if_false, if_true]
        simp [Env.actionLik]
      · simp only [mu, hr, hne, if_false]
        have h1p : 0 < 1 - p := by linarith [hp.2]
        apply squeeze_zero (fun n => ?_) (fun n => ?_)
          ((eps_tendsto.const_mul (p / (1 - p))).trans (by simp))
        · have := lik_pos hz hC n g; have := hp.1; positivity
        · have h1 := lik_pos hz hC n g
          have h2 := lik_tr_small hz hC n hr hne
          rw [div_le_iff₀ (by have := hp.1; positivity)]
          have : p * E.actionLik (tr E cs n) g ≤ p * eps n :=
            mul_le_mul_of_nonneg_left h2 hp.1.le
          have h3 : 0 ≤ p / (1 - p) * eps n * (p * E.actionLik (tr E cs n) g) := by
            have := hp.1; have := eps_pos n; positivity
          have h4 : p / (1 - p) * eps n * (1 - p) = p * eps n := by field_simp
          nlinarith

lemma bayes_ok (hz : E.zero ≠ cs) (hsig : ∀ r c y, E.sig r c y = 1) {p : ℝ}
    (σ : E.Strategy) (hσ : ∀ g, σ.long g = PMF.pure E.zero) (g : E.History)
    (hpos : 0 < E.uncondProb p σ cs g) : mu E cs p g = E.bayes p σ cs g := by
  unfold Env.bayes
  unfold Env.uncondProb at hpos ⊢
  simp only [histProb_eq hsig] at hpos ⊢
  have hl : σ.long = fun _ => PMF.pure E.zero := funext hσ
  by_cases hr : Rev E cs g
  · rw [lik_committed_rev hr] at hpos ⊢
    simp only [mul_zero, add_zero] at hpos ⊢
    rw [div_self hpos.ne']; simp [mu, hr]
  · rw [lik_committed_clean hr]
    by_cases hne : g = []
    · subst hne; simp [mu, hr, Env.actionLik]
    · rw [hl, lik_pure_zero_clean hz hr hne]; simp [mu, hr, hne]

/-! ## Verification of the long-run player's optimality -/

lemma verify (hss : ∀ r c y, E.survSig r c y = E.surv r c) {q B : ℝ} (hb : Bounds E 1 q B)
    (hdq : (1 : ℝ) * q < 1) (σ : E.Strategy) (V : E.History → ℝ) (M : ℝ)
    (hM : 0 ≤ M) (hV : ∀ g, |V g| ≤ M)
    (hle : ∀ g c, E.pay (σ.short g) c + E.surv (σ.short g) c * V (g ++ [((), c)]) ≤ V g)
    (hch : ∀ g, ∃ c, σ.long g = PMF.pure c ∧
      V g ≤ E.pay (σ.short g) c + E.surv (σ.short g) c * V (g ++ [((), c)])) :
    (∀ g τ, E.contValue 1 τ σ.short g ≤ E.contValue 1 σ.long σ.short g) ∧
      (∀ g, E.contValue 1 σ.long σ.short g = V g) := by
  have hX : ∀ g c, E.pay (σ.short g) c + 1 * ∑ y, E.survSig (σ.short g) c y * V (g ++ [(y, c)]) =
      E.pay (σ.short g) c + E.surv (σ.short g) c * V (g ++ [((), c)]) := fun g c => by
    simp [hss]
  have hup : ∀ τ g, E.contValue 1 τ σ.short g ≤ V g := fun τ g =>
    cont_le_V E hb hdq τ σ.short V M hM hV
      (fun g => w_le_const (τ g) _ _ (V g) (bell_abs E hb _ V g _ hM hV)
        (fun c => by rw [hX]; exact hle g c)) g
  have hlo : ∀ g, V g ≤ E.contValue 1 σ.long σ.short g := fun g =>
    V_le_cont E hb hdq σ.long σ.short V M hM hV
      (fun g => by
        obtain ⟨c, hc, hv⟩ := hch g
        rw [hc, w_pure, hX]; exact hv) g
  exact ⟨fun g τ => (hup τ g).trans (hlo g), fun g => le_antisymm (hup _ g) (hlo g)⟩

/-! ## The revealing Markov perfect equilibrium -/

variable (E cs)

open Classical in
/-- The revealing profile: the rational type always plays `0`; short-run play depends only on
the belief. -/
def revStrat (p : ℝ) (r1 rp r0 : R) : E.Strategy where
  long _ := PMF.pure E.zero
  short h := if mu E cs p h = 1 then r1 else if mu E cs p h = p then rp else r0

variable {E cs}

theorem reveal_mpe (hz : E.zero ≠ cs) (hC : ∀ c : E.C, c = E.zero ∨ c = cs)
    (hsig : ∀ r c y, E.sig r c y = 1) (hss : ∀ r c y, E.survSig r c y = E.surv r c)
    {q B : ℝ} (hb : Bounds E 1 q B) (hdq : (1 : ℝ) * q < 1)
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (r1 rp r0 : R)
    (h1 : r1 ∈ E.resp (mixBelief 1 (PMF.pure E.zero) cs))
    (hpr : rp ∈ E.resp (mixBelief p (PMF.pure E.zero) cs))
    (h0 : r0 ∈ E.resp (mixBelief 0 (PMF.pure E.zero) cs))
    (V1 Vr V0 : ℝ)
    (hV1 : V1 = E.pay r1 E.zero + E.surv r1 E.zero * V1)
    (hV1c : E.pay r1 cs + E.surv r1 cs * V1 ≤ V1)
    (hVr : Vr = E.pay rp E.zero + E.surv rp E.zero * V1)
    (hVrc : E.pay rp cs + E.surv rp cs * V0 ≤ Vr)
    (hV0 : V0 = E.pay r0 E.zero + E.surv r0 E.zero * V1)
    (hV0c : E.pay r0 cs + E.surv r0 cs * V0 ≤ V0) :
    E.IsMarkovPerfect cs 1 p (revStrat E cs p r1 rp r0) (mu E cs p) ∧
      E.eqPayoff 1 (revStrat E cs p r1 rp r0) = Vr := by
  classical
  set σ := revStrat E cs p r1 rp r0 with hσdef
  have hp1 : p ≠ 1 := ne_of_lt hp.2
  have hp0 : (0 : ℝ) ≠ p := ne_of_lt hp.1
  -- the three classes of histories
  have hshort : ∀ g, σ.short g = if Rev E cs g then r1 else if g = [] then rp else r0 := by
    intro g
    show (if mu E cs p g = 1 then r1 else if mu E cs p g = p then rp else r0) = _
    by_cases hr : Rev E cs g
    · have : mu E cs p g = 1 := by simp [mu, hr]
      rw [this, if_pos rfl, if_pos hr]
    · by_cases hne : g = []
      · have : mu E cs p g = p := by subst hne; simp [mu, not_rev_nil]
        rw [this, if_neg hp1, if_pos rfl, if_neg hr, if_pos hne]
      · have : mu E cs p g = 0 := by simp [mu, hr, hne]
        rw [this, if_neg zero_ne_one, if_neg hp0, if_neg hr, if_neg hne]
  let V : E.History → ℝ := fun g => if Rev E cs g then V1 else if g = [] then Vr else V0
  have hVz : ∀ g, V (g ++ [((), E.zero)]) = V1 := fun g => by
    simp only [V, (rev_append hz hC g E.zero).2 (Or.inr rfl), if_true]
  have hVc : ∀ g, V (g ++ [((), cs)]) = if Rev E cs g then V1 else V0 := fun g => by
    have hiff := rev_append hz hC g cs
    by_cases hr : Rev E cs g
    · simp only [V, hiff.2 (Or.inl hr), hr, if_true]
    · have : ¬ Rev E cs (g ++ [((), cs)]) := fun h => by
        rcases hiff.1 h with h | h
        · exact hr h
        · exact hz h.symm
      simp only [V, this, hr, if_false, List.append_eq_nil_iff, List.cons_ne_nil, and_false]
  have hM : 0 ≤ |V1| + |Vr| + |V0| := by positivity
  have hVb : ∀ g, |V g| ≤ |V1| + |Vr| + |V0| := fun g => by
    simp only [V]; split_ifs <;> linarith [abs_nonneg V1, abs_nonneg Vr, abs_nonneg V0]
  have hle : ∀ g c, E.pay (σ.short g) c + E.surv (σ.short g) c * V (g ++ [((), c)]) ≤ V g := by
    intro g c
    rw [hshort g]
    rcases hC c with hc | hc <;> rw [hc]
    · rw [hVz]
      by_cases hr : Rev E cs g
      · simp only [V, hr, if_true]; linarith
      · by_cases hne : g = []
        · subst hne; simp only [V, not_rev_nil, if_false, if_true]; linarith
        · simp only [V, hr, hne, if_false]; linarith
    · rw [hVc]
      by_cases hr : Rev E cs g
      · simp only [V, hr, if_true]; linarith
      · by_cases hne : g = []
        · subst hne; simp only [V, not_rev_nil, if_false, if_true]; linarith
        · simp only [V, hr, hne, if_false]; linarith
  have hch : ∀ g, ∃ c, σ.long g = PMF.pure c ∧
      V g ≤ E.pay (σ.short g) c + E.surv (σ.short g) c * V (g ++ [((), c)]) := by
    intro g
    refine ⟨E.zero, rfl, ?_⟩
    rw [hshort g, hVz]
    by_cases hr : Rev E cs g
    · simp only [V, hr, if_true]; linarith
    · by_cases hne : g = []
      · subst hne; simp only [V, not_rev_nil, if_false, if_true]; linarith
      · simp only [V, hr, hne, if_false]; linarith
  obtain ⟨hopt, hval⟩ := verify hss hb hdq σ V _ hM hVb hle hch
  have hmu : ∀ g, mu E cs p g ∈ Set.Icc (0 : ℝ) 1 := fun g => by
    unfold mu; split_ifs
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨hp.1.le, hp.2.le⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hresp : ∀ g, σ.short g ∈ E.resp (mixBelief (mu E cs p g) (σ.long g) cs) := by
    intro g
    have hl : σ.long g = PMF.pure E.zero := rfl
    rw [hl, hshort g]
    by_cases hr : Rev E cs g
    · simp only [mu, hr, if_true]; exact h1
    · by_cases hne : g = []
      · subst hne; simp only [mu, not_rev_nil, if_false, if_true]; exact hpr
      · simp only [mu, hr, hne, if_false]; exact h0
  refine ⟨⟨⟨hmu, hopt, hresp, fun g hg => bayes_ok hz hsig σ (fun _ => rfl) g hg,
    consistent hz hC hp σ (fun _ => rfl)⟩, fun g g' hgg => ⟨rfl, ?_⟩⟩, ?_⟩
  · simp only [σ, revStrat, hgg]
  · unfold Env.eqPayoff; rw [hval]; simp [V, not_rev_nil]

end

end ReputationExit.RV



namespace ReputationExit.TX

open MeasureTheory Filter Topology ChainStore

noncomputable section

abbrev EA := EntrantAction
abbrev A : Fin 1 → Type := fun _ => EA

instance : MeasurableSingletonClass EA := ⟨fun _ => trivial⟩

lemma univ_EA : (Finset.univ : Finset EA) = {.in_, .out} := rfl

lemma compl_in : ({.in_}ᶜ : Set EA) = {.out} := by
  ext x; cases x <;> simp

instance probPM (r : MixedProfile A) : IsProbabilityMeasure (profileMeasure r) := by
  unfold profileMeasure; infer_instance

/-- Probability of entry. -/
def xIn (r : MixedProfile A) : ℝ := ((r 0 : Measure EA) {.in_}).toReal

lemma xIn_nonneg (r : MixedProfile A) : 0 ≤ xIn r := ENNReal.toReal_nonneg
lemma xIn_le_one (r : MixedProfile A) : xIn r ≤ 1 := by
  unfold xIn; exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

lemma out_toReal (r : MixedProfile A) : ((r 0 : Measure EA) {.out}).toReal = 1 - xIn r := by
  unfold xIn
  rw [← compl_in, prob_compl_eq_one_sub (measurableSet_singleton _),
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top]
  simp

lemma pm_singleton (r : MixedProfile A) (x : ∀ i, A i) :
    (profileMeasure r) {x} = (r 0 : Measure EA) {x 0} := by
  unfold profileMeasure
  rw [← Set.univ_pi_singleton, Measure.pi_pi, Fin.prod_univ_one]

lemma expect_eq (r : MixedProfile A) (g : (∀ i, A i) → ℝ) :
    StageGame.expect r g = xIn r * g (fun _ => .in_) + (1 - xIn r) * g (fun _ => .out) := by
  unfold StageGame.expect
  rw [integral_fintype _]
  swap; · exact Integrable.of_finite
  rw [← (Equiv.funUnique (Fin 1) EA).symm.sum_comp]
  rw [univ_EA, Finset.sum_pair (by decide)]
  simp only [Measure.real, Equiv.funUnique_symm_apply, smul_eq_mul]
  rw [pm_singleton, pm_singleton]
  simp only [uniqueElim_const]
  rw [out_toReal]; rfl

variable {δ ε η : ℝ}

abbrev G (δ ε η : ℝ) := game δ ε η
abbrev E (δ ε η : ℝ) := (game δ ε η).toEnv

def acc (δ ε η : ℝ) : (E δ ε η).C := (E δ ε η).zero

lemma mem_C (c : ℝ) : c ∈ (G δ ε η).C ↔ c = 0 ∨ c = 1 := by
  show c ∈ ({0, 1} : Set ℝ) ↔ _; simp

lemma C_cases (c : (E δ ε η).C) : c = acc δ ε η ∨ c = fight δ ε η := by
  obtain ⟨x, hx⟩ := c
  rcases (mem_C (δ := δ) (ε := ε) (η := η) x).1 hx with rfl | rfl
  · left; rfl
  · right; rfl

lemma acc_ne_fight : acc δ ε η ≠ fight δ ε η := by
  intro h; have := congrArg Subtype.val h; simp [acc, fight, Env.zero] at this

lemma inc_fight : incumbentOf ((fight δ ε η : (E δ ε η).C) : ℝ) = .fight := by
  simp [fight, incumbentOf]
lemma inc_acc : incumbentOf ((acc δ ε η : (E δ ε η).C) : ℝ) = .accommodate := by
  simp [acc, Env.zero, incumbentOf]

/-- Survival rate after no entry. -/
def sOut (η : ℝ) (c : IncumbentAction) : ℝ := survival ε η .out c

lemma surv_eq (r : MixedProfile A) (c : (E δ ε η).C) :
    (E δ ε η).surv r c = xIn r * ε + (1 - xIn r) * survival ε η .out (incumbentOf c) := by
  show StageGame.expect r (fun a => (G δ ε η).f a c) = _
  rw [expect_eq]; rfl

lemma survSig_eq (r : MixedProfile A) (c : (E δ ε η).C) (y : Unit) :
    (E δ ε η).survSig r c y = (E δ ε η).surv r c := by
  show StageGame.expect r (fun a => (G δ ε η).f a c * (G δ ε η).ρ a c y) =
    StageGame.expect r (fun a => (G δ ε η).f a c)
  simp [G, game]

lemma sig_eq (r : MixedProfile A) (c : (E δ ε η).C) (y : Unit) : (E δ ε η).sig r c y = 1 := by
  show StageGame.expect r (fun a => (G δ ε η).ρ a c y) = _
  rw [expect_eq]; simp [G, game]

lemma pay_eq (r : MixedProfile A) (c : (E δ ε η).C) :
    (E δ ε η).pay r c = xIn r * (ε * incumbentPayoff δ .in_ (incumbentOf c)) +
      (1 - xIn r) * (survival ε η .out (incumbentOf c) * incumbentPayoff δ .out (incumbentOf c)) := by
  show StageGame.expect r (fun a => (G δ ε η).f a c * (G δ ε η).v a c) = _
  rw [expect_eq]; rfl

lemma pay_fight (r : MixedProfile A) :
    (E δ ε η).pay r (fight δ ε η) = (1 - xIn r) * ((1 - η) * (2 - δ)) := by
  rw [pay_eq, inc_fight]; simp [incumbentPayoff, survival]

lemma pay_acc (r : MixedProfile A) :
    (E δ ε η).pay r (acc δ ε η) = xIn r * (2 * ε) + (1 - xIn r) * (2 * (1 - η / 2)) := by
  rw [pay_eq, inc_acc]; simp [incumbentPayoff, survival]; ring

lemma surv_fight (r : MixedProfile A) :
    (E δ ε η).surv r (fight δ ε η) = xIn r * ε + (1 - xIn r) * (1 - η) := by
  rw [surv_eq, inc_fight]; rfl

lemma surv_acc (r : MixedProfile A) :
    (E δ ε η).surv r (acc δ ε η) = xIn r * ε + (1 - xIn r) * (1 - η / 2) := by
  rw [surv_eq, inc_acc]; rfl

/-! ## The entrant's best replies -/

lemma tsum_C (g : (E δ ε η).C → ℝ) :
    ∑' c, g c = g (acc δ ε η) + g (fight δ ε η) := by
  rw [tsum_eq_sum (s := {acc δ ε η, fight δ ε η})]
  · rw [Finset.sum_pair acc_ne_fight]
  · intro c hc
    rcases C_cases c with rfl | rfl <;> simp at hc

/-- Probability the unconditional long-run action is Fight. -/
def gF (γ : PMF (E δ ε η).C) : ℝ := (γ (fight δ ε η)).toReal

lemma gacc (γ : PMF (E δ ε η).C) : (γ (acc δ ε η)).toReal = 1 - gF γ := by
  have h1 : ∑' c, (γ c).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq (fun c => PMF.apply_ne_top γ c), PMF.tsum_coe]; simp
  rw [tsum_C] at h1
  unfold gF; linarith

lemma dev_eq (α : MixedProfile A) (γ : PMF (E δ ε η).C) (b : EA) :
    (G δ ε η).devPayoff 0 α γ b = (match b with | .in_ => 1 - 2 * gF γ | .out => 0) := by
  unfold StageGame.devPayoff
  show ∑' c : (E δ ε η).C, (γ c).toReal *
    ∫ a, (G δ ε η).u 0 (Function.update a 0 b) c ∂(profileMeasure α) = _
  rw [tsum_C]
  have hconst : ∀ c : (E δ ε η).C, ∫ a, (G δ ε η).u 0 (Function.update a 0 b) c ∂(profileMeasure α)
      = entrantPayoff b (incumbentOf c) := by
    intro c; simp [G, game]
  rw [hconst, hconst, gacc, inc_acc, inc_fight]
  unfold gF
  cases b <;> simp [entrantPayoff] <;> ring

lemma mem_support_iff (μ : Measure EA) (b : EA) : b ∈ μ.support ↔ 0 < μ {b} := by
  rw [Measure.mem_support_iff_forall]
  constructor
  · intro h; exact h {b} ((isOpen_discrete _).mem_nhds rfl)
  · intro h U hU
    exact lt_of_lt_of_le h (measure_mono (Set.singleton_subset_iff.2 (mem_of_mem_nhds hU)))

lemma in_pos (α : MixedProfile A) : 0 < (α 0 : Measure EA) {.in_} ↔ 0 < xIn α := by
  unfold xIn
  constructor
  · intro h; exact ENNReal.toReal_pos h.ne' (measure_ne_top _ _)
  · intro h; exact (ENNReal.toReal_pos_iff.1 h).1

lemma out_pos (α : MixedProfile A) : 0 < (α 0 : Measure EA) {.out} ↔ xIn α < 1 := by
  have := out_toReal α
  constructor
  · intro h
    have : 0 < ((α 0 : Measure EA) {.out}).toReal := ENNReal.toReal_pos h.ne' (measure_ne_top _ _)
    linarith
  · intro h
    have h2 : 0 < ((α 0 : Measure EA) {.out}).toReal := by linarith
    exact (ENNReal.toReal_pos_iff.1 h2).1

lemma mem_nash (α : MixedProfile A) (γ : PMF (E δ ε η).C) :
    α ∈ (E δ ε η).resp γ ↔ (gF γ < 1 / 2 → xIn α = 1) ∧ (1 / 2 < gF γ → xIn α = 0) := by
  have hx0 := xIn_nonneg α
  have hx1 := xIn_le_one α
  constructor
  · intro h
    have h0 := h 0
    constructor
    · intro hg
      by_contra hne
      have hlt : xIn α < 1 := lt_of_le_of_ne hx1 hne
      have hmem : EntrantAction.out ∈ (α 0 : Measure EA).support :=
        (mem_support_iff _ _).2 ((out_pos α).2 hlt)
      have := h0 hmem .in_
      rw [dev_eq, dev_eq] at this; simp at this; linarith
    · intro hg
      by_contra hne
      have hlt : 0 < xIn α := lt_of_le_of_ne hx0 (Ne.symm hne)
      have hmem : EntrantAction.in_ ∈ (α 0 : Measure EA).support :=
        (mem_support_iff _ _).2 ((in_pos α).2 hlt)
      have := h0 hmem .out
      rw [dev_eq, dev_eq] at this; simp at this; linarith
  · rintro ⟨h1, h2⟩ i b hb b'
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    rw [mem_support_iff] at hb
    cases b
    · have hx : 0 < xIn α := (in_pos α).1 hb
      have : gF γ ≤ 1 / 2 := by
        by_contra hc; push_neg at hc; have := h2 hc; linarith
      cases b' <;> simp [dev_eq] <;> linarith
    · have hx : xIn α < 1 := (out_pos α).1 hb
      have : 1 / 2 ≤ gF γ := by
        by_contra hc; push_neg at hc; have := h1 hc; linarith
      cases b' <;> simp [dev_eq] <;> linarith

/-! ## Pure profiles and static computations -/

def prof (b : EA) : MixedProfile A := fun _ => ⟨Measure.dirac b, inferInstance⟩

lemma xIn_prof_in : xIn (prof .in_) = 1 := by simp [xIn, prof]
lemma xIn_prof_out : xIn (prof .out) = 0 := by simp [xIn, prof]

lemma gF_pure_fight : @gF δ ε η (PMF.pure (fight δ ε η)) = 1 := by
  unfold gF; simp

lemma gF_pure_acc : @gF δ ε η (PMF.pure (acc δ ε η)) = 0 := by
  unfold gF
  rw [PMF.pure_apply, if_neg]
  · simp
  · intro h; exact acc_ne_fight h.symm

lemma nash_fight_iff (α : MixedProfile A) :
    α ∈ (E δ ε η).resp (PMF.pure (fight δ ε η)) ↔ xIn α = 0 := by
  rw [mem_nash, gF_pure_fight]; constructor
  · rintro ⟨-, h⟩; exact h (by norm_num)
  · intro h; exact ⟨fun h' => by norm_num at h', fun _ => h⟩

lemma nash_acc_iff (α : MixedProfile A) :
    α ∈ (E δ ε η).resp (PMF.pure (acc δ ε η)) ↔ xIn α = 1 := by
  rw [mem_nash, gF_pure_acc]; constructor
  · rintro ⟨h, -⟩; exact h (by norm_num)
  · intro h; exact ⟨fun _ => h, fun h' => by norm_num at h'⟩

lemma sInf_image_const {α : Type*} (S : Set α) (f : α → ℝ) (v : ℝ) (hS : S.Nonempty)
    (hf : ∀ r ∈ S, f r = v) : sInf (f '' S) = v := by
  have : f '' S = {v} := by
    ext x; constructor
    · rintro ⟨r, hr, rfl⟩; exact hf r hr
    · rintro rfl; obtain ⟨r, hr⟩ := hS; exact ⟨r, hr, hf r hr⟩
  rw [this, csInf_singleton]

lemma sSup_image_const {α : Type*} (S : Set α) (f : α → ℝ) (v : ℝ) (hS : S.Nonempty)
    (hf : ∀ r ∈ S, f r = v) : sSup (f '' S) = v := by
  have : f '' S = {v} := by
    ext x; constructor
    · rintro ⟨r, hr, rfl⟩; exact hf r hr
    · rintro rfl; obtain ⟨r, hr⟩ := hS; exact ⟨r, hr, hf r hr⟩
  rw [this, csSup_singleton]

/-- `V̄₀ = 2ε/(1-ε)`. -/
def V0 (ε : ℝ) : ℝ := 2 * ε / (1 - ε)

lemma rv_fight (r : MixedProfile A) (hr : xIn r = 0) (hη : 0 < η) :
    (E δ ε η).repeatedValue 1 r (fight δ ε η) = K δ η := by
  unfold Env.repeatedValue
  rw [pay_fight, surv_fight, hr, K]
  have : (1 : ℝ) - 1 * ((0 : ℝ) * ε + (1 - 0) * (1 - η)) = η := by ring
  rw [this]; ring

lemma rv_acc (r : MixedProfile A) (hr : xIn r = 1) :
    (E δ ε η).repeatedValue 1 r (acc δ ε η) = V0 ε := by
  unfold Env.repeatedValue
  rw [pay_acc, surv_acc, hr, V0]; ring_nf

lemma lowerResp_fight (hη : 0 < η) : (E δ ε η).lowerResp 1 (fight δ ε η) = K δ η :=
  sInf_image_const _ _ _ ⟨prof .out, (nash_fight_iff _).2 xIn_prof_out⟩
    (fun r hr => rv_fight r ((nash_fight_iff r).1 hr) hη)

lemma upperResp_fight (hη : 0 < η) : (E δ ε η).upperResp 1 (fight δ ε η) = K δ η :=
  sSup_image_const _ _ _ ⟨prof .out, (nash_fight_iff _).2 xIn_prof_out⟩
    (fun r hr => rv_fight r ((nash_fight_iff r).1 hr) hη)

lemma lowerResp_acc : (E δ ε η).lowerResp 1 (acc δ ε η) = V0 ε :=
  sInf_image_const _ _ _ ⟨prof .in_, (nash_acc_iff _).2 xIn_prof_in⟩
    (fun r hr => rv_acc r ((nash_acc_iff r).1 hr))

lemma upperResp_acc : (E δ ε η).upperResp 1 (acc δ ε η) = V0 ε :=
  sSup_image_const _ _ _ ⟨prof .in_, (nash_acc_iff _).2 xIn_prof_in⟩
    (fun r hr => rv_acc r ((nash_acc_iff r).1 hr))

/-! ## Part (b): monotonicity -/

lemma xIn_inj : Function.Injective (xIn : MixedProfile A → ℝ) := by
  intro α β h
  funext i
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  apply Subtype.ext
  apply Measure.ext_of_singleton
  intro b
  cases b
  · have := h; unfold xIn at this
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top (α 0 : Measure EA) _)
      (measure_ne_top (β 0 : Measure EA) _)).1 this
  · have h2 : ((α 0 : Measure EA) {.out}).toReal = ((β 0 : Measure EA) {.out}).toReal := by
      rw [out_toReal, out_toReal, h]
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top (α 0 : Measure EA) _)
      (measure_ne_top (β 0 : Measure EA) _)).1 h2

def profOrder : LinearOrder (MixedProfile A) := LinearOrder.lift' xIn xIn_inj

lemma clip_mono {a b : ℝ} (h : a ≤ b) : clip01 a ≤ clip01 b := by
  unfold clip01; exact max_le_max (le_refl _) (min_le_min (le_refl _) h)

lemma coin_true (β : ℝ) : (coin β true) = ENNReal.ofReal (clip01 β) := by
  unfold coin; simp [PMF.ofFintype_apply]

lemma coin_false (β : ℝ) : (coin β false) = ENNReal.ofReal (1 - clip01 β) := by
  unfold coin; simp [PMF.ofFintype_apply]

lemma clip_nonneg (β : ℝ) : 0 ≤ clip01 β := le_max_left _ _
lemma clip_le_one (β : ℝ) : clip01 β ≤ 1 := max_le zero_le_one (min_le_left _ _)

lemma gF_binary_fight (β : ℝ) :
    gF ((E δ ε η).binary β (fight δ ε η)) = clip01 β := by
  unfold gF Env.binary mixTwo
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  simp only [if_true, Bool.false_eq_true, if_false]
  have hne : (fight δ ε η) ≠ (E δ ε η).zero := fun h => acc_ne_fight h.symm
  rw [if_neg hne, coin_true, add_zero, ENNReal.toReal_ofReal (clip_nonneg β)]

lemma gF_binary_acc (β : ℝ) :
    gF ((E δ ε η).binary β (acc δ ε η)) = 0 := by
  unfold gF Env.binary mixTwo
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  simp only [if_true, Bool.false_eq_true, if_false]
  have hne : (fight δ ε η) ≠ (E δ ε η).zero := fun h => acc_ne_fight h.symm
  have hne' : (fight δ ε η) ≠ acc δ ε η := fun h => acc_ne_fight h.symm
  rw [if_neg hne', if_neg hne]; simp

lemma gF_binary_mono (c : (E δ ε η).C) {β₁ β₂ : ℝ} (h : β₁ ≤ β₂) :
    gF ((E δ ε η).binary β₁ c) ≤ gF ((E δ ε η).binary β₂ c) := by
  rcases C_cases c with rfl | rfl
  · rw [gF_binary_acc, gF_binary_acc]
  · rw [gF_binary_fight, gF_binary_fight]; exact clip_mono h

theorem monotone (hη : 0 < η) (hδ1 : δ < 1) (heps : ε < 1 - η) : (G δ ε η).Monotone := by
  refine ⟨profOrder.toLattice, ?_⟩
  let _ := profOrder
  intro c
  have hle : ∀ α β : MixedProfile A, α ≤ β ↔ xIn α ≤ xIn β := fun _ _ => Iff.rfl
  have hlt : ∀ α β : MixedProfile A, α < β ↔ xIn α < xIn β := fun _ _ => Iff.rfl
  refine ⟨?_, ?_, ?_⟩
  · intro α β hab
    rw [hlt] at hab
    show (E δ ε η).surv β c < (E δ ε η).surv α c
    rcases C_cases (δ := δ) (ε := ε) (η := η) c with rfl | rfl
    · have : ε < 1 - η / 2 := by linarith
      rw [surv_acc, surv_acc]; nlinarith
    · rw [surv_fight, surv_fight]; nlinarith
  · intro α β hab
    rw [hle] at hab
    show StageGame.expect β _ ≤ StageGame.expect α _
    rw [expect_eq, expect_eq]
    rcases C_cases (δ := δ) (ε := ε) (η := η) c with rfl | rfl
    · simp [G, game, inc_acc, incumbentPayoff]; linarith
    · simp [G, game, inc_fight, incumbentPayoff]
      all_goals nlinarith
  · intro β₁ _ β₂ _ hβ s hs t ht
    have hg := gF_binary_mono (δ := δ) (ε := ε) (η := η) c hβ
    rcases le_total s t with hst | hts
    · rw [inf_eq_left.2 hst, sup_eq_right.2 hst]; exact ⟨hs, ht⟩
    · rcases eq_or_lt_of_le hts with heq | hlt'
      · rw [heq, inf_idem, sup_idem]; exact ⟨hs, heq ▸ ht⟩
      · rw [inf_eq_right.2 hts, sup_eq_left.2 hts]
        rw [hlt] at hlt'
        have hs' := (mem_nash (δ := δ) (ε := ε) (η := η) s _).1 hs
        have ht' := (mem_nash (δ := δ) (ε := ε) (η := η) t _).1 ht
        have g2 : gF ((E δ ε η).binary β₂ c) ≤ 1 / 2 := by
          by_contra hc; push Not at hc; have := hs'.2 hc; linarith [xIn_nonneg t]
        have g1 : 1 / 2 ≤ gF ((E δ ε η).binary β₁ c) := by
          by_contra hc; push Not at hc; have := ht'.1 hc; linarith [xIn_le_one s]
        constructor
        · rw [mem_nash]; constructor
          · intro h'; linarith
          · intro h'; linarith
        · rw [mem_nash]; constructor
          · intro h'; linarith
          · intro h'; linarith


lemma mixBelief_apply {C : Set ℝ} (μ : ℝ) (τ : PMF C) (c x : C) :
    (mixBelief μ τ c x) = ENNReal.ofReal (clip01 μ) * τ x +
      ENNReal.ofReal (1 - clip01 μ) * (PMF.pure c x) := by
  unfold mixBelief
  rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  simp [coin_true, coin_false]

lemma clip_eq (β : ℝ) (h0 : 0 ≤ β) (h1 : β ≤ 1) : clip01 β = β := by
  unfold clip01; rw [min_eq_right h1, max_eq_right h0]

lemma gF_mix (μ : ℝ) (h0 : 0 ≤ μ) (h1 : μ ≤ 1) (τ : PMF (E δ ε η).C) :
    gF (mixBelief μ τ (fight δ ε η)) = μ * gF τ + (1 - μ) := by
  unfold gF
  rw [mixBelief_apply, clip_eq μ h0 h1]
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (PMF.apply_ne_top _ _))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (PMF.apply_ne_top _ _)), ENNReal.toReal_mul,
    ENNReal.toReal_mul,
    ENNReal.toReal_ofReal h0, ENNReal.toReal_ofReal (by linarith)]
  simp

lemma pay_in_acc : (E δ ε η).pay (prof .in_) (acc δ ε η) = 2 * ε := by
  rw [pay_acc, xIn_prof_in]; ring
lemma pay_in_fight : (E δ ε η).pay (prof .in_) (fight δ ε η) = 0 := by
  rw [pay_fight, xIn_prof_in]; ring
lemma pay_out_acc : (E δ ε η).pay (prof .out) (acc δ ε η) = 2 * (1 - η / 2) := by
  rw [pay_acc, xIn_prof_out]; ring
lemma pay_out_fight : (E δ ε η).pay (prof .out) (fight δ ε η) = (1 - η) * (2 - δ) := by
  rw [pay_fight, xIn_prof_out]; ring
lemma surv_in (c : (E δ ε η).C) : (E δ ε η).surv (prof .in_) c = ε := by
  rcases C_cases c with rfl | rfl
  · rw [surv_acc, xIn_prof_in]; ring
  · rw [surv_fight, xIn_prof_in]; ring
lemma surv_out_acc : (E δ ε η).surv (prof .out) (acc δ ε η) = 1 - η / 2 := by
  rw [surv_acc, xIn_prof_out]; ring
lemma surv_out_fight : (E δ ε η).surv (prof .out) (fight δ ε η) = 1 - η := by
  rw [surv_fight, xIn_prof_out]; ring

lemma nash_in (γ : PMF (E δ ε η).C) (hg : gF γ < 1 / 2) : prof .in_ ∈ (E δ ε η).resp γ := by
  rw [mem_nash]; refine ⟨fun _ => xIn_prof_in, fun h' => by linarith⟩

lemma nash_out (γ : PMF (E δ ε η).C) (hg : 1 / 2 < gF γ) : prof .out ∈ (E δ ε η).resp γ := by
  rw [mem_nash]; refine ⟨fun h' => by linarith, fun _ => xIn_prof_out⟩

/-! ## Clause (1): a Markov equilibrium with payoff `K` -/

end

end ReputationExit.TX



namespace ReputationExit.TX

open MeasureTheory Filter Topology ChainStore

noncomputable section

/-! ## The space of mixed entrant strategies is connected -/

/-- The mixed action entering with probability `clip01 t`. -/
def psiM (t : ℝ) : Measure EA :=
  ENNReal.ofReal (clip01 t) • Measure.dirac .in_ + ENNReal.ofReal (1 - clip01 t) • Measure.dirac .out

lemma psiM_in (t : ℝ) : psiM t {.in_} = ENNReal.ofReal (clip01 t) := by
  simp [psiM]

lemma psiM_out (t : ℝ) : psiM t {.out} = ENNReal.ofReal (1 - clip01 t) := by
  simp [psiM]

instance psiM_prob (t : ℝ) : IsProbabilityMeasure (psiM t) := by
  constructor
  have hu : (Set.univ : Set EA) = {.in_} ∪ {.out} := by
    ext x; cases x <;> simp
  rw [hu, measure_union (by simp) (measurableSet_singleton _), psiM_in, psiM_out,
    ← ENNReal.ofReal_add (clip_nonneg t) (by linarith [clip_le_one t])]
  simp

def psi1 (t : ℝ) : ProbabilityMeasure EA := ⟨psiM t, psiM_prob t⟩

def psi (t : ℝ) : MixedProfile A := fun _ => psi1 t

lemma integral_psiM (t : ℝ) (g : EA → ℝ) :
    ∫ x, g x ∂(psiM t) = clip01 t * g .in_ + (1 - clip01 t) * g .out := by
  rw [integral_fintype _]
  swap; · exact Integrable.of_finite
  rw [univ_EA, Finset.sum_pair (by decide)]
  simp only [Measure.real, smul_eq_mul, psiM_in, psiM_out]
  rw [ENNReal.toReal_ofReal (clip_nonneg t), ENNReal.toReal_ofReal (by linarith [clip_le_one t])]

lemma psi_cont : Continuous psi := by
  apply continuous_pi
  intro i
  show Continuous psi1
  rw [ProbabilityMeasure.continuous_iff_forall_continuous_integral]
  intro g
  simp only [psi1, ProbabilityMeasure.coe_mk, integral_psiM]
  have hc : Continuous clip01 := continuous_const.max (continuous_const.min continuous_id)
  fun_prop

lemma xIn_psi (t : ℝ) : xIn (psi t) = clip01 t := by
  simp only [xIn, psi, psi1, ProbabilityMeasure.coe_mk, psiM_in]
  exact ENNReal.toReal_ofReal (clip_nonneg t)

lemma psi_surj : Function.Surjective psi := by
  intro r
  refine ⟨xIn r, xIn_inj ?_⟩
  rw [xIn_psi, clip_eq _ (xIn_nonneg r) (xIn_le_one r)]

instance : PreconnectedSpace (MixedProfile A) := by
  constructor
  rw [← psi_surj.range_eq]
  exact isPreconnected_range psi_cont

end

end ReputationExit.TX



namespace ReputationExit.RV

open Filter Topology ReputationExit.ValueAux

noncomputable section

variable {R : Type*} {E : Env R Unit} {cs : E.C}

/-! ## Verification of the long-run player's optimality -/

lemma verifyD {δ : ℝ} (hss : ∀ r c y, E.survSig r c y = E.surv r c) {q B : ℝ} (hb : Bounds E δ q B)
    (hdq : δ * q < 1) (σ : E.Strategy) (V : E.History → ℝ) (M : ℝ)
    (hM : 0 ≤ M) (hV : ∀ g, |V g| ≤ M)
    (hle : ∀ g c, E.pay (σ.short g) c + δ * E.surv (σ.short g) c * V (g ++ [((), c)]) ≤ V g)
    (hch : ∀ g, ∃ c, σ.long g = PMF.pure c ∧
      V g ≤ E.pay (σ.short g) c + δ * E.surv (σ.short g) c * V (g ++ [((), c)])) :
    (∀ g τ, E.contValue δ τ σ.short g ≤ E.contValue δ σ.long σ.short g) ∧
      (∀ g, E.contValue δ σ.long σ.short g = V g) := by
  have hX : ∀ g c, E.pay (σ.short g) c + δ * ∑ y, E.survSig (σ.short g) c y * V (g ++ [(y, c)]) =
      E.pay (σ.short g) c + δ * E.surv (σ.short g) c * V (g ++ [((), c)]) := fun g c => by
    simp [hss]; ring
  have hup : ∀ τ g, E.contValue δ τ σ.short g ≤ V g := fun τ g =>
    cont_le_V E hb hdq τ σ.short V M hM hV
      (fun g => w_le_const (τ g) _ _ (V g) (bell_abs E hb _ V g _ hM hV)
        (fun c => by rw [hX]; exact hle g c)) g
  have hlo : ∀ g, V g ≤ E.contValue δ σ.long σ.short g := fun g =>
    V_le_cont E hb hdq σ.long σ.short V M hM hV
      (fun g => by
        obtain ⟨c, hc, hv⟩ := hch g
        rw [hc, w_pure, hX]; exact hv) g
  exact ⟨fun g τ => (hup τ g).trans (hlo g), fun g => le_antisymm (hup _ g) (hlo g)⟩

/-! ## The revealing Markov perfect equilibrium -/



theorem reveal_mpeD {δ : ℝ} (hz : E.zero ≠ cs) (hC : ∀ c : E.C, c = E.zero ∨ c = cs)
    (hsig : ∀ r c y, E.sig r c y = 1) (hss : ∀ r c y, E.survSig r c y = E.surv r c)
    {q B : ℝ} (hb : Bounds E δ q B) (hdq : δ * q < 1)
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (r1 rp r0 : R)
    (h1 : r1 ∈ E.resp (mixBelief 1 (PMF.pure E.zero) cs))
    (hpr : rp ∈ E.resp (mixBelief p (PMF.pure E.zero) cs))
    (h0 : r0 ∈ E.resp (mixBelief 0 (PMF.pure E.zero) cs))
    (V1 Vr V0 : ℝ)
    (hV1 : V1 = E.pay r1 E.zero + δ * E.surv r1 E.zero * V1)
    (hV1c : E.pay r1 cs + δ * E.surv r1 cs * V1 ≤ V1)
    (hVr : Vr = E.pay rp E.zero + δ * E.surv rp E.zero * V1)
    (hVrc : E.pay rp cs + δ * E.surv rp cs * V0 ≤ Vr)
    (hV0 : V0 = E.pay r0 E.zero + δ * E.surv r0 E.zero * V1)
    (hV0c : E.pay r0 cs + δ * E.surv r0 cs * V0 ≤ V0) :
    E.IsMarkovPerfect cs δ p (revStrat E cs p r1 rp r0) (mu E cs p) ∧
      E.eqPayoff δ (revStrat E cs p r1 rp r0) = Vr := by
  classical
  set σ := revStrat E cs p r1 rp r0 with hσdef
  have hp1 : p ≠ 1 := ne_of_lt hp.2
  have hp0 : (0 : ℝ) ≠ p := ne_of_lt hp.1
  -- the three classes of histories
  have hshort : ∀ g, σ.short g = if Rev E cs g then r1 else if g = [] then rp else r0 := by
    intro g
    show (if mu E cs p g = 1 then r1 else if mu E cs p g = p then rp else r0) = _
    by_cases hr : Rev E cs g
    · have : mu E cs p g = 1 := by simp [mu, hr]
      rw [this, if_pos rfl, if_pos hr]
    · by_cases hne : g = []
      · have : mu E cs p g = p := by subst hne; simp [mu, not_rev_nil]
        rw [this, if_neg hp1, if_pos rfl, if_neg hr, if_pos hne]
      · have : mu E cs p g = 0 := by simp [mu, hr, hne]
        rw [this, if_neg zero_ne_one, if_neg hp0, if_neg hr, if_neg hne]
  let V : E.History → ℝ := fun g => if Rev E cs g then V1 else if g = [] then Vr else V0
  have hVz : ∀ g, V (g ++ [((), E.zero)]) = V1 := fun g => by
    simp only [V, (rev_append hz hC g E.zero).2 (Or.inr rfl), if_true]
  have hVc : ∀ g, V (g ++ [((), cs)]) = if Rev E cs g then V1 else V0 := fun g => by
    have hiff := rev_append hz hC g cs
    by_cases hr : Rev E cs g
    · simp only [V, hiff.2 (Or.inl hr), hr, if_true]
    · have : ¬ Rev E cs (g ++ [((), cs)]) := fun h => by
        rcases hiff.1 h with h | h
        · exact hr h
        · exact hz h.symm
      simp only [V, this, hr, if_false, List.append_eq_nil_iff, List.cons_ne_nil, and_false]
  have hM : 0 ≤ |V1| + |Vr| + |V0| := by positivity
  have hVb : ∀ g, |V g| ≤ |V1| + |Vr| + |V0| := fun g => by
    simp only [V]; split_ifs <;> linarith [abs_nonneg V1, abs_nonneg Vr, abs_nonneg V0]
  have hle : ∀ g c, E.pay (σ.short g) c + δ * E.surv (σ.short g) c * V (g ++ [((), c)]) ≤ V g := by
    intro g c
    rw [hshort g]
    rcases hC c with hc | hc <;> rw [hc]
    · rw [hVz]
      by_cases hr : Rev E cs g
      · simp only [V, hr, if_true]; linarith
      · by_cases hne : g = []
        · subst hne; simp only [V, not_rev_nil, if_false, if_true]; linarith
        · simp only [V, hr, hne, if_false]; linarith
    · rw [hVc]
      by_cases hr : Rev E cs g
      · simp only [V, hr, if_true]; linarith
      · by_cases hne : g = []
        · subst hne; simp only [V, not_rev_nil, if_false, if_true]; linarith
        · simp only [V, hr, hne, if_false]; linarith
  have hch : ∀ g, ∃ c, σ.long g = PMF.pure c ∧
      V g ≤ E.pay (σ.short g) c + δ * E.surv (σ.short g) c * V (g ++ [((), c)]) := by
    intro g
    refine ⟨E.zero, rfl, ?_⟩
    rw [hshort g, hVz]
    by_cases hr : Rev E cs g
    · simp only [V, hr, if_true]; linarith
    · by_cases hne : g = []
      · subst hne; simp only [V, not_rev_nil, if_false, if_true]; linarith
      · simp only [V, hr, hne, if_false]; linarith
  obtain ⟨hopt, hval⟩ := verifyD hss hb hdq σ V _ hM hVb hle hch
  have hmu : ∀ g, mu E cs p g ∈ Set.Icc (0 : ℝ) 1 := fun g => by
    unfold mu; split_ifs
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨hp.1.le, hp.2.le⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hresp : ∀ g, σ.short g ∈ E.resp (mixBelief (mu E cs p g) (σ.long g) cs) := by
    intro g
    have hl : σ.long g = PMF.pure E.zero := rfl
    rw [hl, hshort g]
    by_cases hr : Rev E cs g
    · simp only [mu, hr, if_true]; exact h1
    · by_cases hne : g = []
      · subst hne; simp only [mu, not_rev_nil, if_false, if_true]; exact hpr
      · simp only [mu, hr, hne, if_false]; exact h0
  refine ⟨⟨⟨hmu, hopt, hresp, fun g hg => bayes_ok hz hsig σ (fun _ => rfl) g hg,
    consistent hz hC hp σ (fun _ => rfl)⟩, fun g g' hgg => ⟨rfl, ?_⟩⟩, ?_⟩
  · simp only [σ, revStrat, hgg]
  · unfold Env.eqPayoff; rw [hval]; simp [V, not_rev_nil]

end

end ReputationExit.RV



namespace ReputationExit.TY

open MeasureTheory Filter Topology ChainStore
open ReputationExit.TX (EA A univ_EA xIn xIn_nonneg xIn_le_one out_toReal expect_eq prof xIn_prof_in
  xIn_prof_out mem_support_iff in_pos out_pos profOrder clip_mono coin_true coin_false clip_nonneg
  clip_le_one mixBelief_apply clip_eq xIn_inj sInf_image_const sSup_image_const)

noncomputable section

/-! ## A stage game in which `0` and `c* = 1` tie for every discount factor

The entrant's payoffs are those of the chain-store game (Table 1); the survival probabilities `f₂`
and the incumbent payoffs `v₂` are chosen so that `(f,v)(Out, Fight) = (f,v)(In, Accommodate)`. -/

/-- Survival probabilities. -/
def f2 : EntrantAction → IncumbentAction → ℝ
  | .in_, .fight => 1 / 4
  | .in_, .accommodate => 1 / 2
  | .out, .fight => 1 / 2
  | .out, .accommodate => 3 / 4

/-- Incumbent payoffs. -/
def v2 : EntrantAction → IncumbentAction → ℝ
  | .in_, .fight => 0
  | .in_, .accommodate => 1
  | .out, .fight => 1
  | .out, .accommodate => 2

def game2 : StageGame 1 (fun _ => EntrantAction) Unit where
  C := {0, 1}
  zero_mem := by simp
  u _ a c := entrantPayoff (a 0) (incumbentOf c)
  v a c := v2 (a 0) (incumbentOf c)
  f a c := f2 (a 0) (incumbentOf c)
  ρ _ _ _ := 1

abbrev G2 := game2
abbrev E2 := game2.toEnv

def fight2 : E2.C := ⟨1, by show (1 : ℝ) ∈ ({0, 1} : Set ℝ); simp⟩

def acc2 : E2.C := E2.zero

lemma mem_C (c : ℝ) : c ∈ G2.C ↔ c = 0 ∨ c = 1 := by
  show c ∈ ({0, 1} : Set ℝ) ↔ _; simp

lemma C_cases (c : E2.C) : c = acc2 ∨ c = fight2 := by
  obtain ⟨x, hx⟩ := c
  rcases (mem_C  x).1 hx with rfl | rfl
  · left; rfl
  · right; rfl

lemma acc_ne_fight : acc2 ≠ fight2 := by
  intro h; have := congrArg Subtype.val h; simp [acc2, fight2, Env.zero] at this

lemma inc_fight : incumbentOf ((fight2 : E2.C) : ℝ) = .fight := by
  simp [fight2, incumbentOf]
lemma inc_acc : incumbentOf ((acc2 : E2.C) : ℝ) = .accommodate := by
  simp [acc2, Env.zero, incumbentOf]

lemma surv_eq (r : MixedProfile A) (c : E2.C) :
    E2.surv r c = xIn r * f2 .in_ (incumbentOf c) + (1 - xIn r) * f2 .out (incumbentOf c) := by
  show StageGame.expect r (fun a => game2.f a c) = _
  rw [expect_eq]; rfl

lemma survSig_eq (r : MixedProfile A) (c : E2.C) (y : Unit) : E2.survSig r c y = E2.surv r c := by
  show StageGame.expect r (fun a => game2.f a c * game2.ρ a c y) =
    StageGame.expect r (fun a => game2.f a c)
  simp [game2]

lemma sig_eq (r : MixedProfile A) (c : E2.C) (y : Unit) : E2.sig r c y = 1 := by
  show StageGame.expect r (fun a => game2.ρ a c y) = _
  rw [expect_eq]; simp [game2]

lemma pay_eq (r : MixedProfile A) (c : E2.C) :
    E2.pay r c = xIn r * (f2 .in_ (incumbentOf c) * v2 .in_ (incumbentOf c)) +
      (1 - xIn r) * (f2 .out (incumbentOf c) * v2 .out (incumbentOf c)) := by
  show StageGame.expect r (fun a => game2.f a c * game2.v a c) = _
  rw [expect_eq]; rfl

lemma pay_fight (r : MixedProfile A) : E2.pay r fight2 = (1 - xIn r) * (1 / 2) := by
  rw [pay_eq, inc_fight]; simp only [f2, v2]; ring

lemma pay_acc (r : MixedProfile A) : E2.pay r acc2 = xIn r * (1 / 2) + (1 - xIn r) * (3 / 2) := by
  rw [pay_eq, inc_acc]; simp only [f2, v2]; ring

lemma surv_fight (r : MixedProfile A) : E2.surv r fight2 = xIn r * (1 / 4) + (1 - xIn r) * (1 / 2) := by
  rw [surv_eq, inc_fight]; rfl

lemma surv_acc (r : MixedProfile A) : E2.surv r acc2 = xIn r * (1 / 2) + (1 - xIn r) * (3 / 4) := by
  rw [surv_eq, inc_acc]; rfl

lemma tsum_C (g : E2.C → ℝ) :
    ∑' c, g c = g (acc2) + g (fight2) := by
  rw [tsum_eq_sum (s := {acc2, fight2})]
  · rw [Finset.sum_pair acc_ne_fight]
  · intro c hc
    rcases C_cases c with rfl | rfl <;> simp at hc

/-- Probability the unconditional long-run action is Fight. -/
def gF (γ : PMF E2.C) : ℝ := (γ (fight2)).toReal

lemma gacc (γ : PMF E2.C) : (γ (acc2)).toReal = 1 - gF γ := by
  have h1 : ∑' c, (γ c).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq (fun c => PMF.apply_ne_top γ c), PMF.tsum_coe]; simp
  rw [tsum_C] at h1
  unfold gF; linarith

lemma dev_eq (α : MixedProfile A) (γ : PMF E2.C) (b : EA) :
    G2.devPayoff 0 α γ b = (match b with | .in_ => 1 - 2 * gF γ | .out => 0) := by
  unfold StageGame.devPayoff
  show ∑' c : E2.C, (γ c).toReal *
    ∫ a, G2.u 0 (Function.update a 0 b) c ∂(profileMeasure α) = _
  rw [tsum_C]
  have hconst : ∀ c : E2.C, ∫ a, G2.u 0 (Function.update a 0 b) c ∂(profileMeasure α)
      = entrantPayoff b (incumbentOf c) := by
    intro c; simp [G2, game2]
  rw [hconst, hconst, gacc, inc_acc, inc_fight]
  unfold gF
  cases b <;> simp [entrantPayoff] <;> ring

lemma mem_nash (α : MixedProfile A) (γ : PMF E2.C) :
    α ∈ E2.resp γ ↔ (gF γ < 1 / 2 → xIn α = 1) ∧ (1 / 2 < gF γ → xIn α = 0) := by
  have hx0 := xIn_nonneg α
  have hx1 := xIn_le_one α
  constructor
  · intro h
    have h0 := h 0
    constructor
    · intro hg
      by_contra hne
      have hlt : xIn α < 1 := lt_of_le_of_ne hx1 hne
      have hmem : EntrantAction.out ∈ (α 0 : Measure EA).support :=
        (mem_support_iff _ _).2 ((out_pos α).2 hlt)
      have := h0 hmem .in_
      rw [dev_eq, dev_eq] at this; simp at this; linarith
    · intro hg
      by_contra hne
      have hlt : 0 < xIn α := lt_of_le_of_ne hx0 (Ne.symm hne)
      have hmem : EntrantAction.in_ ∈ (α 0 : Measure EA).support :=
        (mem_support_iff _ _).2 ((in_pos α).2 hlt)
      have := h0 hmem .out
      rw [dev_eq, dev_eq] at this; simp at this; linarith
  · rintro ⟨h1, h2⟩ i b hb b'
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    rw [mem_support_iff] at hb
    cases b
    · have hx : 0 < xIn α := (in_pos α).1 hb
      have : gF γ ≤ 1 / 2 := by
        by_contra hc; push_neg at hc; have := h2 hc; linarith
      cases b' <;> simp [dev_eq] <;> linarith
    · have hx : xIn α < 1 := (out_pos α).1 hb
      have : 1 / 2 ≤ gF γ := by
        by_contra hc; push_neg at hc; have := h1 hc; linarith
      cases b' <;> simp [dev_eq] <;> linarith

/-! ## Pure profiles and static computations -/

lemma gF_pure_fight : gF (PMF.pure (fight2)) = 1 := by
  unfold gF; simp

lemma gF_pure_acc : gF (PMF.pure (acc2)) = 0 := by
  unfold gF
  rw [PMF.pure_apply, if_neg]
  · simp
  · intro h; exact acc_ne_fight h.symm

lemma nash_fight_iff (α : MixedProfile A) :
    α ∈ E2.resp (PMF.pure (fight2)) ↔ xIn α = 0 := by
  rw [mem_nash, gF_pure_fight]; constructor
  · rintro ⟨-, h⟩; exact h (by norm_num)
  · intro h; exact ⟨fun h' => by norm_num at h', fun _ => h⟩

lemma nash_acc_iff (α : MixedProfile A) :
    α ∈ E2.resp (PMF.pure (acc2)) ↔ xIn α = 1 := by
  rw [mem_nash, gF_pure_acc]; constructor
  · rintro ⟨h, -⟩; exact h (by norm_num)
  · intro h; exact ⟨fun _ => h, fun h' => by norm_num at h'⟩

lemma gF_binary_fight (β : ℝ) :
    gF (E2.binary β (fight2)) = clip01 β := by
  unfold gF Env.binary mixTwo
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  simp only [if_true, Bool.false_eq_true, if_false]
  have hne : (fight2) ≠ E2.zero := fun h => acc_ne_fight h.symm
  rw [if_neg hne, coin_true, add_zero, ENNReal.toReal_ofReal (clip_nonneg β)]

lemma gF_binary_acc (β : ℝ) :
    gF (E2.binary β (acc2)) = 0 := by
  unfold gF Env.binary mixTwo
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  simp only [if_true, Bool.false_eq_true, if_false]
  have hne : (fight2) ≠ E2.zero := fun h => acc_ne_fight h.symm
  have hne' : (fight2) ≠ acc2 := fun h => acc_ne_fight h.symm
  rw [if_neg hne', if_neg hne]; simp

lemma gF_binary_mono (c : E2.C) {β₁ β₂ : ℝ} (h : β₁ ≤ β₂) :
    gF (E2.binary β₁ c) ≤ gF (E2.binary β₂ c) := by
  rcases C_cases c with rfl | rfl
  · rw [gF_binary_acc, gF_binary_acc]
  · rw [gF_binary_fight, gF_binary_fight]; exact clip_mono h

theorem monotone : G2.Monotone := by
  refine ⟨profOrder.toLattice, ?_⟩
  let _ := profOrder
  intro c
  have hle : ∀ α β : MixedProfile A, α ≤ β ↔ xIn α ≤ xIn β := fun _ _ => Iff.rfl
  have hlt : ∀ α β : MixedProfile A, α < β ↔ xIn α < xIn β := fun _ _ => Iff.rfl
  refine ⟨?_, ?_, ?_⟩
  · intro α β hab
    rw [hlt] at hab
    show E2.surv β c < E2.surv α c
    rcases C_cases  c with rfl | rfl
    · rw [surv_acc, surv_acc]; nlinarith
    · rw [surv_fight, surv_fight]; nlinarith
  · intro α β hab
    rw [hle] at hab
    show StageGame.expect β _ ≤ StageGame.expect α _
    rw [expect_eq, expect_eq]
    rcases C_cases  c with rfl | rfl
    · simp [G2, game2, inc_acc, v2]; linarith
    · simp [G2, game2, inc_fight, v2]; linarith
  · intro β₁ _ β₂ _ hβ s hs t ht
    have hg := gF_binary_mono  c hβ
    rcases le_total s t with hst | hts
    · rw [inf_eq_left.2 hst, sup_eq_right.2 hst]; exact ⟨hs, ht⟩
    · rcases eq_or_lt_of_le hts with heq | hlt'
      · rw [heq, inf_idem, sup_idem]; exact ⟨hs, heq ▸ ht⟩
      · rw [inf_eq_right.2 hts, sup_eq_left.2 hts]
        rw [hlt] at hlt'
        have hs' := (mem_nash  s _).1 hs
        have ht' := (mem_nash  t _).1 ht
        have g2 : gF (E2.binary β₂ c) ≤ 1 / 2 := by
          by_contra hc; push Not at hc; have := hs'.2 hc; linarith [xIn_nonneg t]
        have g1 : 1 / 2 ≤ gF (E2.binary β₁ c) := by
          by_contra hc; push Not at hc; have := ht'.1 hc; linarith [xIn_le_one s]
        constructor
        · rw [mem_nash]; constructor
          · intro h'; linarith
          · intro h'; linarith
        · rw [mem_nash]; constructor
          · intro h'; linarith
          · intro h'; linarith


lemma gF_mix (μ : ℝ) (h0 : 0 ≤ μ) (h1 : μ ≤ 1) (τ : PMF E2.C) :
    gF (mixBelief μ τ (fight2)) = μ * gF τ + (1 - μ) := by
  unfold gF
  rw [mixBelief_apply, clip_eq μ h0 h1]
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (PMF.apply_ne_top _ _))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (PMF.apply_ne_top _ _)), ENNReal.toReal_mul,
    ENNReal.toReal_mul,
    ENNReal.toReal_ofReal h0, ENNReal.toReal_ofReal (by linarith)]
  simp

lemma nash_in (γ : PMF E2.C) (hg : gF γ < 1 / 2) : prof .in_ ∈ E2.resp γ := by
  rw [mem_nash]; refine ⟨fun _ => xIn_prof_in, fun h' => by linarith⟩

lemma nash_out (γ : PMF E2.C) (hg : 1 / 2 < gF γ) : prof .out ∈ E2.resp γ := by
  rw [mem_nash]; refine ⟨fun h' => by linarith, fun _ => xIn_prof_out⟩

/-! ## Clause (1): a Markov equilibrium with payoff `K` -/

end

end ReputationExit.TY



namespace ReputationExit.TY

open MeasureTheory Filter Topology ChainStore ReputationExit.ValueAux
open ReputationExit.TX (EA A xIn xIn_nonneg xIn_le_one prof xIn_prof_in xIn_prof_out clip_eq xIn_inj
  sInf_image_const sSup_image_const)

noncomputable section

lemma inc0 : incumbentOf 0 = .accommodate := by simp [incumbentOf]
lemma inc1 : incumbentOf 1 = .fight := by simp [incumbentOf]

instance finC2 : Finite G2.C := by
  show Finite ↥({0, 1} : Set ℝ); infer_instance

instance discC2 : DiscreteTopology G2.C := by
  show DiscreteTopology ↥({0, 1} : Set ℝ); infer_instance

lemma standing2 : G2.Standing := by
  refine ⟨⟨?_, fun i => continuous_of_discreteTopology, ⟨1, ?_⟩, continuous_of_discreteTopology,
    ⟨2, ?_⟩, ?_, ?_, fun _ _ _ => measurable_const⟩, ?_, ⟨1 / 4, by norm_num,
    continuous_of_discreteTopology, ?_⟩⟩
  · show ({0, 1} : Set ℝ).Countable
    exact (Set.countable_singleton _).insert _
  · intro i a c _
    show |entrantPayoff (a 0) (incumbentOf c)| ≤ 1
    generalize a 0 = b; generalize incumbentOf c = d
    cases b <;> cases d <;> norm_num [entrantPayoff]
  · intro a c _
    show |v2 (a 0) (incumbentOf c)| ≤ 2
    generalize a 0 = b; generalize incumbentOf c = d
    cases b <;> cases d <;> norm_num [v2]
  · intro a c _
    show 0 ≤ v2 (a 0) (incumbentOf c)
    generalize a 0 = b; generalize incumbentOf c = d
    cases b <;> cases d <;> norm_num [v2]
  · intro a c _ y; show (0 : ℝ) ≤ 1; norm_num
  · intro a c _; show ∑ _y : Unit, (1 : ℝ) = 1; simp
  · intro a c _
    show 0 < f2 (a 0) (incumbentOf c) ∧ f2 (a 0) (incumbentOf c) ≤ 1 - 1 / 4
    generalize a 0 = b; generalize incumbentOf c = d
    cases b <;> cases d <;> norm_num [f2]

lemma A1_2 : G2.Assumption1 := by
  intro a m hm
  have hC : ∀ c, c ∈ G2.C ↔ c = 0 ∨ c = 1 := fun c => mem_C c
  have key1 : G2.f a 1 * (G2.v a 1 + m) < G2.f a 0 * (G2.v a 0 + m) := by
    show f2 (a 0) (incumbentOf 1) * (v2 (a 0) (incumbentOf 1) + m) <
      f2 (a 0) (incumbentOf 0) * (v2 (a 0) (incumbentOf 0) + m)
    rw [inc0, inc1]; generalize a 0 = b
    cases b <;> norm_num [f2, v2] <;> nlinarith
  have key2 : G2.v a 1 < G2.v a 0 := by
    show v2 (a 0) (incumbentOf 1) < v2 (a 0) (incumbentOf 0)
    rw [inc0, inc1]; generalize a 0 = b
    cases b <;> norm_num [v2]
  constructor
  · ext c
    simp only [Set.mem_sep_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hc, hmax⟩
      rcases (hC c).1 hc with rfl | rfl
      · rfl
      · exfalso; have := hmax 0 ((hC 0).2 (Or.inl rfl)); linarith
    · rintro rfl
      refine ⟨(hC 0).2 (Or.inl rfl), fun d hd => ?_⟩
      rcases (hC d).1 hd with rfl | rfl
      · exact le_rfl
      · exact key1.le
  · ext c
    simp only [Set.mem_sep_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hc, hmax⟩
      rcases (hC c).1 hc with rfl | rfl
      · rfl
      · exfalso; have := hmax 0 ((hC 0).2 (Or.inl rfl)); linarith
    · rintro rfl
      refine ⟨(hC 0).2 (Or.inl rfl), fun d hd => ?_⟩
      rcases (hC d).1 hd with rfl | rfl
      · exact le_rfl
      · exact key2.le

/-! ## Values at discount `δ` -/

/-- The common Stackelberg and static value `w(δ) = (1/2)/(1 - δ/2)`. -/
def w (δ : ℝ) : ℝ := (1 / 2) / (1 - δ / 2)

lemma w_mul {δ : ℝ} (hδ : δ < 2) : w δ * (1 - δ / 2) = 1 / 2 := by
  unfold w; exact div_mul_cancel₀ _ (by linarith)

lemma w_fix {δ : ℝ} (hδ : δ < 2) : w δ = 1 / 2 + δ * (1 / 2) * w δ := by
  linear_combination (w_mul hδ)

lemma w_pos {δ : ℝ} (hδ : δ < 2) : 0 < w δ := by unfold w; apply div_pos <;> linarith

lemma w_le_one {δ : ℝ} (hδ : δ ≤ 1) : w δ ≤ 1 := by
  unfold w; rw [div_le_one (by linarith)]; linarith

lemma w_ge_half {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 2) : 1 / 2 ≤ w δ := by
  unfold w; rw [le_div_iff₀ (by linarith)]; nlinarith

lemma rv_fight2 (δ : ℝ) (r : MixedProfile A) (hr : xIn r = 0) :
    E2.repeatedValue δ r fight2 = w δ := by
  unfold Env.repeatedValue w; rw [pay_fight, surv_fight, hr]; ring_nf

lemma rv_acc2 (δ : ℝ) (r : MixedProfile A) (hr : xIn r = 1) :
    E2.repeatedValue δ r acc2 = w δ := by
  unfold Env.repeatedValue w; rw [pay_acc, surv_acc, hr]; ring_nf

lemma lowerResp_fight2 (δ : ℝ) : E2.lowerResp δ fight2 = w δ :=
  sInf_image_const _ _ _ ⟨prof .out, (nash_fight_iff _).2 xIn_prof_out⟩
    (fun r hr => rv_fight2 δ r ((nash_fight_iff r).1 hr))

lemma lowerResp_acc2 (δ : ℝ) : E2.lowerResp δ acc2 = w δ :=
  sInf_image_const _ _ _ ⟨prof .in_, (nash_acc_iff _).2 xIn_prof_in⟩
    (fun r hr => rv_acc2 δ r ((nash_acc_iff r).1 hr))

lemma upperResp_acc2 (δ : ℝ) : E2.upperResp δ acc2 = w δ :=
  sSup_image_const _ _ _ ⟨prof .in_, (nash_acc_iff _).2 xIn_prof_in⟩
    (fun r hr => rv_acc2 δ r ((nash_acc_iff r).1 hr))

lemma lowerResp_all2 (δ : ℝ) (c : E2.C) : E2.lowerResp δ c = w δ := by
  rcases C_cases c with rfl | rfl
  · exact lowerResp_acc2 δ
  · exact lowerResp_fight2 δ

lemma hcs2 (δ : ℝ) : E2.IsLowerStackelbergAction δ fight2 := by
  intro d; rw [lowerResp_all2, lowerResp_all2]

lemma lowerSt2 (δ : ℝ) : E2.lowerStackelberg δ = w δ := by
  unfold Env.lowerStackelberg
  have : Set.range (E2.lowerResp δ) = {w δ} := by
    ext x; constructor
    · rintro ⟨c, rfl⟩; exact lowerResp_all2 δ c
    · rintro rfl; exact ⟨fight2, lowerResp_all2 δ _⟩
  rw [this, csSup_singleton]

lemma upperStatic2 (δ : ℝ) : E2.upperStatic δ = w δ := upperResp_acc2 δ

lemma conn2 : G2.ConnectedNash fight2 := by
  intro β hβ
  have hg : gF (E2.binary β fight2) = β := by
    rw [gF_binary_fight, clip_eq β hβ.1 hβ.2]
  show IsPreconnected (E2.resp (E2.binary β fight2))
  rcases lt_trichotomy β (1 / 2) with h | h | h
  · apply Set.Subsingleton.isPreconnected
    intro x hx y hy
    have hx' := ((mem_nash x _).1 hx).1 (by rw [hg]; exact h)
    have hy' := ((mem_nash y _).1 hy).1 (by rw [hg]; exact h)
    exact xIn_inj (hx'.trans hy'.symm)
  · have : E2.resp (E2.binary β fight2) = Set.univ := by
      ext x
      simp only [Set.mem_univ, iff_true]
      rw [mem_nash, hg, h]
      exact ⟨fun h' => absurd h' (lt_irrefl _), fun h' => absurd h' (lt_irrefl _)⟩
    rw [this]; exact isPreconnected_univ
  · apply Set.Subsingleton.isPreconnected
    intro x hx y hy
    have hx' := ((mem_nash x _).1 hx).2 (by rw [hg]; exact h)
    have hy' := ((mem_nash y _).1 hy).2 (by rw [hg]; exact h)
    exact xIn_inj (hx'.trans hy'.symm)

lemma nzsv2 : G2.NashZeroSingleValued := by
  refine ⟨prof .in_, ?_⟩
  ext x
  show x ∈ E2.resp (PMF.pure acc2) ↔ _
  rw [nash_acc_iff, Set.mem_singleton_iff]
  constructor
  · intro hx; exact xIn_inj (hx.trans xIn_prof_in.symm)
  · rintro rfl; exact xIn_prof_in

lemma pay_in_acc2 : E2.pay (prof .in_) acc2 = 1 / 2 := by rw [pay_acc, xIn_prof_in]; ring
lemma pay_in_fight2 : E2.pay (prof .in_) fight2 = 0 := by rw [pay_fight, xIn_prof_in]; ring
lemma pay_out_acc2 : E2.pay (prof .out) acc2 = 3 / 2 := by rw [pay_acc, xIn_prof_out]; ring
lemma pay_out_fight2 : E2.pay (prof .out) fight2 = 1 / 2 := by rw [pay_fight, xIn_prof_out]; ring
lemma surv_in_acc2 : E2.surv (prof .in_) acc2 = 1 / 2 := by rw [surv_acc, xIn_prof_in]; ring
lemma surv_in_fight2 : E2.surv (prof .in_) fight2 = 1 / 4 := by rw [surv_fight, xIn_prof_in]; ring
lemma surv_out_acc2 : E2.surv (prof .out) acc2 = 3 / 4 := by rw [surv_acc, xIn_prof_out]; ring
lemma surv_out_fight2 : E2.surv (prof .out) fight2 = 1 / 2 := by rw [surv_fight, xIn_prof_out]; ring

lemma not_weak2 {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) : ¬ E2.WeakIC δ fight2 := by
  intro hw
  have hr : prof .in_ ∈ E2.resp (E2.binary 0 fight2) := by
    apply nash_in; rw [gF_binary_fight]; simp [clip01]
  have := hw 0 ⟨le_rfl, zero_le_one⟩ _ hr
  rw [upperStatic2, lowerSt2] at this
  have e1 : E2.pay (prof .in_) E2.zero = 1 / 2 := pay_in_acc2
  have e2 : E2.surv (prof .in_) E2.zero = 1 / 2 := surv_in_acc2
  rw [e1, e2, pay_in_fight2, surv_in_fight2] at this
  have := w_pos (δ := δ) (by linarith)
  nlinarith

lemma not_asym : ¬ E2.AsymptoticWeakIC (fun _ => fight2) := by
  rintro ⟨δl, hδl, h⟩
  set δ := max δl 0 / 2 + 1 / 2 with hδ
  have h0 : 0 ≤ max δl 0 := le_max_right _ _
  have h1 : max δl 0 < 1 := max_lt hδl one_pos
  exact not_weak2 (δ := δ) (by linarith) (by linarith)
    (h δ ⟨by linarith [le_max_left δl 0], by linarith⟩ (by linarith))

end

end ReputationExit.TY



namespace ReputationExit.TY

open MeasureTheory Filter Topology ChainStore ReputationExit.ValueAux Set
open ReputationExit.TX (EA A xIn xIn_nonneg xIn_le_one prof xIn_prof_in xIn_prof_out clip_eq xIn_inj)

noncomputable section

/-! ## Bounds at discount `δ` -/

lemma pay_nn2 (r : MixedProfile A) (c : E2.C) : 0 ≤ E2.pay r c := by
  have hx0 := xIn_nonneg r; have hx1 := xIn_le_one r
  rcases C_cases c with rfl | rfl
  · rw [pay_acc]; nlinarith
  · rw [pay_fight]; nlinarith

lemma pay_le2 (r : MixedProfile A) (c : E2.C) : E2.pay r c ≤ 3 / 2 := by
  have hx0 := xIn_nonneg r; have hx1 := xIn_le_one r
  rcases C_cases c with rfl | rfl
  · rw [pay_acc]; nlinarith
  · rw [pay_fight]; nlinarith

lemma surv_nn2 (r : MixedProfile A) (c : E2.C) : 0 ≤ E2.surv r c := by
  have hx0 := xIn_nonneg r; have hx1 := xIn_le_one r
  rcases C_cases c with rfl | rfl
  · rw [surv_acc]; nlinarith
  · rw [surv_fight]; nlinarith

lemma surv_le2 (r : MixedProfile A) (c : E2.C) : E2.surv r c ≤ 3 / 4 := by
  have hx0 := xIn_nonneg r; have hx1 := xIn_le_one r
  rcases C_cases c with rfl | rfl
  · rw [surv_acc]; nlinarith
  · rw [surv_fight]; nlinarith

lemma bnds2 {δ : ℝ} (hδ : 0 ≤ δ) : Bounds E2 δ (3 / 4) (3 / 2) where
  hδ := hδ
  hq := by norm_num
  hB := by norm_num
  hss r c y := by rw [survSig_eq]; exact surv_nn2 r c
  hsum r c := by simp [survSig_eq, surv_le2 r c]
  hpay r c := by rw [abs_of_nonneg (pay_nn2 r c)]; exact pay_le2 r c

/-! ## Every sequential equilibrium pays at least `w(δ)` -/

lemma se_ge2 {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) (p : ℝ) (σ : E2.Strategy) (μ : E2.History → ℝ)
    (hse : E2.IsSequentialEquilibrium fight2 δ p σ μ) :
    w δ ≤ E2.eqPayoff δ σ := by
  have hw0 := w_pos (δ := δ) (by linarith [hδ.2])
  have hwf := w_fix (δ := δ) (by linarith [hδ.2])
  have h1 := hse.2.1 [] (fun _ => PMF.pure E2.zero)
  have h2 := V_le_cont E2 (bnds2 hδ.1.le) (by nlinarith [hδ.2]) (fun _ => PMF.pure E2.zero)
    σ.short (fun _ => w δ) (w δ) hw0.le (fun _ => by rw [abs_of_pos hw0]) (fun g => by
      rw [w_pure]
      simp only [survSig_eq, Finset.univ_unique, Finset.sum_singleton]
      have e1 := pay_acc (σ.short g)
      have e2 := surv_acc (σ.short g)
      simp only [acc2] at e1 e2
      rw [e1, e2]
      have hx0 := xIn_nonneg (σ.short g)
      have hx1 := xIn_le_one (σ.short g)
      have : 0 ≤ (1 - xIn (σ.short g)) * (δ * w δ) :=
        mul_nonneg (by linarith) (mul_nonneg hδ.1.le hw0.le)
      nlinarith) []
  exact h2.trans h1

/-! ## The revealing Markov perfect equilibrium pays `w(δ)` -/

lemma reveal2 {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) (p : ℝ) (hp : p ∈ Ioo (1 / 2 : ℝ) 1) :
    w δ ∈ E2.markovPayoffs fight2 δ p := by
  have hp' : p ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hp.1], hp.2⟩
  have hw0 := w_pos (δ := δ) (by linarith [hδ.2])
  have hwf := w_fix (δ := δ) (by linarith [hδ.2])
  have hw1 := w_le_one (δ := δ) hδ.2.le
  have hwh := w_ge_half (δ := δ) hδ.1.le (by linarith [hδ.2])
  have gz : gF (PMF.pure E2.zero) = 0 := gF_pure_acc
  have a1 : E2.pay (prof .in_) E2.zero = 1 / 2 := pay_in_acc2
  have a2 : E2.surv (prof .in_) E2.zero = 1 / 2 := surv_in_acc2
  have a3 : E2.pay (prof .out) E2.zero = 3 / 2 := pay_out_acc2
  have a4 : E2.surv (prof .out) E2.zero = 3 / 4 := surv_out_acc2
  have hd0 := hδ.1; have hd1 := hδ.2
  obtain ⟨hm, hv⟩ := RV.reveal_mpeD (E := E2) (cs := fight2) (δ := δ) acc_ne_fight C_cases
    sig_eq survSig_eq (bnds2 hδ.1.le) (by nlinarith) hp' (prof .in_) (prof .in_) (prof .out)
    (by apply nash_in; rw [gF_mix 1 zero_le_one le_rfl, gz]; norm_num)
    (by apply nash_in; rw [gF_mix p hp'.1.le hp'.2.le, gz]; linarith [hp.1])
    (by apply nash_out; rw [gF_mix 0 le_rfl zero_le_one, gz]; norm_num)
    (w δ) (w δ) (3 / 2 + δ * (3 / 4) * w δ)
    (by rw [a1, a2]; linarith)
    (by rw [pay_in_fight2, surv_in_fight2]; nlinarith [mul_pos hd0 hw0])
    (by rw [a1, a2]; linarith)
    (by
      rw [pay_in_fight2, surv_in_fight2]
      have b1 : δ * δ ≤ 1 := by nlinarith
      have b2 : δ * δ * w δ ≤ w δ := by nlinarith
      nlinarith)
    (by rw [a3, a4])
    (by
      rw [pay_out_fight2, surv_out_fight2]
      have b3 : 0 ≤ δ * w δ := mul_nonneg hd0.le hw0.le
      nlinarith)
  exact ⟨_, _, hm, hv.symm⟩

lemma lowerMarkov2 {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) (p : ℝ) (hp : p ∈ Ioo (1 / 2 : ℝ) 1) :
    (E2.markovPayoffs fight2 δ p).Nonempty ∧ E2.lowerMarkov fight2 δ p = w δ := by
  have h3 := reveal2 hδ p hp
  have lb : ∀ x ∈ E2.markovPayoffs fight2 δ p, w δ ≤ x := by
    rintro x ⟨σ, μ, hm, rfl⟩; exact se_ge2 hδ p σ μ hm.1
  exact ⟨⟨_, h3⟩, le_antisymm (csInf_le ⟨_, lb⟩ h3) (le_csInf ⟨_, h3⟩ lb)⟩

instance : CompactSpace EA := Finite.compactSpace
instance : BorelSpace EA := ⟨by rw [borel_eq_top_of_discrete]; rfl⟩
instance : Nonempty EA := ⟨.in_⟩

theorem theorem_3_v2_false : ¬ (∀ {n : ℕ} {A : Fin n → Type} {Y : Type} [∀ i, MeasurableSpace (A i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, TopologicalSpace.MetrizableSpace (A i)] [∀ i, BorelSpace (A i)] [∀ i, Nonempty (A i)]
    [Fintype Y]
    (G : StageGame n A Y) (hG : G.Standing) (hA1 : G.Assumption1) (cs : ℝ → G.toEnv.C)
    (hcs : ∀ δ ∈ Set.Ioo (0 : ℝ) 1, G.toEnv.IsLowerStackelbergAction δ (cs δ))
    (hconn : ∀ δ ∈ Set.Ioo (0 : ℝ) 1, G.ConnectedNash (cs δ)),
    (G.toEnv.AsymptoticStrictIC cs → ∀ p ∈ Set.Ioo (0 : ℝ) 1,
      (∀ᶠ δ in 𝓝[<] (1 : ℝ), (G.toEnv.markovPayoffs (cs δ) δ p).Nonempty) ∧
      Tendsto (fun δ => |G.toEnv.lowerMarkov (cs δ) δ p - G.toEnv.lowerStackelberg δ|)
        (𝓝[<] (1 : ℝ)) (𝓝 0)) ∧
    (G.Monotone → G.NashZeroSingleValued → ¬ G.toEnv.AsymptoticWeakIC cs →
      ∃ ε > 0, ∃ᶠ q in 𝓝[<] (1 : ℝ) ×ˢ 𝓝[<] (1 : ℝ),
        G.toEnv.markovPayoffs (cs q.1) q.1 q.2 = ∅ ∨
          ε ≤ |G.toEnv.lowerMarkov (cs q.1) q.1 q.2 - G.toEnv.lowerStackelberg q.1|)) := by
  intro h
  obtain ⟨ε, hε, hfreq⟩ := (h (G := G2) standing2 A1_2 (fun _ => fight2) (fun δ _ => hcs2 δ)
    (fun _ _ => conn2)).2 monotone nzsv2 not_asym
  have hev : ∀ᶠ q in 𝓝[<] (1 : ℝ) ×ˢ 𝓝[<] (1 : ℝ), q.1 ∈ Ioo (0 : ℝ) 1 ∧ q.2 ∈ Ioo (1 / 2 : ℝ) 1 :=
    Eventually.prod_mk (Ioo_mem_nhdsLT (by norm_num)) (Ioo_mem_nhdsLT (by norm_num))
  obtain ⟨q, hq1, hq2, hq3⟩ := (hfreq.and_eventually hev).exists
  obtain ⟨hne, hlow⟩ := lowerMarkov2 hq2 q.2 hq3
  rcases hq1 with h1 | h1
  · rw [h1] at hne; exact Set.not_nonempty_empty hne
  · rw [hlow, lowerSt2] at h1; norm_num at h1; linarith

end

end ReputationExit.TY

open Filter Set Topology ReputationExit in
theorem solution : ¬ (∀ {n : ℕ} {A : Fin n → Type} {Y : Type} [∀ i, MeasurableSpace (A i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, TopologicalSpace.MetrizableSpace (A i)] [∀ i, BorelSpace (A i)] [∀ i, Nonempty (A i)]
    [Fintype Y]
    (G : StageGame n A Y) (hG : G.Standing) (hA1 : G.Assumption1) (cs : ℝ → G.toEnv.C)
    (hcs : ∀ δ ∈ Set.Ioo (0 : ℝ) 1, G.toEnv.IsLowerStackelbergAction δ (cs δ))
    (hconn : ∀ δ ∈ Set.Ioo (0 : ℝ) 1, G.ConnectedNash (cs δ)),
    (G.toEnv.AsymptoticStrictIC cs → ∀ p ∈ Set.Ioo (0 : ℝ) 1,
      (∀ᶠ δ in 𝓝[<] (1 : ℝ), (G.toEnv.markovPayoffs (cs δ) δ p).Nonempty) ∧
      Tendsto (fun δ => |G.toEnv.lowerMarkov (cs δ) δ p - G.toEnv.lowerStackelberg δ|)
        (𝓝[<] (1 : ℝ)) (𝓝 0)) ∧
    (G.Monotone → G.NashZeroSingleValued → ¬ G.toEnv.AsymptoticWeakIC cs →
      ∃ ε > 0, ∃ᶠ q in 𝓝[<] (1 : ℝ) ×ˢ 𝓝[<] (1 : ℝ),
        G.toEnv.markovPayoffs (cs q.1) q.1 q.2 = ∅ ∨
          ε ≤ |G.toEnv.lowerMarkov (cs q.1) q.1 q.2 - G.toEnv.lowerStackelberg q.1|)) :=
  ReputationExit.TY.theorem_3_v2_false

