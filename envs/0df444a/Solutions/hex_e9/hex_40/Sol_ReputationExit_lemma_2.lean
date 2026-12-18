-- Prove2me | solution 1 for ReputationExit.lemma_2
-- status  : ACCEPTED   (disprove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:22:07.966736+00:00
-- url     : https://prove2.me/submissions/a389c893-e70b-43fe-8215-f1c6729022d0

import Definitions.hex_79.hex_27.Def_ReputationExit_Model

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

end ReputationExit.ValueAux

namespace ReputationExit.Lemma2CE

open MeasureTheory Filter Topology

noncomputable section

abbrev A : Fin 1 → Type := fun _ => Bool

/-- The counterexample stage game. -/
def G : StageGame 1 A Unit where
  C := {0, 1}
  zero_mem := by simp
  u := fun _ a c => c * (if a 0 then 1 else 0)
  v := fun a c => (if a 0 then 1 else 1 / 2) - c / 2
  f := fun _ _ => 9 / 10
  ρ := fun _ _ _ => 1

abbrev E := G.toEnv

def zero : E.C := E.zero
def one : E.C := ⟨1, by simp [E, G, StageGame.toEnv]⟩

lemma C_cases (c : E.C) : c = zero ∨ c = one := by
  obtain ⟨x, hx⟩ := c
  have : x = 0 ∨ x = 1 := by simpa [E, G, StageGame.toEnv] using hx
  rcases this with rfl | rfl
  · left; rfl
  · right; rfl

lemma zero_ne_one' : zero ≠ one := by
  intro h; have := congrArg Subtype.val h; simp [zero, one, Env.zero] at this

instance probPM (r : MixedProfile A) : IsProbabilityMeasure (profileMeasure r) := by
  unfold profileMeasure; infer_instance

/-- Pure profile. -/
def prof (b : Bool) : MixedProfile A := fun _ => ⟨Measure.dirac b, inferInstance⟩

lemma profileMeasure_prof (b : Bool) : profileMeasure (prof b) = Measure.dirac (fun _ => b) := by
  show Measure.pi (fun _ : Fin 1 => Measure.dirac b) = _
  apply Measure.pi_eq
  intro s hs
  rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
  simp only [Fin.prod_univ_one]
  rw [Measure.dirac_apply' _ (hs 0)]
  by_cases hb : b ∈ s 0
  · have : (fun _ : Fin 1 => b) ∈ Set.univ.pi s := by
      simp only [Set.mem_pi, Set.mem_univ, true_implies]; intro i; fin_cases i; exact hb
    simp [Set.indicator_of_mem this, Set.indicator_of_mem hb]
  · have : (fun _ : Fin 1 => b) ∉ Set.univ.pi s := by
      simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall]; exact ⟨0, hb⟩
    simp [Set.indicator_of_notMem this, Set.indicator_of_notMem hb]

lemma expect_prof (b : Bool) (g : (∀ i, A i) → ℝ) : StageGame.expect (prof b) g = g (fun _ => b) := by
  unfold StageGame.expect; rw [profileMeasure_prof, integral_dirac]

lemma expect_const (r : MixedProfile A) (k : ℝ) : StageGame.expect r (fun _ => k) = k := by
  unfold StageGame.expect; simp

lemma expect_bounds (r : MixedProfile A) (g : (∀ i, A i) → ℝ) (lo hi : ℝ) (hlo : ∀ a, lo ≤ g a)
    (hhi : ∀ a, g a ≤ hi) : lo ≤ StageGame.expect r g ∧ StageGame.expect r g ≤ hi := by
  unfold StageGame.expect
  constructor
  · calc lo = ∫ _, lo ∂(profileMeasure r) := by simp
      _ ≤ _ := integral_mono (Integrable.of_finite) (Integrable.of_finite) hlo
  · calc _ ≤ ∫ _, hi ∂(profileMeasure r) := integral_mono (Integrable.of_finite) (Integrable.of_finite) hhi
      _ = hi := by simp

lemma surv_eq (r : MixedProfile A) (c : E.C) : E.surv r c = 9 / 10 := by
  show StageGame.expect r (fun a => G.f a c) = _; exact expect_const r _

lemma survSig_eq (r : MixedProfile A) (c : E.C) (y : Unit) : E.survSig r c y = 9 / 10 := by
  show StageGame.expect r (fun a => G.f a c * G.ρ a c y) = _
  simp only [G, mul_one]; exact expect_const r _

lemma sig_eq (r : MixedProfile A) (c : E.C) (y : Unit) : E.sig r c y = 1 := by
  show StageGame.expect r (fun a => G.ρ a c y) = _; exact expect_const r _

lemma pay_prof (b : Bool) (c : E.C) :
    E.pay (prof b) c = 9 / 10 * ((if b then 1 else 1 / 2) - c.val / 2) := by
  show StageGame.expect (prof b) (fun a => G.f a c * G.v a c) = _
  rw [expect_prof]; simp [G]

lemma pay_bounds (r : MixedProfile A) (c : E.C) : 0 ≤ E.pay r c ∧ E.pay r c ≤ 9 / 10 := by
  show 0 ≤ StageGame.expect r (fun a => G.f a c * G.v a c) ∧
    StageGame.expect r (fun a => G.f a c * G.v a c) ≤ 9 / 10
  apply expect_bounds
  · intro a; rcases C_cases c with rfl | rfl <;> simp [G, zero, one, Env.zero] <;> split_ifs <;> norm_num
  · intro a; rcases C_cases c with rfl | rfl <;> simp [G, zero, one, Env.zero] <;> split_ifs <;> norm_num

lemma pay_zero_ge (r : MixedProfile A) : 9 / 20 ≤ E.pay r zero := by
  show 9 / 20 ≤ StageGame.expect r (fun a => G.f a zero * G.v a zero)
  apply (expect_bounds r _ (9 / 20) 1 _ _).1
  · intro a; simp [G, zero, Env.zero]; split_ifs <;> norm_num
  · intro a; simp [G, zero, Env.zero]; split_ifs <;> norm_num

/-! ## Standing assumptions -/

lemma mem_C (c : ℝ) : c ∈ G.C ↔ c = 0 ∨ c = 1 := by
  show c ∈ ({0, 1} : Set ℝ) ↔ _; simp

lemma hStanding : G.Standing := by
  refine ⟨⟨?_, ?_, ⟨1, ?_⟩, ?_, ⟨1, ?_⟩, ?_, ?_, ?_⟩, ?_, ⟨1 / 10, ?_⟩⟩
  · exact Set.Countable.insert _ (Set.countable_singleton _)
  · intro i
    exact (continuous_subtype_val.comp continuous_snd).mul
      ((continuous_of_discreteTopology (f := fun a : (∀ i, A i) => if a 0 then (1:ℝ) else 0)).comp
        continuous_fst)
  · intro i a c hc
    rcases (mem_C c).1 hc with rfl | rfl <;> simp [G] <;> split_ifs <;> norm_num
  · exact ((continuous_of_discreteTopology
      (f := fun a : (∀ i, A i) => if a 0 then (1:ℝ) else 1 / 2)).comp continuous_fst).sub
      ((continuous_subtype_val.comp continuous_snd).div_const 2)
  · intro a c hc
    rcases (mem_C c).1 hc with rfl | rfl <;> simp [G] <;> split_ifs <;> norm_num
  · intro a c hc
    rcases (mem_C c).1 hc with rfl | rfl <;> simp [G] <;> split_ifs <;> norm_num
  · intro a c hc y; simp [G]
  · intro c hc y; exact measurable_const
  · intro a c hc; simp [G]
  · refine ⟨by norm_num, continuous_const, fun a c hc => ⟨by simp [G], by simp [G]; norm_num⟩⟩

lemma hA1 : G.Assumption1 := by
  intro a m hm
  have key : ∀ c ∈ G.C, (∀ d ∈ G.C, G.v a d ≤ G.v a c) → c = 0 := by
    intro c hc hmax
    rcases (mem_C c).1 hc with rfl | rfl
    · rfl
    · exfalso; have := hmax 0 ((mem_C 0).2 (Or.inl rfl)); simp [G] at this; linarith
  have v0 : ∀ d ∈ G.C, G.v a d ≤ G.v a 0 := by
    intro d hd; rcases (mem_C d).1 hd with rfl | rfl <;> simp [G]
  constructor
  · ext c; simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]; constructor
    · rintro ⟨hc, hmax⟩
      refine key c hc (fun d hd => ?_)
      have := hmax d hd; simp only [G] at this ⊢; linarith
    · rintro rfl
      refine ⟨G.zero_mem, fun d hd => ?_⟩
      have := v0 d hd; simp only [G] at this ⊢; linarith
  · ext c; simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]; constructor
    · rintro ⟨hc, hmax⟩; exact key c hc hmax
    · rintro rfl; exact ⟨G.zero_mem, v0⟩

/-! ## Nash correspondence -/

lemma devPayoff_eq (i : Fin 1) (α : MixedProfile A) (γ : PMF G.C) (b : Bool) :
    G.devPayoff i α γ b = (∑' c : G.C, (γ c).toReal * c.val) * (if b then 1 else 0) := by
  unfold StageGame.devPayoff
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  have : ∀ c : G.C, ∫ a, G.u 0 (Function.update a 0 b) c ∂(profileMeasure α) =
      c.val * (if b then 1 else 0) := by
    intro c; simp [G]
  simp_rw [this, ← mul_assoc]
  exact tsum_mul_right

lemma S_nonneg (γ : PMF G.C) : 0 ≤ ∑' c : G.C, (γ c).toReal * c.val := by
  apply tsum_nonneg; intro c
  rcases (mem_C c.val).1 c.2 with h | h <;> rw [h] <;> positivity

lemma true_best (i : Fin 1) (α : MixedProfile A) (γ : PMF G.C) : true ∈ G.bestReplies i α γ := by
  intro b'; rw [devPayoff_eq, devPayoff_eq]
  have := S_nonneg γ
  cases b' <;> simp [this]

lemma support_dirac_sub (b : Bool) : (Measure.dirac b).support ⊆ {b} := by
  intro x hx
  rw [Measure.mem_support_iff_forall] at hx
  have := hx {x} (isOpen_discrete _ |>.mem_nhds rfl)
  rw [Measure.dirac_apply' _ (measurableSet_singleton x)] at this
  by_contra hne
  have hb : b ∉ ({x} : Set Bool) := fun h => hne (Set.mem_singleton_iff.1 h).symm
  simp [Set.indicator_of_notMem hb] at this

lemma prof_true_nash (γ : PMF G.C) : prof true ∈ G.nash γ := by
  intro i
  refine (support_dirac_sub true).trans ?_
  intro x hx; rw [Set.mem_singleton_iff.1 hx]; exact true_best i _ γ

lemma prof_false_nash (γ : PMF G.C) (hS : ∑' c : G.C, (γ c).toReal * c.val = 0) :
    prof false ∈ G.nash γ := by
  intro i x _ b'
  rw [devPayoff_eq, devPayoff_eq, hS]; simp

lemma mixBelief_zero (τ : PMF E.C) (c : E.C) : mixBelief 0 τ c = PMF.pure c := by
  ext x
  unfold mixBelief
  rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  unfold coin
  simp [PMF.ofFintype_apply, clip01]

lemma S_pure_zero : ∑' c : G.C, ((PMF.pure (⟨0, G.zero_mem⟩ : G.C)) c).toReal * c.val = 0 := by
  rw [tsum_eq_single (⟨0, G.zero_mem⟩ : G.C)]
  · simp
  · intro c hc; simp [PMF.pure_apply, hc]

end

end ReputationExit.Lemma2CE

namespace ReputationExit.Lemma2CE

open MeasureTheory Filter Topology ReputationExit.ValueAux

noncomputable section

/-! ## The equilibrium -/

def hasOne (h : E.History) : Prop := ∃ x ∈ h, x.2 = one

open Classical in
def mu (h : E.History) : ℝ := if hasOne h then 1 else if h = [] then 1 / 2 else 0

open Classical in
def sig : E.Strategy where
  long h := if mu h = 1 then PMF.pure zero else PMF.pure one
  short h := if mu h = 0 then prof false else prof true

open Classical in
def Vf (h : E.History) : ℝ := if hasOne h then 9 else if h = [] then 171 / 20 else 81 / 10

lemma hasOne_append (h : E.History) (y : Unit) (c : E.C) :
    hasOne (h ++ [(y, c)]) ↔ hasOne h ∨ c = one := by
  unfold hasOne; simp [List.mem_append, or_and_right, exists_or]

lemma mu_one {h : E.History} (hh : hasOne h) : mu h = 1 := by simp [mu, hh]
lemma mu_nil : mu [] = 1 / 2 := by simp [mu, hasOne]
lemma mu_zero {h : E.History} (hh : ¬ hasOne h) (hne : h ≠ []) : mu h = 0 := by simp [mu, hh, hne]

lemma long_one {h : E.History} (hh : hasOne h) : sig.long h = PMF.pure zero := by
  simp [sig, mu_one hh]
lemma long_not {h : E.History} (hh : ¬ hasOne h) : sig.long h = PMF.pure one := by
  by_cases hne : h = []
  · subst hne; simp [sig, mu_nil]
  · simp [sig, mu_zero hh hne]
lemma short_one {h : E.History} (hh : hasOne h) : sig.short h = prof true := by
  simp [sig, mu_one hh]
lemma short_nil : sig.short [] = prof true := by simp [sig, mu_nil]
lemma short_zero {h : E.History} (hh : ¬ hasOne h) (hne : h ≠ []) : sig.short h = prof false := by
  simp [sig, mu_zero hh hne]

lemma Vf_one {h : E.History} (hh : hasOne h) : Vf h = 9 := by simp [Vf, hh]
lemma Vf_nil : Vf [] = 171 / 20 := by simp [Vf, hasOne]
lemma Vf_zero {h : E.History} (hh : ¬ hasOne h) (hne : h ≠ []) : Vf h = 81 / 10 := by
  simp [Vf, hh, hne]

lemma Vf_abs (h : E.History) : |Vf h| ≤ 9 := by
  unfold Vf; split_ifs <;> norm_num [abs_of_nonneg]

lemma hBounds : Bounds E 1 (9 / 10) 1 where
  hδ := zero_le_one
  hq := by norm_num
  hB := zero_le_one
  hss r c y := by rw [survSig_eq]; norm_num
  hsum r c := by simp [survSig_eq]
  hpay r c := by
    obtain ⟨h1, h2⟩ := pay_bounds r c
    rw [abs_of_nonneg h1]; linarith

/-- The one-step value of action `c` at `h`. -/
def X (h : E.History) (c : E.C) : ℝ :=
  E.pay (sig.short h) c + 1 * ∑ y, E.survSig (sig.short h) c y * Vf (h ++ [(y, c)])

lemma X_eq (h : E.History) (c : E.C) :
    X h c = E.pay (sig.short h) c + 9 / 10 * Vf (h ++ [((), c)]) := by
  simp [X, survSig_eq]

lemma app_ne (h : E.History) (c : E.C) : h ++ [((), c)] ≠ [] := by simp

lemma val_zero : (zero : E.C).val = 0 := rfl
lemma val_one : (one : E.C).val = 1 := rfl

lemma X_le (h : E.History) (c : E.C) : X h c ≤ Vf h := by
  rw [X_eq]
  by_cases hh : hasOne h
  · rw [short_one hh, Vf_one hh, Vf_one ((hasOne_append h () c).2 (Or.inl hh)), pay_prof]
    rcases C_cases c with rfl | rfl <;> simp [val_zero, val_one] <;> norm_num
  · by_cases hne : h = []
    · subst hne
      rw [short_nil, Vf_nil, pay_prof]
      rcases C_cases c with rfl | rfl
      · rw [Vf_zero (fun h' => by
            rcases (hasOne_append [] () zero).1 h' with h'' | h''
            · exact hh h''
            · exact zero_ne_one' h'') (app_ne _ _)]
        simp [val_zero]; norm_num
      · rw [Vf_one ((hasOne_append [] () one).2 (Or.inr rfl))]; simp [val_one]; norm_num
    · rw [short_zero hh hne, Vf_zero hh hne, pay_prof]
      rcases C_cases c with rfl | rfl
      · rw [Vf_zero (fun h' => by
            rcases (hasOne_append h () zero).1 h' with h'' | h''
            · exact hh h''
            · exact zero_ne_one' h'') (app_ne _ _)]
        simp [val_zero]; norm_num
      · rw [Vf_one ((hasOne_append h () one).2 (Or.inr rfl))]; simp [val_one]; norm_num

lemma X_choice (h : E.History) : Vf h ≤ ∑' c, (sig.long h c).toReal * X h c := by
  by_cases hh : hasOne h
  · rw [long_one hh, w_pure, X_eq, short_one hh, Vf_one hh,
      Vf_one ((hasOne_append h () zero).2 (Or.inl hh)), pay_prof]
    simp [val_zero]; norm_num
  · rw [long_not hh, w_pure, X_eq, Vf_one ((hasOne_append h () one).2 (Or.inr rfl))]
    by_cases hne : h = []
    · subst hne; rw [short_nil, Vf_nil, pay_prof]; simp [val_one]; norm_num
    · rw [short_zero hh hne, Vf_zero hh hne, pay_prof]; simp [val_one]; norm_num

lemma X_abs (h : E.History) (c : E.C) :
    |E.pay (sig.short h) c + 1 * ∑ y, E.survSig (sig.short h) c y * Vf (h ++ [(y, c)])| ≤
      1 + 1 * (9 / 10 * 9) :=
  bell_abs E hBounds (sig.short h) Vf h 9 (by norm_num) Vf_abs c

lemma seq_rational (h : E.History) (τ : E.History → PMF E.C) :
    E.contValue 1 τ sig.short h ≤ E.contValue 1 sig.long sig.short h := by
  have hdq : (1 : ℝ) * (9 / 10) < 1 := by norm_num
  have h1 := cont_le_V E hBounds hdq τ sig.short Vf 9 (by norm_num) Vf_abs
    (fun h => w_le_const (τ h) (X h) _ (Vf h) (X_abs h) (X_le h)) h
  have h2 := V_le_cont E hBounds hdq sig.long sig.short Vf 9 (by norm_num) Vf_abs
    (fun h => X_choice h) h
  linarith


/-! ## Short-run best replies -/

lemma short_nash (h : E.History) :
    sig.short h ∈ E.resp (mixBelief (mu h) (sig.long h) zero) := by
  by_cases hh : hasOne h
  · rw [short_one hh]; exact prof_true_nash _
  · by_cases hne : h = []
    · subst hne; rw [short_nil]; exact prof_true_nash _
    · rw [short_zero hh hne, mu_zero hh hne, mixBelief_zero]
      exact prof_false_nash _ S_pure_zero

/-! ## Lower Stackelberg action -/

lemma repeatedValue_eq (r : MixedProfile A) (c : E.C) : E.repeatedValue 1 r c = 10 * E.pay r c := by
  unfold Env.repeatedValue; rw [surv_eq]; ring

lemma hcstar : E.IsLowerStackelbergAction 1 zero := by
  intro d
  have hlo : 9 / 2 ≤ E.lowerResp 1 zero := by
    unfold Env.lowerResp
    apply le_csInf (Set.Nonempty.image _ ⟨prof true, prof_true_nash _⟩)
    rintro x ⟨r, -, rfl⟩
    show 9 / 2 ≤ E.repeatedValue 1 r zero
    rw [repeatedValue_eq]; linarith [pay_zero_ge r]
  rcases C_cases d with rfl | rfl
  · exact le_refl _
  · refine le_trans ?_ hlo
    unfold Env.lowerResp
    refine le_trans (csInf_le ⟨0, ?_⟩ ⟨prof true, prof_true_nash _, rfl⟩) ?_
    · rintro x ⟨r, -, rfl⟩
      show 0 ≤ E.repeatedValue 1 r one
      rw [repeatedValue_eq]; linarith [(pay_bounds r one).1]
    · show E.repeatedValue 1 (prof true) one ≤ 9 / 2
      rw [repeatedValue_eq, pay_prof]; simp [val_one]; norm_num

/-! ## Bayes' rule -/

lemma histProb_eq (τ : E.History → PMF E.C) (h : E.History) :
    E.histProb τ sig.short h = E.actionLik τ h := by
  unfold Env.histProb Env.stepProb Env.actionLik; simp [sig_eq]

lemma get_not_one {h : E.History} (hh : ¬ hasOne h) (s : Fin h.length) : (h.get s).2 = zero := by
  rcases C_cases (h.get s).2 with h1 | h1
  · exact h1
  · exact absurd ⟨h.get s, List.get_mem _ _, h1⟩ hh

lemma lik_committed_one {h : E.History} (hh : hasOne h) :
    E.actionLik (Env.committed zero) h = 0 := by
  obtain ⟨x, hx, hx1⟩ := hh
  obtain ⟨s, hs⟩ := List.mem_iff_get.mp hx
  unfold Env.actionLik
  apply Finset.prod_eq_zero (Finset.mem_univ s)
  simp only [Env.committed, hs, hx1]
  rw [PMF.pure_apply, if_neg (Ne.symm zero_ne_one')]; simp

lemma lik_committed_not {h : E.History} (hh : ¬ hasOne h) :
    E.actionLik (Env.committed zero) h = 1 := by
  unfold Env.actionLik
  apply Finset.prod_eq_one
  intro s _
  have := get_not_one hh s
  simp only [List.get_eq_getElem] at this
  simp [Env.committed, this]

lemma lik_long_not {h : E.History} (hh : ¬ hasOne h) (hne : h ≠ []) :
    E.actionLik sig.long h = 0 := by
  have hpos : 0 < h.length := List.length_pos_iff.mpr hne
  unfold Env.actionLik
  apply Finset.prod_eq_zero (Finset.mem_univ ⟨0, hpos⟩)
  have : h.take 0 = [] := List.take_zero
  simp only [Fin.val_mk, this, get_not_one hh]
  rw [long_not (by simp [hasOne])]
  rw [PMF.pure_apply, if_neg zero_ne_one']; simp

lemma bayes_ok (h : E.History) (hpos : 0 < E.uncondProb (1 / 2) sig zero h) :
    mu h = E.bayes (1 / 2) sig zero h := by
  unfold Env.bayes
  unfold Env.uncondProb at hpos ⊢
  simp only [histProb_eq] at hpos ⊢
  by_cases hh : hasOne h
  · rw [mu_one hh, lik_committed_one hh] at *
    simp only [mul_zero, add_zero] at hpos ⊢
    rw [div_self hpos.ne']
  · by_cases hne : h = []
    · subst hne; simp [Env.actionLik, mu_nil]
    · rw [mu_zero hh hne, lik_long_not hh hne]; simp

/-! ## Consistency -/

def eps (n : ℕ) : ℝ := 1 / 2 * (1 / ((n : ℝ) + 1))

lemma eps_pos (n : ℕ) : 0 < eps n := by unfold eps; positivity
lemma eps_le (n : ℕ) : eps n ≤ 1 / 2 := by
  unfold eps
  have : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  linarith
lemma eps_tendsto : Tendsto eps atTop (𝓝 0) := by
  have := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (1 / 2 : ℝ)
  rw [mul_zero] at this
  exact this

lemma clip_eq (β : ℝ) (h0 : 0 ≤ β) (h1 : β ≤ 1) : clip01 β = β := by
  unfold clip01; rw [min_eq_right h1, max_eq_right h0]

lemma mixTwo_left (β : ℝ) (h0 : 0 ≤ β) (h1 : β ≤ 1) (c d : E.C) (hcd : c ≠ d) :
    mixTwo β c d c = ENNReal.ofReal β := by
  unfold mixTwo
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  unfold coin
  simp [PMF.ofFintype_apply, hcd, clip_eq β h0 h1]

lemma mixTwo_right (β : ℝ) (h0 : 0 ≤ β) (h1 : β ≤ 1) (c d : E.C) (hcd : c ≠ d) :
    mixTwo β c d d = ENNReal.ofReal (1 - β) := by
  unfold mixTwo
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  unfold coin
  simp [PMF.ofFintype_apply, hcd.symm, clip_eq β h0 h1]

open Classical in
def tr (n : ℕ) (h : E.History) : PMF E.C :=
  if mu h = 1 then mixTwo (1 - eps n) zero one else mixTwo (1 - eps n) one zero

lemma b0 (n : ℕ) : 0 ≤ 1 - eps n := by linarith [eps_le n]
lemma b1 (n : ℕ) : 1 - eps n ≤ 1 := by linarith [eps_pos n]

lemma tr_vals (n : ℕ) (h : E.History) (c : E.C) :
    (tr n h c).toReal = if c = (if mu h = 1 then zero else one) then 1 - eps n else eps n := by
  unfold tr
  have hne := zero_ne_one'
  by_cases hm : mu h = 1
  · simp only [hm, if_true]
    rcases C_cases c with rfl | rfl
    · rw [mixTwo_left _ (b0 n) (b1 n) _ _ hne, ENNReal.toReal_ofReal (b0 n)]; simp
    · rw [mixTwo_right _ (b0 n) (b1 n) _ _ hne, ENNReal.toReal_ofReal (by linarith [b1 n])]
      simp [Ne.symm hne]
  · simp only [hm, if_false]
    rcases C_cases c with rfl | rfl
    · rw [mixTwo_right _ (b0 n) (b1 n) _ _ (Ne.symm hne), ENNReal.toReal_ofReal (by linarith [b1 n])]
      simp [hne]
    · rw [mixTwo_left _ (b0 n) (b1 n) _ _ (Ne.symm hne), ENNReal.toReal_ofReal (b0 n)]; simp

lemma tr_pos (n : ℕ) (h : E.History) (c : E.C) : 0 < tr n h c := by
  have : 0 < (tr n h c).toReal := by
    rw [tr_vals]; split_ifs <;> linarith [eps_pos n, eps_le n]
  exact ENNReal.toReal_pos_iff.mp this |>.1

lemma long_val (h : E.History) (c : E.C) :
    (sig.long h c).toReal = if c = (if mu h = 1 then zero else one) then 1 else 0 := by
  unfold sig; simp only
  split_ifs with h1 h2 h2 <;> simp_all [PMF.pure_apply]

lemma tr_tendsto (h : E.History) (c : E.C) :
    Tendsto (fun n => (tr n h c).toReal) atTop (𝓝 (sig.long h c).toReal) := by
  simp_rw [tr_vals, long_val]
  split_ifs <;> first
    | exact eps_tendsto
    | simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub eps_tendsto

lemma tr_le_one (n : ℕ) (h : E.History) (c : E.C) : (tr n h c).toReal ≤ 1 := by
  rw [tr_vals]; split_ifs <;> linarith [eps_pos n, eps_le n]

lemma lik_pos (n : ℕ) (h : E.History) : 0 < E.actionLik (tr n) h := by
  unfold Env.actionLik
  exact Finset.prod_pos fun s _ =>
    ENNReal.toReal_pos (tr_pos n _ _).ne' (PMF.apply_ne_top _ _)

lemma lik_small (n : ℕ) {h : E.History} (hh : ¬ hasOne h) (hne : h ≠ []) :
    E.actionLik (tr n) h ≤ eps n := by
  have hpos : 0 < h.length := List.length_pos_iff.mpr hne
  unfold Env.actionLik
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨0, hpos⟩ : Fin h.length))]
  have hf : (tr n (h.take (⟨0, hpos⟩ : Fin h.length)) (h.get ⟨0, hpos⟩).2).toReal = eps n := by
    have : h.take 0 = [] := List.take_zero
    simp only [Fin.val_mk, this]
    rw [tr_vals, get_not_one hh, mu_nil]
    have : ¬ ((1 : ℝ) / 2 = 1) := by norm_num
    simp [this, zero_ne_one']
  rw [hf]
  have hrest : ∏ s ∈ Finset.univ.erase (⟨0, hpos⟩ : Fin h.length),
      (tr n (h.take s) (h.get s).2).toReal ≤ 1 :=
    Finset.prod_le_one (fun s _ => ENNReal.toReal_nonneg) (fun s _ => tr_le_one n _ _)
  nlinarith [eps_pos n]

lemma consistent : E.IsConsistent zero (1 / 2) sig mu := by
  refine ⟨tr, fun n h c => tr_pos n h c, tr_tendsto, fun h => ?_⟩
  unfold Env.actionPosterior
  by_cases hh : hasOne h
  · rw [mu_one hh, lik_committed_one hh]
    have : ∀ n, 1 / 2 * E.actionLik (tr n) h / (1 / 2 * E.actionLik (tr n) h + (1 - 1 / 2) * 0)
        = 1 := fun n => by
      rw [mul_zero, add_zero, div_self (by have := lik_pos n h; positivity)]
    simp_rw [this]; exact tendsto_const_nhds
  · by_cases hne : h = []
    · subst hne; simp [Env.actionLik, mu_nil]
    · rw [mu_zero hh hne, lik_committed_not hh]
      apply squeeze_zero (fun n => ?_) (fun n => ?_) eps_tendsto
      · have := lik_pos n h; positivity
      · have h1 := lik_pos n h
        have h2 := lik_small n hh hne
        rw [div_le_iff₀ (by positivity)]
        nlinarith [eps_pos n]

/-! ## The Markov perfect equilibrium -/

lemma mpe : E.IsMarkovPerfect zero 1 (1 / 2) sig mu := by
  refine ⟨⟨fun h => ?_, fun h τ => seq_rational h τ, short_nash, bayes_ok, consistent⟩, ?_⟩
  · unfold mu; split_ifs <;> norm_num
  · intro h h' hmu
    constructor <;> simp [sig, hmu]

end

end ReputationExit.Lemma2CE

open ReputationExit ReputationExit.Lemma2CE in
theorem solution : ¬ (∀ {n : ℕ} {A : Fin n → Type} {Y : Type} [∀ i, MeasurableSpace (A i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, TopologicalSpace.MetrizableSpace (A i)] [∀ i, BorelSpace (A i)] [Fintype Y]
    (G : StageGame n A Y) (hG : G.Standing) (hA1 : G.Assumption1) (cstar : G.toEnv.C)
    (hcstar : G.toEnv.IsLowerStackelbergAction 1 cstar)
    (p : ℝ) (hp : p ∈ Set.Ioc (0 : ℝ) 1)
    (σ : G.toEnv.Strategy) (μ : G.toEnv.History → ℝ)
    (hσ : G.toEnv.IsMarkovPerfect cstar 1 p σ μ),
    ∀ h : G.toEnv.History, (σ.long h).support ⊆ {G.toEnv.zero, cstar}) := by
  intro H
  have h1 := H Lemma2CE.G hStanding hA1 zero hcstar (1 / 2) ⟨by norm_num, by norm_num⟩ sig mu mpe []
  rw [long_not (by simp [hasOne])] at h1
  have h2 := h1 (show one ∈ (PMF.pure one).support by simp)
  have h3 : one = zero := by
    rcases h2 with h | h
    · exact h
    · exact h
  exact zero_ne_one' h3.symm
