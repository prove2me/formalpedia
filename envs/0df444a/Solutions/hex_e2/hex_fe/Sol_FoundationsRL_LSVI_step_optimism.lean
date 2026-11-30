-- Prove2me | solution 1 for FoundationsRL.LSVI.step_optimism
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:45:00.47605+00:00
-- url     : https://prove2.me/submissions/5a85e382-26b5-4259-8f54-849db0dc5c5b

import Mathlib
import Definitions.hex_a8.hex_48.Def_FoundationsRL_LSVI_EpisodicMDP
import Definitions.hex_dd.hex_0b.Def_FoundationsRL_LSVI_IsLowRank
import Definitions.hex_1e.hex_f7.Def_FoundationsRL_LSVI_IsLSVITrace
import Definitions.hex_d4.hex_b5.Def_FoundationsRL_LSVI_IsLSVIUCBRun
import Definitions.hex_18.hex_a4.Def_FoundationsRL_LSVI_Aux
import Theorems.hex_f2.hex_c4.Thm_FoundationsRL_LSVI_lemma_25

open MeasureTheory ProbabilityTheory
open Matrix hiding gram
open FoundationsRL.LSVI

lemma SO_inner_eq {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    inner ℝ u v = WithLp.ofLp u ⬝ᵥ WithLp.ofLp v := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

lemma SO_symm_dot {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ} (hG : Gᵀ = G) (v w : Fin d → ℝ) :
    v ⬝ᵥ G *ᵥ w = w ⬝ᵥ G *ᵥ v := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hG, dotProduct_comm]

lemma SO_vecMulVec_mulVec {d : ℕ} (x u : Fin d → ℝ) :
    vecMulVec x x *ᵥ u = (x ⬝ᵥ u) • x := by
  ext i
  simp [mulVec, dotProduct, vecMulVec_apply, Finset.mul_sum, mul_comm, mul_left_comm]

lemma SO_quad_sum {d : ℕ} {ι : Type*} [DecidableEq ι] (s : Finset ι) (x : ι → Fin d → ℝ)
    (q : Fin d → ℝ) :
    q ⬝ᵥ (∑ i ∈ s, vecMulVec (x i) (x i)) *ᵥ q = ∑ i ∈ s, (x i ⬝ᵥ q) ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, add_mulVec, dotProduct_add, ih,
      SO_vecMulVec_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_comm q (x j)]
    ring

lemma SO_cs_psd {d : ℕ} {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosSemidef) (p q : Fin d → ℝ) :
    (p ⬝ᵥ V *ᵥ q) ^ 2 ≤ (p ⬝ᵥ V *ᵥ p) * (q ⬝ᵥ V *ᵥ q) := by
  have hT : Vᵀ = V := by
    have := hV.isHermitian
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
    exact this
  have hnn : ∀ v : Fin d → ℝ, 0 ≤ v ⬝ᵥ V *ᵥ v := fun v => by
    simpa using hV.dotProduct_mulVec_nonneg v
  have h : ∀ τ : ℝ, 0 ≤ (q ⬝ᵥ V *ᵥ q) * (τ * τ) + (2 * (p ⬝ᵥ V *ᵥ q)) * τ + (p ⬝ᵥ V *ᵥ p) := by
    intro τ
    have := hnn (p + τ • q)
    rw [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_dotProduct, dotProduct_smul, SO_symm_dot hT q p] at this
    simp only [smul_eq_mul] at this
    nlinarith [this]
  have := discrim_le_zero h
  rw [discrim] at this
  nlinarith [this]

lemma SO_gram_psd {S A : Type*} {d : ℕ} (ϕ : S → A → EuclideanSpace ℝ (Fin d))
    (s : ℕ → ℕ → S) (a : ℕ → ℕ → A) (t h : ℕ) :
    (∑ i ∈ Finset.Ico 1 t, vecMulVec (WithLp.ofLp (ϕ (s i h) (a i h)))
      (WithLp.ofLp (ϕ (s i h) (a i h)))).PosSemidef := by
  refine posSemidef_sum _ fun τ _ => ?_
  have hh := posSemidef_vecMulVec_self_star (WithLp.ofLp (ϕ (s τ h) (a τ h)))
  rwa [star_trivial] at hh

lemma SO_gram_pd {S A : Type*} {d : ℕ} (ϕ : S → A → EuclideanSpace ℝ (Fin d))
    (s : ℕ → ℕ → S) (a : ℕ → ℕ → A) (t h : ℕ) : (gram ϕ s a t h).PosDef := by
  unfold gram
  rw [add_comm]
  exact PosDef.one.add_posSemidef (SO_gram_psd ϕ s a t h)

lemma SO_cs_gram {d : ℕ} {G : Matrix (Fin d) (Fin d) ℝ} (hG : G.PosDef) (p q : Fin d → ℝ) :
    (p ⬝ᵥ q) ^ 2 ≤ (p ⬝ᵥ G⁻¹ *ᵥ p) * (q ⬝ᵥ G *ᵥ q) := by
  have hT : Gᵀ = G := by
    have := hG.isHermitian
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
    exact this
  have hdet : IsUnit G.det := isUnit_iff_ne_zero.mpr hG.det_pos.ne'
  set u := G⁻¹ *ᵥ p with hu
  have hGu : G *ᵥ u = p := by rw [hu, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  have h1 : p ⬝ᵥ q = u ⬝ᵥ G *ᵥ q := by
    rw [← hGu, dotProduct_comm, SO_symm_dot hT q u]
  have h2 : u ⬝ᵥ G *ᵥ u = p ⬝ᵥ G⁻¹ *ᵥ p := by
    rw [hGu, dotProduct_comm]
  rw [h1, ← h2]
  exact SO_cs_psd hG.posSemidef u q

lemma SO_meanReward_nonneg {S A : Type*} (M : EpisodicMDP S A) (h : ℕ) (x : S) (b : A)
    (hR : M.R h x b (Set.Icc (0 : ℝ) 1)ᶜ = 0) : 0 ≤ M.meanReward h x b := by
  unfold EpisodicMDP.meanReward
  apply integral_nonneg_of_ae
  refine measure_mono_null (fun y hy => ?_) hR
  have hy' : ¬ (0 : ℝ) ≤ y := hy
  exact fun hm => hy' (Set.mem_Icc.1 hm).1

lemma SO_Qstar_eq {S A : Type*} (M : EpisodicMDP S A) (H h : ℕ) (hh : h ≤ H) :
    M.Qstar H h = M.bellman h (M.Qstar H (h + 1)) := by
  rw [EpisodicMDP.Qstar, if_pos hh]

lemma SO_Qstar_zero {S A : Type*} (M : EpisodicMDP S A) (H h : ℕ) (hh : H < h) :
    M.Qstar H h = fun _ _ => 0 := by
  rw [EpisodicMDP.Qstar, if_neg (by omega)]

lemma SO_pmf_summable {S : Type*} (p : PMF S) (V : S → ℝ) (h0 : ∀ y, 0 ≤ V y)
    (h1 : ∀ y, V y ≤ 1) : Summable fun y => (p y).toReal * V y := by
  have hs : Summable fun y => (p y).toReal :=
    ENNReal.summable_toReal (by rw [p.tsum_coe]; exact ENNReal.one_ne_top)
  refine Summable.of_nonneg_of_le (fun y => mul_nonneg ENNReal.toReal_nonneg (h0 y))
    (fun y => ?_) hs
  calc (p y).toReal * V y ≤ (p y).toReal * 1 :=
        mul_le_mul_of_nonneg_left (h1 y) ENNReal.toReal_nonneg
    _ = _ := mul_one _

lemma SO_bellman_mono {S A : Type*} (M : EpisodicMDP S A) (h : ℕ) (Q1 Q2 : S → A → ℝ)
    (h12 : ∀ x b, Q1 x b ≤ Q2 x b) (h0 : ∀ x b, 0 ≤ Q1 x b) (h1 : ∀ x b, Q2 x b ≤ 1)
    (x : S) (b : A) : M.bellman h Q1 x b ≤ M.bellman h Q2 x b := by
  simp only [EpisodicMDP.bellman, EpisodicMDP.backup]
  have hV1 : ∀ y, 0 ≤ ⨆ a', Q1 y a' := fun y => Real.iSup_nonneg (fun a' => h0 y a')
  have hV2 : ∀ y, ⨆ a', Q2 y a' ≤ 1 := fun y => Real.iSup_le (fun a' => h1 y a') zero_le_one
  have hmono : ∀ y, ⨆ a', Q1 y a' ≤ ⨆ a', Q2 y a' := fun y =>
    ciSup_mono ⟨1, by rintro _ ⟨a', rfl⟩; exact h1 y a'⟩ (fun a' => h12 y a')
  have hV2' : ∀ y, 0 ≤ ⨆ a', Q2 y a' := fun y => le_trans (hV1 y) (hmono y)
  have hV1' : ∀ y, ⨆ a', Q1 y a' ≤ 1 := fun y => le_trans (hmono y) (hV2 y)
  refine add_le_add_right (Summable.tsum_le_tsum
    (fun y => mul_le_mul_of_nonneg_left (hmono y) ENNReal.toReal_nonneg)
    (SO_pmf_summable _ _ hV1 hV1') (SO_pmf_summable _ _ hV2' hV2)) _

lemma SO_Qstar_nonneg {S A : Type*} {d H : ℕ} (M : EpisodicMDP S A)
    (ϕ : S → A → EuclideanSpace ℝ (Fin d)) (hM : IsLowRank M H ϕ) :
    ∀ k, 1 ≤ k → ∀ x b, 0 ≤ M.Qstar H k x b := by
  suffices key : ∀ n k, H + 1 - n ≤ k → 1 ≤ k → ∀ x b, 0 ≤ M.Qstar H k x b by
    intro k hk; exact key (H + 1) k (by omega) hk
  intro n
  induction n with
  | zero =>
    intro k hk _ x b
    rw [SO_Qstar_zero M H k (by omega)]
  | succ n ih =>
    intro k hk hk1 x b
    by_cases hkn : H + 1 - n ≤ k
    · exact ih k hkn hk1 x b
    · have hkH : k ≤ H := by omega
      rw [SO_Qstar_eq M H k hkH]
      simp only [EpisodicMDP.bellman, EpisodicMDP.backup]
      have hmr := SO_meanReward_nonneg M k x b
        (hM.reward_mem k (Finset.mem_Icc.2 ⟨hk1, hkH⟩) x b)
      have : 0 ≤ ∑' y, (M.P k x b y).toReal * ⨆ a', M.Qstar H (k + 1) y a' :=
        tsum_nonneg fun y => mul_nonneg ENNReal.toReal_nonneg
          (Real.iSup_nonneg fun a' => ih (k + 1) (by omega) (by omega) y a')
      linarith

lemma SO_Qbar_le_one {S A : Type*} {d : ℕ} (ϕ : S → A → EuclideanSpace ℝ (Fin d)) (R : ℝ)
    (H : ℕ) (s : ℕ → ℕ → S) (a : ℕ → ℕ → A) (θhat : ℕ → ℕ → EuclideanSpace ℝ (Fin d))
    (t h : ℕ) (x : S) (b : A) : Qbar ϕ R H s a θhat t h x b ≤ 1 := by
  unfold Qbar
  split_ifs
  · exact min_le_right _ _
  · norm_num

theorem solution {S A : Type*} [Countable S] {d H : ℕ} (M : EpisodicMDP S A)
    (ϕ : S → A → EuclideanSpace ℝ (Fin d)) (hM : IsLowRank M H ϕ) (R B : ℝ) (hR : 0 ≤ R)
    (s : ℕ → ℕ → S) (a : ℕ → ℕ → A) (θhat : ℕ → ℕ → EuclideanSpace ℝ (Fin d))
    (t h : ℕ) (hh : h ∈ Finset.Icc 1 H)
    (hθ : ‖θhat t h‖ ≤ 2 * Real.sqrt d)
    (hopt : ∀ x b, M.Qstar H (h + 1) x b ≤ Qbar ϕ R H s a θhat t (h + 1) x b)
    (hreg : ∑ i ∈ Finset.Ico 1 t, (inner ℝ (ϕ (s i h) (a i h)) (θhat t h) -
        M.bellman h (Qbar ϕ R H s a θhat t (h + 1)) (s i h) (a i h)) ^ 2 ≤ B) :
    (∀ x b, |inner ℝ (ϕ x b) (θhat t h) - M.bellman h (Qbar ϕ R H s a θhat t (h + 1)) x b| ≤
        Real.sqrt (B + 16 * d) * ellNorm (gram ϕ s a t h) (ϕ x b)) ∧
    (B + 16 * d ≤ R → ∀ x b, M.Qstar H h x b ≤ Qbar ϕ R H s a θhat t h x b) := by
  let _ : MeasurableSpace A := ⊤
  obtain ⟨hh1, hhH⟩ := Finset.mem_Icc.1 hh
  set Qn := Qbar ϕ R H s a θhat t (h + 1) with hQn
  have hQn0 : ∀ x b, 0 ≤ Qn x b := fun x b =>
    le_trans (SO_Qstar_nonneg M ϕ hM (h + 1) (by omega) x b) (hopt x b)
  have hQn1 : ∀ x b, Qn x b ≤ 1 := fun x b => SO_Qbar_le_one ϕ R H s a θhat t (h + 1) x b
  obtain ⟨θs, hθs, hθsn⟩ := (lemma_25 M ϕ hM).2.2 h hh Qn
    (fun x b => Set.mem_Icc.2 ⟨hQn0 x b, hQn1 x b⟩)
  set Δ := θhat t h - θs with hΔ
  have hdiff : ∀ x b, inner ℝ (ϕ x b) (θhat t h) - M.bellman h Qn x b =
      WithLp.ofLp (ϕ x b) ⬝ᵥ WithLp.ofLp Δ := by
    intro x b
    rw [hθs, ← inner_sub_right, SO_inner_eq]
  set G := gram ϕ s a t h with hGdef
  have hG := SO_gram_pd ϕ s a t h
  set q := WithLp.ofLp Δ with hq
  have hqG : q ⬝ᵥ G *ᵥ q ≤ B + 16 * d := by
    have e1 : q ⬝ᵥ G *ᵥ q = ∑ i ∈ Finset.Ico 1 t,
        (WithLp.ofLp (ϕ (s i h) (a i h)) ⬝ᵥ q) ^ 2 + q ⬝ᵥ q := by
      rw [hGdef]; unfold gram
      rw [add_mulVec, one_mulVec, dotProduct_add, SO_quad_sum]
    have e2 : ∑ i ∈ Finset.Ico 1 t, (WithLp.ofLp (ϕ (s i h) (a i h)) ⬝ᵥ q) ^ 2 ≤ B := by
      refine le_trans (le_of_eq ?_) hreg
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hdiff]
    have e3 : q ⬝ᵥ q ≤ 16 * d := by
      have hn : q ⬝ᵥ q = ‖Δ‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, SO_inner_eq]
      have hΔn : ‖Δ‖ ≤ 4 * Real.sqrt d := by
        calc ‖Δ‖ ≤ ‖θhat t h‖ + ‖θs‖ := norm_sub_le _ _
          _ ≤ 2 * Real.sqrt d + 2 * Real.sqrt d := add_le_add hθ hθsn
          _ = 4 * Real.sqrt d := by ring
      have hsq : (4 * Real.sqrt d) ^ 2 = 16 * d := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]; ring
      rw [hn, ← hsq]
      exact pow_le_pow_left₀ (norm_nonneg _) hΔn 2
    linarith
  have hqG0 : 0 ≤ q ⬝ᵥ G *ᵥ q := by simpa using hG.posSemidef.dotProduct_mulVec_nonneg q
  have herr : ∀ x b, |inner ℝ (ϕ x b) (θhat t h) - M.bellman h Qn x b| ≤
      Real.sqrt (B + 16 * d) * ellNorm G (ϕ x b) := by
    intro x b
    rw [hdiff]
    set p := WithLp.ofLp (ϕ x b) with hp
    have hp0 : 0 ≤ p ⬝ᵥ G⁻¹ *ᵥ p := by
      simpa using hG.inv.posSemidef.dotProduct_mulVec_nonneg p
    have hcs := SO_cs_gram hG p q
    unfold ellNorm
    rw [← hp]
    calc |p ⬝ᵥ q| = Real.sqrt ((p ⬝ᵥ q) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt ((p ⬝ᵥ G⁻¹ *ᵥ p) * (q ⬝ᵥ G *ᵥ q)) := Real.sqrt_le_sqrt hcs
      _ = Real.sqrt (p ⬝ᵥ G⁻¹ *ᵥ p) * Real.sqrt (q ⬝ᵥ G *ᵥ q) := Real.sqrt_mul hp0 _
      _ ≤ Real.sqrt (p ⬝ᵥ G⁻¹ *ᵥ p) * Real.sqrt (B + 16 * d) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hqG) (Real.sqrt_nonneg _)
      _ = _ := mul_comm _ _
  refine ⟨herr, fun hBR x b => ?_⟩
  have hQs : M.Qstar H h x b = M.bellman h (M.Qstar H (h + 1)) x b := by
    rw [SO_Qstar_eq M H h hhH]
  have hmono : M.bellman h (M.Qstar H (h + 1)) x b ≤ M.bellman h Qn x b :=
    SO_bellman_mono M h _ _ hopt (SO_Qstar_nonneg M ϕ hM (h + 1) (by omega)) hQn1 x b
  have he0 : 0 ≤ ellNorm G (ϕ x b) := Real.sqrt_nonneg _
  have hsqrt : Real.sqrt (B + 16 * d) ≤ Real.sqrt R := Real.sqrt_le_sqrt hBR
  have h1 := (abs_le.1 (herr x b)).1
  have hcum := hM.cumulative h hh x b
  have hQbar : Qbar ϕ R H s a θhat t h x b =
      min (inner ℝ (ϕ x b) (θhat t h) + Real.sqrt R * ellNorm G (ϕ x b)) 1 := by
    unfold Qbar; rw [if_pos ⟨hh1, hhH⟩]
  rw [hQbar]
  refine le_min ?_ hcum
  have : Real.sqrt (B + 16 * d) * ellNorm G (ϕ x b) ≤ Real.sqrt R * ellNorm G (ϕ x b) :=
    mul_le_mul_of_nonneg_right hsqrt he0
  linarith
