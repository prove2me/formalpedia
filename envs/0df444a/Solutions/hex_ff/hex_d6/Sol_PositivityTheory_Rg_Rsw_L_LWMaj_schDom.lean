-- Prove2me | solution 1 for PositivityTheory.Rg.Rsw.L.LWMaj.schDom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:17:35.05844+00:00
-- url     : https://prove2.me/submissions/7dea8c03-89f8-4147-bfe0-9c4fdcea891b

import Mathlib
import Definitions.hex_0c.hex_e9.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LWMajA
import Theorems.hex_05.hex_f6.Thm_PositivityTheory_Rg_Rsw_L_LWMaj_norm_sc
import Theorems.hex_b2.hex_a7.Thm_PositivityTheory_Rg_Rsw_L_LWMaj_contDiff_dy
import Theorems.hex_ae.hex_a0.Thm_PositivityTheory_Rg_Rsw_L_LWMaj_norm_iteratedFDeriv_dy_le
import Theorems.hex_b9.hex_5c.Thm_PositivityTheory_Rg_Rsw_L_LWMaj_exists_bound_iteratedFDeriv
import Theorems.hex_99.hex_ed.Thm_PositivityTheory_Rg_Rsw_L_LWMaj_iteratedFDeriv_eq_zero_of_far
import Theorems.hex_43.hex_4e.Thm_PositivityTheory_Rg_Rsw_L_LWMaj_cf_nonneg
import Theorems.hex_4b.hex_9b.Thm_PositivityTheory_Rg_Rsw_L_LWMaj_le_cf
import Theorems.hex_5c.hex_39.Thm_PositivityTheory_Rg_Rsw_L_LWMaj_summable_cf_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.L.LWMaj
open Metric
namespace PositivityTheory.Rg.Rsw.L.LWMaj
theorem _root_.solution {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] (S : Set (Z → ℂ))
    (hS : ∀ N : ℕ, ∃ B : ℝ, ∀ u ∈ S, ∀ z, (1 + ‖z‖) ^ N * ‖u z‖ ≤ B) :
    ∃ F : SchwartzMap Z ℂ, ∀ u ∈ S, ∀ z, ‖u z‖ ≤ ‖F z‖ := by
  choose B hB using hS
  let ρ : ContDiffBump (0 : Z) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  choose M hM0 hM using exists_bound_iteratedFDeriv ρ
  let f : ℕ → Z → ℝ := fun j => cf S j • dy ρ j
  have hf : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (f j) := fun j => by
    change ContDiff ℝ _ (fun y => cf S j • dy ρ j y)
    exact (contDiff_dy ρ j).const_smul _
  have hDf : ∀ (k j : ℕ) (x : Z), ‖iteratedFDeriv ℝ k (f j) x‖ = cf S j * ‖iteratedFDeriv ℝ k (dy ρ j) x‖ := by
    intro k j x
    rw [iteratedFDeriv_const_smul_apply ((contDiff_dy ρ j (n := (k : ℕ∞))).contDiffAt), norm_smul,
      Real.norm_of_nonneg (cf_nonneg hB j)]
  have hv : ∀ k : ℕ, ((k : ℕ∞) ≤ ⊤) → Summable fun j => cf S j * ((2 : ℝ) ^ j) ^ 0 * M k :=
    fun k _ => summable_cf_mul hB 0 (M k) (hM0 k)
  have h'f : ∀ (k j : ℕ) (x : Z), ((k : ℕ∞) ≤ ⊤) → ‖iteratedFDeriv ℝ k (f j) x‖ ≤ cf S j * ((2 : ℝ) ^ j) ^ 0 * M k := by
    intro k j x _
    rw [hDf, pow_zero, mul_one]
    exact mul_le_mul_of_nonneg_left ((norm_iteratedFDeriv_dy_le ρ j k x).trans (hM k _)) (cf_nonneg hB j)
  let Fr : Z → ℝ := fun x => ∑' j, f j x
  have hFr : ContDiff ℝ (⊤ : ℕ∞) Fr := contDiff_tsum hf hv h'f

  have hw : ∀ (m k j : ℕ) (x : Z), ‖x‖ ^ m * ‖iteratedFDeriv ℝ k (f j) x‖ ≤ cf S j * ((2 : ℝ) ^ j) ^ m * (2 ^ m * M k) := by
    intro m k j x
    rw [hDf]
    by_cases hx : ‖x‖ ≤ 2 ^ j * 2
    · have h1 : ‖x‖ ^ m ≤ ((2 : ℝ) ^ j) ^ m * 2 ^ m := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hx m
      have h2 : ‖iteratedFDeriv ℝ k (dy ρ j) x‖ ≤ M k := (norm_iteratedFDeriv_dy_le ρ j k x).trans (hM k _)
      calc ‖x‖ ^ m * (cf S j * ‖iteratedFDeriv ℝ k (dy ρ j) x‖)
          ≤ (((2 : ℝ) ^ j) ^ m * 2 ^ m) * (cf S j * M k) :=
            mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 (cf_nonneg hB j)) (mul_nonneg (cf_nonneg hB j) (norm_nonneg _))
              (by positivity)
        _ = cf S j * ((2 : ℝ) ^ j) ^ m * (2 ^ m * M k) := by ring
    · have hfar : ρ.rOut < ‖sc j x‖ := by
        rw [norm_sc]
        show (2 : ℝ) < ‖x‖ / 2 ^ j
        rw [lt_div_iff₀ (by positivity)]
        linarith [not_le.1 hx]
      have h0 : ‖iteratedFDeriv ℝ k (dy ρ j) x‖ = 0 := by
        refine le_antisymm ((norm_iteratedFDeriv_dy_le ρ j k x).trans ?_) (norm_nonneg _)
        rw [iteratedFDeriv_eq_zero_of_far ρ k hfar, norm_zero]
      rw [h0, mul_zero, mul_zero]
      exact mul_nonneg (mul_nonneg (cf_nonneg hB j) (by positivity)) (mul_nonneg (by positivity) (hM0 k))
  have hdecay : ∀ m k : ℕ, ∃ C : ℝ, ∀ x, ‖x‖ ^ m * ‖iteratedFDeriv ℝ k Fr x‖ ≤ C := by
    intro m k
    refine ⟨∑' j, cf S j * ((2 : ℝ) ^ j) ^ m * (2 ^ m * M k), fun x => ?_⟩
    have hs : Summable fun j => ‖iteratedFDeriv ℝ k (f j) x‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => h'f k j x le_top) (hv k le_top)
    rw [iteratedFDeriv_tsum_apply hf hv h'f le_top]
    calc ‖x‖ ^ m * ‖∑' j, iteratedFDeriv ℝ k (f j) x‖ ≤ ‖x‖ ^ m * ∑' j, ‖iteratedFDeriv ℝ k (f j) x‖ :=
          mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hs) (by positivity)
      _ = ∑' j, ‖x‖ ^ m * ‖iteratedFDeriv ℝ k (f j) x‖ := (tsum_mul_left).symm
      _ ≤ ∑' j, cf S j * ((2 : ℝ) ^ j) ^ m * (2 ^ m * M k) :=
          Summable.tsum_le_tsum (fun j => hw m k j x) (hs.mul_left _)
            (summable_cf_mul hB m _ (mul_nonneg (by positivity) (hM0 k)))
  let F : SchwartzMap Z ℂ :=
    { toFun := fun x => ((Fr x : ℝ) : ℂ)
      smooth' := Complex.ofRealCLM.contDiff.comp hFr
      decay' := by
        intro m k
        obtain ⟨C, hC⟩ := hdecay m k
        refine ⟨C, fun x => ?_⟩
        have e : (fun x => ((Fr x : ℝ) : ℂ)) = (Complex.ofRealLI : ℝ →ₗᵢ[ℝ] ℂ) ∘ Fr := rfl
        rw [e, LinearIsometry.norm_iteratedFDeriv_comp_left _ (hFr.contDiffAt (x := x))
          (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤))]
        exact hC x }
  refine ⟨F, fun u hu z => ?_⟩
  have hF : ‖F z‖ = |Fr z| := by
    show ‖((Fr z : ℝ) : ℂ)‖ = _
    exact Complex.norm_real _
  rw [hF]
  obtain ⟨n0, hn0⟩ := pow_unbounded_of_one_lt ‖z‖ (one_lt_two : (1 : ℝ) < 2)
  have hex : ∃ j : ℕ, ‖z‖ ≤ 2 ^ j := ⟨n0, hn0.le⟩
  classical
  let j := Nat.find hex
  have hj : ‖z‖ ≤ 2 ^ j := Nat.find_spec hex
  have hcond : j = 0 ∨ (2 : ℝ) ^ j ≤ 2 * ‖z‖ := by
    rcases Nat.eq_zero_or_eq_succ_pred j with h | h
    · exact Or.inl h
    · right
      have hmin := Nat.find_min hex (show j.pred < j by omega)
      rw [h, pow_succ]
      linarith [not_le.1 hmin]
  have hone : dy ρ j z = 1 := by
    apply ρ.one_of_mem_closedBall
    rw [mem_closedBall, dist_zero_right, norm_sc]
    show ‖z‖ / 2 ^ j ≤ 1
    rw [div_le_one (by positivity)]
    exact hj
  have hnn : ∀ i, 0 ≤ f i z := fun i => mul_nonneg (cf_nonneg hB i) (ρ.nonneg)
  have hsum : Summable fun i => f i z := by
    refine Summable.of_nonneg_of_le hnn (fun i => ?_) (summable_cf_mul hB 0 1 zero_le_one)
    show cf S i * dy ρ i z ≤ cf S i * ((2 : ℝ) ^ i) ^ 0 * 1
    rw [pow_zero, mul_one, mul_one]
    exact mul_le_of_le_one_right (cf_nonneg hB i) ρ.le_one
  calc ‖u z‖ ≤ cf S j := le_cf hB hu hcond
    _ = f j z := by show cf S j = cf S j * dy ρ j z; rw [hone, mul_one]
    _ ≤ Fr z := hsum.le_tsum j (fun i _ => hnn i)
    _ ≤ |Fr z| := le_abs_self _
end PositivityTheory.Rg.Rsw.L.LWMaj
