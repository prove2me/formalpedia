-- Prove2me | solution 1 for GlobalTheory.Cyc.XX_pow_mem_of_QQ_pow_mul_mem_map_phi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:17:17.537942+00:00
-- url     : https://prove2.me/submissions/402fe6da-e747-42ea-b47d-f94b41d0754f

import Mathlib
import Definitions.hex_30.hex_31.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemEurOfTeichmullerSeries
import Definitions.hex_6f.hex_56.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PhiFreeStatement
import Definitions.hex_34.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_XXPowMemOfQQPowMulMemMapPhi
import Theorems.hex_d2.hex_7c.Thm_GlobalTheory_Cyc_FrobIdeal_colon_le_map
import Theorems.hex_4b.hex_0b.Thm_GlobalTheory_Cyc_FrobIdeal_phi_mem_span
import Theorems.hex_6c.hex_75.Thm_CrisExtension_Bridge_CrisLoc_CrisExtensionLemmas_main
import Theorems.hex_28.hex_79.Thm_GlobalTheory_Cyc_Series_phi_XX
import Theorems.hex_71.hex_7d.Thm_GlobalTheory_T_existsUnique_decomposition_one_add_X_pow_mul_phi
import Theorems.hex_50.hex_8c.Thm_MulPowEq_Bridge_CrisLoc_MulPowEqLemmas_main
import Theorems.hex_67.hex_26.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Cyc
open GlobalTheory GlobalTheory.Cyc
open FrobIdeal
namespace GlobalTheory.Cyc
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O] [Algebra ℤ_[l] O], (l : O) ≠ 0 → ¬ IsUnit (l : O) → ∀ (s n H c : ℕ) [NeZero n], 1 ≤ s → ∀ 𝔞 : ZMod n → Ideal (PowerSeries O), (∀ i, PowerSeries.X ^ c ∈ 𝔞 i) → (∀ i, ∀ g ∈ 𝔞 i, QQ l O s ^ H * g ∈ (𝔞 (i - 1)).map (phi l O)) → ∀ i, XX l O s ^ H ∈ 𝔞 i := by
  intro l _ O _ _ _ _ _ hl0 hlu s n H c _ _ 𝔞 hc hK i
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hdvd : ∀ a : O, ¬ IsUnit a → ϖ ∣ a := fun a ha => by
    rw [← Ideal.mem_span_singleton, ← hϖ.maximalIdeal_eq]
    exact ha
  by_contra hi
  have main : ∀ (m : ℕ) (y : PowerSeries O), XX l O s ^ H * y ∈ 𝔞 (i + m) →
      y ∈ Ideal.span {PowerSeries.C ϖ, PowerSeries.X ^ (m + 1)} := by
    intro m
    induction m with
    | zero =>
      intro y hy
      rw [Nat.cast_zero, add_zero] at hy
      have hu : ¬ IsUnit y := fun hu => hi ((Ideal.mul_unit_mem_iff_mem _ hu).1 hy)
      rw [PowerSeries.isUnit_iff_constantCoeff] at hu
      obtain ⟨t, ht⟩ := hdvd _ hu
      refine Ideal.mem_span_pair.2 ⟨PowerSeries.C t, PowerSeries.mk fun p => PowerSeries.coeff (p + 1) y, ?_⟩
      conv_rhs => rw [PowerSeries.eq_shift_mul_X_add_const y]
      rw [ht, map_mul]; ring
    | succ m ih =>
      intro y hy
      obtain ⟨z, hz, rfl⟩ := colon_le_map (phi l O : PowerSeries O →+* PowerSeries O)
        (fun j : Fin l => (1 + PowerSeries.X) ^ (j : ℕ)) (GlobalTheory.T.existsUnique_decomposition_one_add_X_pow_mul_phi l O hl0 hlu)
        (𝔞 (i + (m + 1 : ℕ))) (𝔞 (i + m)) (XX l O s ^ H) (QQ l O s ^ H)
        (by rw [map_pow, ← mul_pow]; exact congrArg (· ^ H) (Series.phi_XX l O s))
        (fun g hg => by
          have h := hK _ g hg
          rw [Nat.cast_succ, ← add_assoc, add_sub_cancel_right] at h
          exact h) hy
      exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _
        (phi_mem_span l O ϖ (hdvd _ hlu) (m + 1) (Nat.le_add_left 1 m) (ih _ (hz j)))
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.1 (main c _ (Ideal.mul_mem_left _ _ (hc _)))
  have h := congrArg (PowerSeries.coeff c) hab
  rw [map_add, PowerSeries.coeff_mul_C, PowerSeries.coeff_mul_X_pow', if_neg (by omega),
    PowerSeries.coeff_X_pow, if_pos rfl, add_zero] at h
  exact hϖ.not_isUnit (IsUnit.of_mul_eq_one_right _ h)
end GlobalTheory.Cyc
