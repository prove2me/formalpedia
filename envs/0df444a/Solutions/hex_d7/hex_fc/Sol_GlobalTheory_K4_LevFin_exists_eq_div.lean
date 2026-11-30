-- Prove2me | solution 1 for GlobalTheory.K4.LevFin.exists_eq_div
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:54:53.649451+00:00
-- url     : https://prove2.me/submissions/67ce6ced-7157-4550-8bf3-d92545847b17

import Mathlib
import Definitions.hex_15.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HahnPowOrderLeadingCoeff
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_2d.hex_10.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SiegelNeZeroIff
import Definitions.hex_db.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitQExpansionCoefficients
import Definitions.hex_12.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_QuotientIntegralHolomorphic
import Definitions.hex_5f.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UpperHalfPlaneCodiscreteGermIdentityAndUnits
import Definitions.hex_5e.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularTowerFunctionSlTwoIntInvariantStatement
import Definitions.hex_67.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularTowerFunctionTendstoConstTermExponentialStatement
import Definitions.hex_54.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ConstOfSlTwoIntInvariantBoundedUpperHalfPlaneStatement
import Definitions.hex_5a.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HahnSeriesPowOfLeadingQInvStatement
import Definitions.hex_41.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteDimensionalFixedFieldMapOfFiniteIndexStatement
import Definitions.hex_0b.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteDimensionalLev
import Theorems.hex_fb.hex_67.Thm_GlobalTheory_K4_LevFin_mem_adjoin_j
import Theorems.hex_98.hex_90.Thm_GlobalTheory_K4_LevFin_hol_of_isIntegral
import Theorems.hex_64.hex_c5.Thm_GlobalTheory_K4_LevFin_sl_aeval

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups
open GlobalTheory.KZ
open GlobalTheory GlobalTheory.K4 GlobalTheory.K4.LevFin
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
namespace GlobalTheory.K4.LevFin
theorem _root_.solution (X : Tower Ω ε) (f : X.K) (hf : ∀ γ : SL(2, ℤ), X.sl (ofSL γ) f = f) :
    ∃ P Q : Polynomial Ω, f = Polynomial.aeval X.jK P / Polynomial.aeval X.jK Q := by
  obtain ⟨p, hp0, hpi⟩ := (IntermediateField.isAlgebraic_adjoin_iff.1 (X.alg_j f)).exists_integral_multiple
  have hpf : p • f = (p : X.K) * f := rfl
  rw [hpf] at hpi
  have hrange : ∀ b ∈ Algebra.adjoin Ω {X.jK}, ∃ Q : Polynomial Ω, Polynomial.aeval X.jK Q = b := by
    intro b hb
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hb
    exact hb
  obtain ⟨Q, hQ⟩ := hrange _ p.2
  have hmem := mem_adjoin_j X ((p : X.K) * f) (fun γ => by rw [map_mul, hf, ← hQ, sl_aeval])
    (hol_of_isIntegral X _ hpi)
  obtain ⟨P, hP⟩ := hrange _ hmem
  have hp0' : (p : X.K) ≠ 0 := fun h => hp0 (Subtype.ext h)
  refine ⟨P, Q, ?_⟩
  rw [hP, hQ]
  field_simp
end GlobalTheory.K4.LevFin
