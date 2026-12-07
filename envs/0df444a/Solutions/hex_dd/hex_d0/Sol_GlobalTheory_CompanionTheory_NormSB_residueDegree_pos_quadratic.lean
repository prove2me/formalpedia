-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NormSB.residueDegree_pos_quadratic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:29:59.019192+00:00
-- url     : https://prove2.me/submissions/519899c4-1ad0-47d3-8530-c803b59417d6

import Mathlib
import Definitions.hex_59.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GTil
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_b8.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzNormFormPullback
import Theorems.hex_73.hex_b1.Thm_GroundTheory_LocalField_FiltrationCocycleLiftCriterion_WeilRep_residueCard_eq_pow
import Theorems.hex_95.hex_79.Thm_GroundTheory_LocalField_one_lt_residueCard


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NormSB
open GroundTheory.LocalField.FiltrationCocycleLiftCriterion.WeilRep
variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [FiniteDimensional F E] [Algebra.IsSeparable F E]
  [Fact (Module.finrank F E = 2)]
namespace GlobalTheory.CompanionTheory.NormSB
theorem _root_.solution : 0 < residueDegree F E := by
  rcases Nat.eq_zero_or_pos (residueDegree F E) with h | h
  · have h1 := residueCard_eq_pow (K := F) (E := E)
    rw [h, pow_zero] at h1
    have h2 := one_lt_residueCard (K := E)
    omega
  · exact h
end GlobalTheory.CompanionTheory.NormSB
