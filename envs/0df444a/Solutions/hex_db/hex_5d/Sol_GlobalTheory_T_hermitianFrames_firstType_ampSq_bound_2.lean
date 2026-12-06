-- Prove2me | solution 2 for GlobalTheory.T.hermitianFrames_firstType_ampSq_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T22:22:51.690819+00:00
-- url     : https://prove2.me/submissions/c4c4e2d5-eb1d-4a78-b694-c212de55bf1b

import Mathlib
import Definitions.hex_07.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianFramesFirstTypeAmpSqBound
import Definitions.hex_12.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FractionFieldToGenericStalkAlgebraMapEq
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHermND
import Definitions.hex_00.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ComplementReferenceCompactSubgroup
import Definitions.hex_b3.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianFramesFirstTypeAmpSqBoundStatement
import Theorems.hex_7f.hex_00.Thm_GlobalTheory_HL_FirstType_first_type_bound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S.Loc GlobalTheory.HL MeasureTheory
open scoped Pointwise ENNReal Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] (L : LocE F E), ∀ (r k : ℕ) (S : Frames L r k), 4 * r + 7 ≤ k → ∀ β : ℕ, (S.ampSq fun d Λ => ¬ S.BBzero d Λ ∧ ¬ S.TypeBe d Λ ∧ S.be d Λ = β) ≤ ENNReal.ofReal (2 * S.Hp ^ (9 * (r + 1) ^ 2 + 12 * (r + 1)) * (4 * S.Hp ^ (4 * (r + 1))) * (S.q : ℝ) ^ (-((k : ℤ) - 1))) * S.nn := by
  first | exact @GlobalTheory.HL.FirstType.first_type_bound | exact GlobalTheory.HL.FirstType.first_type_bound | (intros; apply GlobalTheory.HL.FirstType.first_type_bound <;> assumption)
end _root_.GlobalTheory.T
