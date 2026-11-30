-- Prove2me | Theorems.hex_31.hex_84.Thm_GlobalTheory_NormSum_Mass_exists_pairPoint
-- name    : GlobalTheory.NormSum.Mass.exists_pairPoint
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:39:44.850129+00:00
-- url     : https://prove2.me/theorems/31849292-ff0b-50d9-ba83-f6a45cf995ad
-- title:
--   Mass: exists pair Point
-- statement:
--   The Mass construction uses the exists pair Point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/CuspidalUnitaryTwists/ExistsPairPoint.lean#L207-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/CuspidalUnitaryTwists/ExistsPairPoint.lean#L207-L214

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_a7.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTwoTorsionCMPointAllConjugates
import Definitions.hex_f1.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUnitaryExtension
import Definitions.hex_a8.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSplitCharacterUnitaryGroup
import Definitions.hex_35.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryRationalConjIntersectionCardDvdInvariant
import Definitions.hex_1e.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryDoubleCosetClassesFiniteCardLe
import Definitions.hex_75.hex_6a.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_ExistsPairPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open GlobalTheory GlobalTheory.NormSum GlobalTheory.NormSum.Mass
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ t0 : ℂ}

theorem GlobalTheory.NormSum.Mass.exists_pairPoint (D : D7) (k m : ℕ) :
    ∃ (δ t0 : ℂ) (P : Pair D ⊤ δ t0 1), P.a = 0 ∧ P.d = 2 * k ∧ (∀ τ, P.n τ = m) ∧ P.J = intG D P.d ∧
      (∀ h T, P.coord h T = 1) ∧ Nonempty (Tup D P.a P.d P.n) ∧ P.norm = (mass D (2 * k) : ℝ) := by sorry
