-- Prove2me | Theorems.hex_10.hex_20.Thm_GlobalTheory_NormSum_Mass_norm_pairPoint
-- name    : GlobalTheory.NormSum.Mass.norm_pairPoint
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:39:44.78632+00:00
-- url     : https://prove2.me/theorems/10204127-ab4e-56b9-9f8f-25472623f999
-- title:
--   Mass: norm pair Point
-- statement:
--   The Mass construction uses the norm pair Point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/CuspidalUnitaryTwists/ExistsPairPoint.lean#L153-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/CuspidalUnitaryTwists/ExistsPairPoint.lean#L153-L171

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

theorem GlobalTheory.NormSum.Mass.norm_pairPoint (crv : Crv D cc δ) (pt0 : GL3Theta.IsTwoTorsionPointUnkilled D (lamOf D cc δ) t0) (k m : ℕ) (χ : HeckeU D (2 * k)) (hχ) :
    (pairPoint crv pt0 k m χ hχ).norm = (mass D (2 * k) : ℝ) := by sorry
