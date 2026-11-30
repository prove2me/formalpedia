-- Prove2me | Theorems.hex_1b.hex_9e.Thm_GlobalTheory_KeyPow_Test_isLieBasis_of_isDiff
-- name    : GlobalTheory.KeyPow.Test.isLieBasis_of_isDiff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:48:57.638038+00:00
-- url     : https://prove2.me/theorems/1b9e8b74-b00d-535b-9788-12845365d0a7
-- title:
--   Test: is Lie Basis of is Diff
-- statement:
--   The Test construction uses the is Lie Basis of is Diff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/FundamentalDomains/IsLocalModelOfIntegral.lean#L64-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/FundamentalDomains/IsLocalModelOfIntegral.lean#L64-L82

import Mathlib
import Definitions.hex_6d.hex_9d.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_KeyFormulaPowOfKeyFormula
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_85.hex_43.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsDiffSumSmulOfIsLieComb
import Definitions.hex_41.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_DualNumberRingHomExt
import Definitions.hex_ee.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyPBRing
import Definitions.hex_d5.hex_07.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsLieBasisIffIsUnitDet
import Definitions.hex_8f.hex_ef.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_IsLocalModelOfIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.KeyPow GlobalTheory.KeyPow.Test

theorem GlobalTheory.KeyPow.Test.isLieBasis_of_isDiff (P : Out.PolAV (Sp ℂ)) (u : HolUnif P.A P.L P.g)
    (h₁ : ∀ v, IsTangent v → ∃! w, u.IsDiff w v) (h₂ : ∀ w, ∃! v, IsTangent v ∧ u.IsDiff w v) {c : ℂ} (hc : c ≠ 0)
    (v : Fin P.g → (epsR ℂ ⟶ P.A)) (ht : ∀ i, IsTangent (v i)) (hd : ∀ i, u.IsDiff (Pi.single i c) (v i)) :
    IsLieBasis v := by sorry
