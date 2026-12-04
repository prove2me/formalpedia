-- Prove2me | Theorems.hex_07.hex_8e.Thm_GlobalTheory_ParPairArrows_cen_bounds
-- name    : GlobalTheory.ParPairArrows.cen_bounds
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T10:18:25.083033+00:00
-- url     : https://prove2.me/theorems/078ef38e-798c-53c4-8e97-556d538145db
-- title:
--   Par Pair Arrows: cen bounds
-- statement:
--   The Par Pair Arrows construction uses the cen bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ContragredientThetaParamsColumnArrows.lean#L53-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ContragredientThetaParamsColumnArrows.lean#L53-L57

import Mathlib
import Definitions.hex_98.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsRealThetaParameterPairThetaPartnerSignedParameStatement
import Definitions.hex_7c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContragredientThetaParamsColumnArrows
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open MeasureTheory Matrix GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Grid
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.PairLift
open GlobalTheory GlobalTheory.ParPairArrows
open GlobalTheory.SignedHC Finset
variable (G : GridData)

theorem GlobalTheory.ParPairArrows.cen_bounds (hN : G.NearMid) {i : ℕ} (hi : i < G.m) :
    G.a (G.m - i) + G.ga / 2 - 1 ≤ (G.cen (G.m - i) : ℚ) ∧ (G.cen (G.m - i) : ℚ) ≤ G.a (G.m - i) + G.ga / 2 + 1 := by sorry
