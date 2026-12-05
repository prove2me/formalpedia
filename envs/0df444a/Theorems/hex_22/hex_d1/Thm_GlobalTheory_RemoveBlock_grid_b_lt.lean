-- Prove2me | Theorems.hex_22.hex_d1.Thm_GlobalTheory_RemoveBlock_grid_b_lt
-- name    : GlobalTheory.RemoveBlock.grid_b_lt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T10:44:23.476982+00:00
-- url     : https://prove2.me/theorems/22d1e01c-457b-5464-b17f-1185cdde9e1e
-- title:
--   Remove Block: grid b lt
-- statement:
--   The Remove Block construction uses the grid b lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ContragredientThetaParamsRemoveBlockArrow.lean#L83-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ContragredientThetaParamsRemoveBlockArrow.lean#L83-L93

import Mathlib
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_98.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsRealThetaParameterPairThetaPartnerSignedParameStatement
import Definitions.hex_c5.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContragredientThetaParamsRemoveBlockArrow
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
open GlobalTheory GlobalTheory.RemoveBlock
open GlobalTheory.SignedHC
variable (D : D7) (τ : D.what₂.Tau)

theorem GlobalTheory.RemoveBlock.grid_b_lt (hS : GlobalTheory.IndefiniteRowSideFullHecke.CuspAlongSmoothLifts.Sizes D) {l l' : ℕ} (h1 : 1 ≤ l) (h : l < l') (h2 : l' ≤ D.R.m) :
    ((grid D τ).b l : ℚ) + 2 * (bigN D : ℚ) ^ 3 < (grid D τ).b l' := by sorry
