-- Prove2me | Theorems.hex_15.hex_a7.Thm_GlobalTheory_GridParD_b_add_lt
-- name    : GlobalTheory.GridParD.b_add_lt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T09:51:22.983496+00:00
-- url     : https://prove2.me/theorems/15a7a71e-0af7-5cfa-9c3a-80a86ef22a14
-- title:
--   Grid Par D: b add lt
-- statement:
--   The Grid Par D construction uses the b add lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GridDataAtRealPlaceNegFirstLowEndLtCloud.lean#L18-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GridDataAtRealPlaceNegFirstLowEndLtCloud.lean#L18-L25

import Mathlib
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_ac.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridDataAtRealPlaceNegFirstLowEndLtCloud
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open MeasureTheory Matrix GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Grid
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.PairLift
open GlobalTheory GlobalTheory.GridParD
open GlobalTheory.SignedHC Finset
variable (G : GridData)

theorem GlobalTheory.GridParD.b_add_lt {h : ℚ} (hbb : ∀ l, 1 ≤ l → l + 1 ≤ G.m → h < (G.b (l + 1) : ℚ) - G.b l) {l l' : ℕ} (h1 : 1 ≤ l)
    (hll : l < l') (hl' : l' ≤ G.m) : h + G.b l < G.b l' := by sorry
