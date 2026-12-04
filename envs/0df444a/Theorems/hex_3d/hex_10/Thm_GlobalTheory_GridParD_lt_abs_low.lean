-- Prove2me | Theorems.hex_3d.hex_10.Thm_GlobalTheory_GridParD_lt_abs_low
-- name    : GlobalTheory.GridParD.lt_abs_low
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:50:26.304553+00:00
-- url     : https://prove2.me/theorems/3d10d9df-483a-5338-ba61-412fef32beef
-- title:
--   Grid Par D: lt abs low
-- statement:
--   The Grid Par D construction uses the lt abs low property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GridDataAtRealPlaceNegFirstLowEndLtCloud.lean#L108-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GridDataAtRealPlaceNegFirstLowEndLtCloud.lean#L108-L149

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

theorem GlobalTheory.GridParD.lt_abs_low {i j : ℕ} {h : ℚ} (h0 : 0 ≤ h) (hnear : G.NearMid)
    (hB1 : ∀ q, 2 ≤ q → q ≤ G.k → -(G.b 1 : ℚ) < G.v q)
    (heb : ∀ l, 1 ≤ l → l + 1 ≤ G.m → ((G.t : ℚ) + 3) / 2 ≤ G.b (l + 1) - G.e l)
    (hbb : ∀ l, 1 ≤ l → l + 1 ≤ G.m → h < (G.b (l + 1) : ℚ) - G.b l) (hga : h + G.s + 2 ≤ G.ga)
    {l : ℕ} (hl1 : j + 2 ≤ l) (hl2 : l ≤ G.m) (hodd : ¬ Even (l - j - 1)) {y : ℚ × Bool} (hy : y ∈ G.parD i j) (hys : y.2 = true) :
    h < |-(G.b l : ℚ) - y.1| := by sorry
