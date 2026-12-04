-- Prove2me | Theorems.hex_46.hex_1f.Thm_GlobalTheory_GridParD_eq_low_of_mem_parD
-- name    : GlobalTheory.GridParD.eq_low_of_mem_parD
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T09:51:34.527597+00:00
-- url     : https://prove2.me/theorems/461fe48d-2cf0-5de0-965c-b0c50187f0f5
-- title:
--   Grid Par D: eq low of mem par D
-- statement:
--   The Grid Par D construction uses the eq low of mem par D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GridDataAtRealPlaceNegFirstLowEndLtCloud.lean#L98-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GridDataAtRealPlaceNegFirstLowEndLtCloud.lean#L98-L106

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

theorem GlobalTheory.GridParD.eq_low_of_mem_parD {i j : ℕ} {x : ℚ × Bool} (hx : x ∈ G.parD i j) (hs : x.2 = false) :
    ∃ l, j + 2 ≤ l ∧ l ≤ G.m ∧ ¬ Even (l - j - 1) ∧ x = (-(G.b l : ℚ), false) := by sorry
