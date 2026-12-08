-- Prove2me | Theorems.hex_3d.hex_b3.Thm_GlobalTheory_HessForm_contDiffOn_sesq
-- name    : GlobalTheory.HessForm.contDiffOn_sesq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T01:04:19.736975+00:00
-- url     : https://prove2.me/theorems/3db39fc2-4425-55ca-bb01-41e7b8952130
-- title:
--   Hess Form: cont Diff On sesq
-- statement:
--   The Hess Form construction uses the cont Diff On sesq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FderivApplyEq.lean#L113-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FderivApplyEq.lean#L113-L121

import Mathlib
import Definitions.hex_a2.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BetaLowerAndSmul
import Definitions.hex_bf.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FderivApplyEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.DegreeFormula GlobalTheory.HodgeDomain
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HessForm
variable {ι : Type} [Fintype ι] {p q : ℕ}

theorem GlobalTheory.HessForm.contDiffOn_sesq {G : Fl ι p q → ℝ} {U : Set (Fl ι p q)} (hG : ContDiffOn ℝ ∞ G U) (hU : IsOpen U)
    (ξ ζ : Pt ι p q) : ContDiffOn ℝ ∞ (fun v => sesq (hess G v) ξ ζ) U := by sorry
