-- Prove2me | Theorems.hex_47.hex_1d.Thm_PositivityTheory_RgBcC_RealD_mem_harmSet
-- name    : PositivityTheory.RgBcC.RealD.mem_harmSet
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T18:27:34.961171+00:00
-- url     : https://prove2.me/theorems/471d7628-1c9b-547d-9ed6-5a5765171495
-- title:
--   Real D: mem harm Set
-- statement:
--   The Real D construction uses the mem harm Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/RealDescent/RealLeviDescent/MuQMemHarmSet.lean#L15-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/RealDescent/RealLeviDescent/MuQMemHarmSet.lean#L15-L19

import Definitions.hex_f7.hex_23.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_ConeWeightsNotSecondType
import Definitions.hex_03.hex_ee.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_MuQMemHarmSet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.RealD
open PositivityTheory.RgBcC.Real
variable {n : ℕ}

theorem PositivityTheory.RgBcC.RealD.mem_harmSet {lam : Fin n → ℤ} {μ : Fin n → ℝ} (h : μ ∈ harmSet lam) :
    ∃ l : Fin n → Fin n, IsLev lam (fun a => (l a : ℕ)) ∧ μ = muQ lam fun a => (l a : ℕ) := by sorry
