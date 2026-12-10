-- Prove2me | Theorems.hex_05.hex_38.Thm_PositivityTheory_Rg_BcB_E2_ker_approx
-- name    : PositivityTheory.Rg.BcB.E2.ker_approx
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T05:36:57.26891+00:00
-- url     : https://prove2.me/theorems/0538248d-c8ae-571f-b105-124c506b31ed
-- title:
--   E2: ker approx
-- statement:
--   The E2 construction uses the ker approx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/EigenvalueSeparation/AlmostEverywhereEigen/ConvEqOfIsROp.lean#L11-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/EigenvalueSeparation/AlmostEverywhereEigen/ConvEqOfIsROp.lean#L11-L29

import Definitions.hex_d9.hex_49.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_EigenvalueSeparation_AlmostEverywhereEigen_OrthogonalKeepingHolds
import Definitions.hex_ad.hex_17.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_EigenvalueSeparation_AlmostEverywhereEigen_ConvEqOfIsROp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory
open GlobalTheory.CuspRep PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.E1
open scoped Pointwise
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E2

theorem PositivityTheory.Rg.BcB.E2.ker_approx (X : Ctx) (φ : X.G → ℂ) (hφ : Tst φ) (x y : X.G) (ε : ℝ) (hε : 0 < ε) : ∃ W ∈ nhds (1 : X.G), ∀ ψ,
    IsBump X ψ → tsupport ψ ⊆ W → ‖ker X.Γ (cv X.μ (adj ψ) (cv X.μ φ ψ)) x y - ker X.Γ φ x y‖ ≤ ε := by sorry
