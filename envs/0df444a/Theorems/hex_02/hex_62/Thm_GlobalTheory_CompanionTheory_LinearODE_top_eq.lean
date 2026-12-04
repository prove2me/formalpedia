-- Prove2me | Theorems.hex_02.hex_62.Thm_GlobalTheory_CompanionTheory_LinearODE_top_eq
-- name    : GlobalTheory.CompanionTheory.LinearODE.top_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T10:08:38.278203+00:00
-- url     : https://prove2.me/theorems/02621c93-ca31-50da-8621-b5cbbee8c1e7
-- title:
--   Linear ODE: top eq
-- statement:
--   The Linear ODE construction uses the top eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LinearOdeValueDeterminedByShifts.lean#L13-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LinearOdeValueDeterminedByShifts.lean#L13-L22

import Mathlib
import Definitions.hex_4f.hex_79.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_AffineGLForms_CuspInvariantsFinite_CuspInvFin
import Definitions.hex_43.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LinearOdeValueDeterminedByShifts
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LinearODE

theorem GlobalTheory.CompanionTheory.LinearODE.top_eq {p : Polynomial ℂ} (hp : p.Monic) {F : ℕ → ℝ → ℂ}
    (hrel : ∀ s : ℝ, ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * F k s = 0) (s : ℝ) :
    F p.natDegree s = - ∑ k : Fin p.natDegree, p.coeff k * F k s := by sorry
