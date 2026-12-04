-- Prove2me | Theorems.hex_39.hex_d4.Thm_PositivityTheory_Rg_Sw_Glob_Vac_finite_bad
-- name    : PositivityTheory.Rg.Sw.Glob.Vac.finite_bad
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T18:09:07.332383+00:00
-- url     : https://prove2.me/theorems/39d40e7c-b68c-537e-8afd-b17abc2ef152
-- title:
--   Vac: finite bad
-- statement:
--   The Vac construction uses the finite bad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/LocVacC.lean#L62-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/LocVacC.lean#L62-L90

import Definitions.hex_86.hex_8f.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_LocVacB
import Definitions.hex_4e.hex_7b.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_LocVacC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Filter Topology Polynomial
open scoped ComplexConjugate
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.Vac
variable {n : ℕ}

theorem PositivityTheory.Rg.Sw.Glob.Vac.finite_bad (g : GR n) :
    {s : ℝ | ((mR g).toBlocks₂₁ + (s : ℂ) • (mR g).toBlocks₂₂).det = 0}.Finite := by sorry
