-- Prove2me | Theorems.hex_2c.hex_f3.Thm_PositivityTheory_Rg_Sw_Glob_DCalcBH_fF_hasDeriv
-- name    : PositivityTheory.Rg.Sw.Glob.DCalcBH.fF_hasDeriv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T23:11:55.458173+00:00
-- url     : https://prove2.me/theorems/2cf3f54d-e4be-543f-8eaf-1e77fa3ec90f
-- title:
--   DCalc BH: f F has Deriv
-- statement:
--   The DCalc BH construction uses the f F has Deriv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/DCalcB.lean#L63-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/DCalcB.lean#L63-L78

import Definitions.hex_05.hex_c2.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DCalcA
import Definitions.hex_c6.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DCalcB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MvPolynomial
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob
open PositivityTheory.Rg.Sw.Glob.DCalcBH
open DCalcH
variable {m n : ℕ}

theorem PositivityTheory.Rg.Sw.Glob.DCalcBH.fF_hasDeriv (c : ℝ) (X : Fin n → ℝ) (P : PX m n) (u : Fin m → Fin n → ℂ) (s : ℝ) :
    HasDerivAt (fF c X P u) (fF c X (dil c X P) u s) s := by sorry
