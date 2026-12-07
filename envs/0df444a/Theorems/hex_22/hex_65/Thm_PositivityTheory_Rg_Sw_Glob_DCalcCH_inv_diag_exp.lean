-- Prove2me | Theorems.hex_22.hex_65.Thm_PositivityTheory_Rg_Sw_Glob_DCalcCH_inv_diag_exp
-- name    : PositivityTheory.Rg.Sw.Glob.DCalcCH.inv_diag_exp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:33:39.067611+00:00
-- url     : https://prove2.me/theorems/226595ef-ebe3-59ec-8f83-36683a20616a
-- title:
--   DCalc CH: inv diag exp
-- statement:
--   The DCalc CH construction uses the inv diag exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/DCalcC.lean#L51-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/DCalcC.lean#L51-L58

import Definitions.hex_c6.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DCalcB
import Definitions.hex_ca.hex_81.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DCalcC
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
open PositivityTheory.Rg.Sw.Glob.DCalcCH
open DCalcH DCalcBH
variable {m n : ℕ}

theorem PositivityTheory.Rg.Sw.Glob.DCalcCH.inv_diag_exp (X : Fin n → ℝ) (z : ℂ) :
    (diagonal fun j => Complex.exp (-(z * X j)))⁻¹ = diagonal fun j => Complex.exp (z * X j) := by sorry
