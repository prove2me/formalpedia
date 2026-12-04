-- Prove2me | Theorems.hex_42.hex_46.Thm_PositivityTheory_Rg_Sw_Glob_LocInstH_coeff_imP
-- name    : PositivityTheory.Rg.Sw.Glob.LocInstH.coeff_imP
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T16:10:16.136396+00:00
-- url     : https://prove2.me/theorems/4246b96c-d024-5a89-85b3-f4ae43c88b65
-- title:
--   Loc Inst H: coeff im P
-- statement:
--   The Loc Inst H construction uses the coeff im P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/LocInstA.lean#L25-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/LocInstA.lean#L25-L33

import Definitions.hex_d2.hex_de.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_LocInstSt
import Definitions.hex_4e.hex_c8.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_LocInstA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.LocInstH
variable {σ : Type}

theorem PositivityTheory.Rg.Sw.Glob.LocInstH.coeff_imP (p : MvPolynomial σ ℂ) (m : σ →₀ ℕ) : coeff m (imaginary p) = (coeff m p).im := by sorry
