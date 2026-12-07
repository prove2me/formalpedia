-- Prove2me | Theorems.hex_2e.hex_d8.Thm_PositivityTheory_Rg_Sw_Glob_VacD_dR_conjTranspose
-- name    : PositivityTheory.Rg.Sw.Glob.VacD.dR_conjTranspose
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:22:03.916742+00:00
-- url     : https://prove2.me/theorems/2ed8efb6-62a1-58c0-89cd-ee75a214cec0
-- title:
--   Vac D: d R conj Transpose
-- statement:
--   The Vac D construction uses the d R conj Transpose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/DRConjTranspose.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/DRConjTranspose.lean#L15-L16

import Definitions.hex_bd.hex_38.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_GramXDiag
import Definitions.hex_7a.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DRConjTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.VacD
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.VacB
variable {n : ℕ}

theorem PositivityTheory.Rg.Sw.Glob.VacD.dR_conjTranspose (β : Fin n → ℝ) : (dR β)ᴴ = dR β := by sorry
