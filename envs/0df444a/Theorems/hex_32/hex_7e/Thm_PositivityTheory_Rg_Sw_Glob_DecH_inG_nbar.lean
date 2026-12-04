-- Prove2me | Theorems.hex_32.hex_7e.Thm_PositivityTheory_Rg_Sw_Glob_DecH_inG_nbar
-- name    : PositivityTheory.Rg.Sw.Glob.DecH.inG_nbar
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T16:51:57.654654+00:00
-- url     : https://prove2.me/theorems/327eacfb-8ed8-5bd4-9d7c-1bcf43fca867
-- title:
--   Dec H: in G nbar
-- statement:
--   The Dec H construction uses the in G nbar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/Decomp.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/Decomp.lean#L21-L24

import Definitions.hex_06.hex_4a.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DecompB
import Definitions.hex_22.hex_06.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_Decomp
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
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.DecH
variable {n : ℕ}

theorem PositivityTheory.Rg.Sw.Glob.DecH.inG_nbar {c : Matrix (Fin n) (Fin n) ℂ} (hc : cᴴ = c) : InG (nbar c) := by sorry
