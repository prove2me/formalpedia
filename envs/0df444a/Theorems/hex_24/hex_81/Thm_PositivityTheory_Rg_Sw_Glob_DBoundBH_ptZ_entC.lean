-- Prove2me | Theorems.hex_24.hex_81.Thm_PositivityTheory_Rg_Sw_Glob_DBoundBH_ptZ_entC
-- name    : PositivityTheory.Rg.Sw.Glob.DBoundBH.ptZ_entC
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:46:36.314699+00:00
-- url     : https://prove2.me/theorems/24815059-0eff-5b95-b776-6b20bd496eba
-- title:
--   DBound BH: pt Z ent C
-- statement:
--   The DBound BH construction uses the pt Z ent C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/DBoundB.lean#L40-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/DBoundB.lean#L40-L58

import Definitions.hex_59.hex_30.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DBoundA
import Definitions.hex_eb.hex_54.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DBoundB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Topology Filter
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob
open PositivityTheory.Rg.Sw.Glob.DBoundBH
open DBoundH DBoundAH
variable {n : ℕ}

theorem PositivityTheory.Rg.Sw.Glob.DBoundBH.ptZ_entC (X : Fin n → ℝ) (s : ℂ) (hs : s = Complex.I ∨ s = -Complex.I) :
    EntC (Set.univ ×ˢ stripS X) (fun p : GR n × ℂ => ptZ p.1 X p.2 s) := by sorry
