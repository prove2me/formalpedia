-- Prove2me | Theorems.hex_0f.hex_87.Thm_PositivityTheory_Rg_Sw_Glob_DBoundH_entC_add
-- name    : PositivityTheory.Rg.Sw.Glob.DBoundH.entC_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:00:01.455547+00:00
-- url     : https://prove2.me/theorems/0f8714ef-9ef1-5cb5-8088-eeda6286f6a5
-- title:
--   DBound H: ent C add
-- statement:
--   The DBound H construction uses the ent C add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/DBound.lean#L138-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/DBound.lean#L138-L141

import Definitions.hex_ce.hex_cb.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DetNeOfPosDef
import Definitions.hex_e9.hex_8e.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DBound
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Topology
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob
open PositivityTheory.Rg.Sw.Glob.DBoundH
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {n : ℕ} {T : Type} [TopologicalSpace T]
omit [Fintype ι] [DecidableEq ι]

theorem PositivityTheory.Rg.Sw.Glob.DBoundH.entC_add {S : Set T} {f g : T → Matrix ι ι ℂ} (hf : EntC S f) (hg : EntC S g) :
    EntC S (fun z => f z + g z) := by sorry
