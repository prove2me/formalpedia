-- Prove2me | solution 1 for Formalism.L2.SG.NGCut.NormalVectorPairings.isCompl_AH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:31:31.323575+00:00
-- url     : https://prove2.me/submissions/7a3eb2e3-2cf6-471d-8a89-c3cbcbd01b35

import Mathlib
import Definitions.hex_6d.hex_82.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_GflagSwap
import Definitions.hex_a8.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CorankRelation
import Definitions.hex_87.hex_a6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FvecMemAsp
import Theorems.hex_4a.hex_7e.Thm_Formalism_L2_SG_NGCut_NormalVectorPairings_finrank_Asp
import Theorems.hex_87.hex_52.Thm_Formalism_L2_SG_NGCut_NormalVectorPairings_Asp_inf_Hsp
import Theorems.hex_0d.hex_e2.Thm_Formalism_L2_SG_NGCut_NormalVectorPairings_finrank_Hsp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Module Matrix
open Formalism.MainNotions.S Formalism.BasicNotions
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NGCut Formalism.L2.SG.NGCut.NormalVectorPairings
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
namespace Formalism.L2.SG.NGCut.NormalVectorPairings
theorem _root_.solution (F : FlagG S r T) (F' : FlagG S r T') (hG : Gflag F F' ≠ 0) :
    IsCompl (Asp F F') (Hsp F F') := by
  refine ⟨disjoint_iff.2 (Asp_inf_Hsp F F' hG), codisjoint_iff.2 ?_⟩
  refine Submodule.eq_top_of_finrank_eq ?_
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (Asp F F') (Hsp F F')
  rw [Asp_inf_Hsp F F' hG, finrank_bot, add_zero, finrank_Asp F F' hG] at h1
  have h2 := finrank_Hsp F F' hG
  omega
end Formalism.L2.SG.NGCut.NormalVectorPairings
