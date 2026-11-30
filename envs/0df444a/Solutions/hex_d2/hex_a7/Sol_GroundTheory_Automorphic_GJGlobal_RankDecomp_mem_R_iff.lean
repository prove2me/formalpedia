-- Prove2me | solution 1 for GroundTheory.Automorphic.GJGlobal.RankDecomp.mem_R_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T17:08:03.738409+00:00
-- url     : https://prove2.me/submissions/cd9f129e-1b86-42c9-a8e6-62491012b12b

import Mathlib
import Definitions.hex_93.hex_4b.Def_GroundTheory_PowerSubgroups_CountableNeighbourhoods_SingleMemInitialCoordSubspace
import Definitions.hex_b6.hex_62.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalUnfoldRank
import Theorems.hex_9c.hex_e8.Thm_GroundTheory_Automorphic_GJGlobal_RankDecomp_finrank_U0
import Theorems.hex_fb.hex_b4.Thm_GroundTheory_Automorphic_GJGlobal_RankDecomp_rank_add_finrank_kerM
import Theorems.hex_64.hex_92.Thm_GroundTheory_Automorphic_GJGlobal_RankDecomp_U0_le_kerM_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Function Module
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJGlobal
open GroundTheory.Automorphic.GJGlobal.RankDecomp
variable {K : Type*} [Field K] {n : ℕ} (k : ℕ)
variable {k}
namespace GroundTheory.Automorphic.GJGlobal.RankDecomp
theorem _root_.solution (hk : k ≤ n) {Z : Matrix (Fin n) (Fin n) K} : Z ∈ R k ↔ kerM Z = U0 k := by
  have hsum := rank_add_finrank_kerM Z
  constructor
  · rintro ⟨h1, h2⟩
    refine (Submodule.eq_of_le_of_finrank_eq (U0_le_kerM_iff.2 h1) ?_).symm
    rw [finrank_U0 hk]
    omega
  · intro h
    refine ⟨U0_le_kerM_iff.1 h.ge, ?_⟩
    rw [h, finrank_U0 hk] at hsum
    omega
end GroundTheory.Automorphic.GJGlobal.RankDecomp
