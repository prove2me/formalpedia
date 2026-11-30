-- Prove2me | solution 1 for Formalism.MainNotions.GlobalTheoryTheory.JDB.m_large_fam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:31:42.83988+00:00
-- url     : https://prove2.me/submissions/802e24c8-37d2-4ae8-934f-d9fa1902c151

import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Definitions.hex_9c.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_Chosen
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
import Theorems.hex_03.hex_34.Thm_Formalism_MainNotions_GlobalTheoryTheory_JDB_m_ge
import Theorems.hex_6d.hex_f0.Thm_Formalism_MainNotions_Lnk_m_ge


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions
open Formalism.MainNotions.GlobalTheoryTheory.JDB
open Formalism.FrobeniusOrbits
namespace Formalism.MainNotions.GlobalTheoryTheory.JDB
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (K : ℝ) :
    ∃ x0 : ℝ, ∀ x, x0 ≤ x → Fm.x1 < x → ∀ i : Fm.Ix x, K ≤ ((Fm.D x i).R.m : ℝ) := by
  refine ⟨(max K 0) ^ 4, fun x hx hx1 i => ?_⟩
  have h1 := m_ge (Fm.L x i) (Fm.sizes x hx1 i)
  rw [Fm.L_x x i hx1] at h1
  have hK0 : 0 ≤ max K 0 := le_max_right _ _
  have h3 : ((max K 0) ^ 4) ^ ((1 : ℝ) / 4) ≤ x ^ ((1 : ℝ) / 4) :=
    Real.rpow_le_rpow (by positivity) hx (by norm_num)
  have h4 : ((max K 0) ^ 4) ^ ((1 : ℝ) / 4) = max K 0 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hK0]
    norm_num
  linarith [le_max_left K 0]
end Formalism.MainNotions.GlobalTheoryTheory.JDB
