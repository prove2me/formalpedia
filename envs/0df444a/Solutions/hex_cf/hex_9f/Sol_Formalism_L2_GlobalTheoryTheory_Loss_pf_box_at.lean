-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Loss.pf_box_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:23:01.917707+00:00
-- url     : https://prove2.me/submissions/27b1a49d-1da9-4988-bb46-fe7e66f7dd0d

import Definitions.hex_f3.hex_d2.Def_Formalism_LocalToGlobal_GlobalTheory_SuppSat
import Definitions.hex_9e.hex_67.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSaa
import Definitions.hex_ee.hex_dc.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSk
import Definitions.hex_3d.hex_9d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_GenericFramesLetters
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_19.hex_0f.Def_Formalism_LocalToGlobal_GlobalTheory_PowFourLtCeilThresholdPrime
import Theorems.hex_31.hex_7a.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pf_mem_TT
import Theorems.hex_d4.hex_2d.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pf_cast_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Loss
open Formalism.BasicNotions Formalism.MainNotions
variable {eps : ℝ} {Fm : FamP eps} {x : ℝ} {i0 : Fm.Ix x}
namespace Formalism.L2.GlobalTheoryTheory.Loss
theorem _root_.solution {W : Finset ℤ} {a : G.HH (Fm.D x i0) → ℤ} (ha : a ∈ G.box (Fm.D x i0) W) {n : ℕ}
    (hn : n ∈ Fm.TTn x) : a ((Fm.D x i0).R.ofNat n) ∈ W := by
  classical
  unfold G.box at ha
  rw [Fintype.mem_piFinset] at ha
  have h := ha ((Fm.D x i0).R.ofNat n)
  rwa [if_pos ((pf_mem_TT _).2 (by rw [pf_cast_val hn]; exact hn))] at h
end Formalism.L2.GlobalTheoryTheory.Loss
