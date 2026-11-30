-- Prove2me | solution 1 for GlobalTheory.BK.SubJumps.mem_shiftE_Man_of_Lan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T18:00:02.714946+00:00
-- url     : https://prove2.me/submissions/9b665107-a861-4a39-998d-5dfb9db17a95

import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_f8.hex_78.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EulerEAddSmulMemEisensteinShiftGraded
import Definitions.hex_70.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemAnalyticFiltrationIffLatticeFiltrationAdd
import Definitions.hex_fb.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemLOfEPowSmulMem
import Definitions.hex_76.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinJumpsSubsetOfSplitMono
import Theorems.hex_9a.hex_5c.Thm_GlobalTheory_BK_SubJumps_shiftE_le
import Theorems.hex_12.hex_d8.Thm_GlobalTheory_BK_BKDat_smul_mem_Mext
import Theorems.hex_1c.hex_0a.Thm_GlobalTheory_BK_Ezpow_add
import Theorems.hex_48.hex_38.Thm_GlobalTheory_BK_mem_shiftE


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries GlobalTheory.BK
open GlobalTheory GlobalTheory.BK GlobalTheory.BK.SubJumps
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [Algebra O K]
  [IsUnitBall O K] {l e a : ℕ} [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a]
  [TameDescentExponentData K l e a] {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {η H : ℕ}
namespace GlobalTheory.BK.SubJumps
theorem _root_.solution (D : BKDat O K l e a ι η H) {j k : ℤ} (h : k + η ≤ j) {z : Vec K a ι}
    (hz : z ∈ shiftE l e j (D.ext (Rpi O K l e))) : z ∈ shiftE l e k (D.Mext (Rpi O K l e)) := by
  have h1 := D.smul_mem_Mext (A_le_Rpi l e) (mem_shiftE.1 hz)
  rw [← Ezpow_natCast, smul_smul, ← Ezpow_add] at h1
  refine shiftE_le (invL_A_le_Rpi l e) _ (show k ≤ j - η by omega) (mem_shiftE.2 ?_)
  rwa [show -(j - (η : ℤ)) = (η : ℤ) + -j by ring]
end GlobalTheory.BK.SubJumps
