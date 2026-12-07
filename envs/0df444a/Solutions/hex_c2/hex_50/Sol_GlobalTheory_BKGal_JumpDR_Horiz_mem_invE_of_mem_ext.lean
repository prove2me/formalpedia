-- Prove2me | solution 1 for GlobalTheory.BKGal.JumpDR.Horiz.mem_invE_of_mem_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T11:20:45.007591+00:00
-- url     : https://prove2.me/submissions/61024180-2b99-4bfb-a814-44fef86439a8

import Mathlib
import Definitions.hex_37.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EzpowMulEzpowNeg
import Definitions.hex_33.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsHorizontalVectorOfBreuilKisinJump
import Theorems.hex_32.hex_0d.Thm_GlobalTheory_BK_PhiMod_mx_mem
import Theorems.hex_77.hex_e7.Thm_GlobalTheory_BK_Rot_invL
import Theorems.hex_41.hex_10.Thm_GlobalTheory_BK_away_mono
import Theorems.hex_74.hex_90.Thm_GlobalTheory_BK_mem_tot


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries Matrix GlobalTheory.BK GlobalTheory.BKGal.JumpDR
open GlobalTheory GlobalTheory.BKGal GlobalTheory.BKGal.JumpDR GlobalTheory.BKGal.JumpDR.Horiz
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K]
  {l e a : ℕ} [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [CompleteSpace K]
  {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.BKGal.JumpDR.Horiz
theorem _root_.solution (P : PhiMod O K l e a ι) {y : Vec K a ι} (hy : y ∈ P.ext (invL l (A O K)))
    (τ : ZMod a) (j : ι) : y τ j ∈ invE l e (invL l (A O K)) := by
  obtain ⟨m, hm, hv⟩ := P.mem_extc.1 (mem_tot.1 hy τ)
  rw [hv]
  exact Subalgebra.sum_mem _ fun k _ => mul_mem
    (away_mono (le_away _ _) rfl (P.mx_mem τ j k)) (le_away _ _ (hm k))
end GlobalTheory.BKGal.JumpDR.Horiz
