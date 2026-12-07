-- Prove2me | solution 1 for GlobalTheory.BKGal.JumpDR.Horiz.shiftE_succ_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T11:20:48.130864+00:00
-- url     : https://prove2.me/submissions/f31b360a-43e2-4f7f-868f-22c1154fec33

import Mathlib
import Definitions.hex_33.hex_13.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZAEqAlgebraMapPt
import Definitions.hex_99.hex_09.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinXiExtMemRigidTensorIff
import Definitions.hex_1b.hex_78.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinSectionTrivialisesInvertPrimeTensor
import Definitions.hex_37.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EzpowMulEzpowNeg
import Theorems.hex_1c.hex_0a.Thm_GlobalTheory_BK_Ezpow_add
import Theorems.hex_77.hex_e7.Thm_GlobalTheory_BK_Rot_invL
import Theorems.hex_48.hex_38.Thm_GlobalTheory_BK_mem_shiftE
import Theorems.hex_74.hex_90.Thm_GlobalTheory_BK_mem_tot
import Theorems.hex_e9.hex_91.Thm_GlobalTheory_BK_mem_vecs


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
theorem _root_.solution (P : PhiMod O K l e a ι) (i : ℤ) :
    shiftE l e (i + 1) (P.Mext (invL l (A O K))) ≤ shiftE l e i (P.Mext (invL l (A O K))) := by
  intro y hy
  rw [mem_shiftE] at hy ⊢
  have hEz : Ezpow K l e (-i) = E K l e * Ezpow K l e (-(i + 1)) := by
    have h1 := Ezpow_natCast (K := K) l e 1
    rw [pow_one, Nat.cast_one] at h1
    rw [← h1, ← Ezpow_add (K := K) l e]
    congr 1
    ring
  rw [hEz, mul_smul]
  refine mem_tot.2 fun τ => mem_vecs.2 fun j => ?_
  exact Subalgebra.mul_mem _ (E_mem l e _) (mem_vecs.1 (mem_tot.1 hy τ) j)
end GlobalTheory.BKGal.JumpDR.Horiz
