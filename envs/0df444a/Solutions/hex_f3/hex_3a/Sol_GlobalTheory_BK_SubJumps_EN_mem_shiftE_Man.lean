-- Prove2me | solution 1 for GlobalTheory.BK.SubJumps.EN_mem_shiftE_Man
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T17:12:32.906949+00:00
-- url     : https://prove2.me/submissions/4c63785e-b103-4a88-ab84-fbbde8b2e340

import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_f8.hex_78.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EulerEAddSmulMemEisensteinShiftGraded
import Definitions.hex_70.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemAnalyticFiltrationIffLatticeFiltrationAdd
import Definitions.hex_fb.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemLOfEPowSmulMem
import Definitions.hex_76.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinJumpsSubsetOfSplitMono
import Theorems.hex_56.hex_cd.Thm_GlobalTheory_BK_SubJumps_Ezpow_zero
import Theorems.hex_ae.hex_dc.Thm_GlobalTheory_BK_E_mul_N_Ezpow
import Theorems.hex_1c.hex_0a.Thm_GlobalTheory_BK_Ezpow_add
import Theorems.hex_14.hex_19.Thm_GlobalTheory_BK_Ezpow_neg_mul
import Theorems.hex_b6.hex_d6.Thm_GlobalTheory_BK_N_mem
import Theorems.hex_26.hex_b9.Thm_GlobalTheory_BK_PhiMod_EN_apply
import Theorems.hex_af.hex_51.Thm_GlobalTheory_BK_PhiMod_conn_smul
import Theorems.hex_d5.hex_a0.Thm_GlobalTheory_BK_derivative_mem_R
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
omit [CompleteSpace K]
namespace GlobalTheory.BK.SubJumps
theorem _root_.solution (D : BKDat O K l e a ι η H) (k : ℤ) {y : Vec K a ι}
    (hy : y ∈ shiftE l e k (D.Mext (Rpi O K l e))) : D.EN y ∈ shiftE l e k (D.Mext (Rpi O K l e)) := by
  rw [mem_shiftE] at hy ⊢
  have hym : y = Ezpow K l e k • (Ezpow K l e (-k) • y) := by
    rw [smul_smul, ← Ezpow_add, add_neg_cancel, Ezpow_zero, one_smul]
  generalize Ezpow K l e (-k) • y = m at hy hym
  subst hym
  have h0 := Ezpow_neg_mul (K := K) (l := l) (e := e) k
  have key : Ezpow K l e (-k) • D.EN (Ezpow K l e k • m) = ((k : K⟦X⟧) * N K (E K l e)) • m + D.EN m := by
    rw [PhiMod.EN_apply, PhiMod.conn_smul, smul_add, smul_smul, E_mul_N_Ezpow,
      smul_comm (E K l e) (Ezpow K l e k) (D.conn m), ← PhiMod.EN_apply, smul_add, smul_smul,
      smul_smul, h0, one_smul]
    congr 1
    congr 1
    linear_combination ((k : K⟦X⟧) * N K (E K l e)) * h0
  rw [key]
  refine add_mem ?_ (D.EN_mem_Man hy)
  exact (D.Mext (Rpi O K l e)).smul_mem ⟨_, mul_mem (intCast_mem _ k)
    (N_mem (derivative_mem_R l (E_mem l e _)))⟩ hy
end GlobalTheory.BK.SubJumps
