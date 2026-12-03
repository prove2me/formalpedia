-- Prove2me | solution 1 for Formalism.L2.DIV.orthogonal_tower_projection
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:00:50.135335+00:00
-- url     : https://prove2.me/submissions/245b12cb-b7cc-4744-9011-862909a3ab26

import Mathlib
import Definitions.hex_dd.hex_d9.Def_Formalism_LocalToGlobal_Divisibility_LiftLat
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_a1.hex_60.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ConjugateWeightLatticeOfGeneral
import Definitions.hex_33.hex_5b.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_CommutingTwist
import Definitions.hex_dc.hex_f7.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ClassSumDualGeOfFamily
import Definitions.hex_78.hex_6c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IndexBasic
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_4e.hex_83.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_RamBasic
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply



set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.L2.Indef
variable {K : Type} [Field K] [StarRing K] {n a b d : ℕ}
namespace Formalism.L2.DIV
theorem _root_.solution (H : Matrix (Fin n) (Fin n) K) (V : Matrix (Fin n) (Fin b) K) (Vp : Matrix (Fin b) (Fin n) K)
    (Z : Matrix (Fin b) (Fin d) K) (Q : Matrix (Fin d) (Fin b) K) (c : K) (hc : c ≠ 0)
    (b2 : Vᴴ * H * (1 - V * Vp) = 0) (c2 : Zᴴ * (c • (Vᴴ * H * V)) * (1 - Z * Q) = 0) :
    (V * Z)ᴴ * H * (1 - V * Z * Q * Vp) = 0 := by
  have e1 : Vᴴ * H = Vᴴ * H * V * Vp := by
    have h := b2
    rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at h
    rw [Matrix.mul_assoc (Vᴴ * H) V Vp]
    exact h
  have c2' : Zᴴ * (Vᴴ * H * V) * (1 - Z * Q) = 0 := by
    have h : c • (Zᴴ * (Vᴴ * H * V) * (1 - Z * Q)) = 0 := by
      rw [← c2, Matrix.mul_smul, Matrix.smul_mul]
    have h' := congrArg (fun M => c⁻¹ • M) h
    simpa [smul_smul, inv_mul_cancel₀ hc] using h'
  have e2 : Zᴴ * (Vᴴ * H * V) = Zᴴ * (Vᴴ * H * V) * Z * Q := by
    have h := c2'
    rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at h
    rw [Matrix.mul_assoc (Zᴴ * (Vᴴ * H * V)) Z Q]
    exact h
  rw [Matrix.conjTranspose_mul, Matrix.mul_sub, Matrix.mul_one, sub_eq_zero]
  calc Zᴴ * Vᴴ * H = Zᴴ * (Vᴴ * H) := Matrix.mul_assoc _ _ _
    _ = Zᴴ * (Vᴴ * H * V * Vp) := by rw [← e1]
    _ = Zᴴ * (Vᴴ * H * V) * Vp := by simp only [Matrix.mul_assoc]
    _ = Zᴴ * (Vᴴ * H * V) * Z * Q * Vp := by rw [← e2]
    _ = Zᴴ * Vᴴ * H * (V * Z * Q * Vp) := by simp only [Matrix.mul_assoc]
end Formalism.L2.DIV
