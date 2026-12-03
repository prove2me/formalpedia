-- Prove2me | solution 1 for Formalism.L2.DIV.BlockDat.lf_lvl_vE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T09:08:01.082187+00:00
-- url     : https://prove2.me/submissions/0d3b51b5-350d-4db6-b7c9-4701bae0b9dd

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
import Theorems.hex_23.hex_84.Thm_Formalism_L2_DIV_BlockDat_lf_lvl_proj
import Theorems.hex_0b.hex_3b.Thm_Formalism_L2_DIV_BlockDat_lf_v_proj
import Theorems.hex_5a.hex_61.Thm_Formalism_L2_DIV_BlockDat_lf_lvl_mul_good
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_d2.hex_b9.Thm_Formalism_L2_DIV_group_action_matrix_hom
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
open Formalism.L2.DIV.BlockDat
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}
  {B : BlockDat K G Pl0} {ℓ : Lvl K G} {Z : Submodule K B.S.Forms} {v0 : InfinitePlace K} {s : ℕ}
namespace Formalism.L2.DIV.BlockDat
theorem _root_.solution (h : BlockHyp B ℓ v0 s) :
    B.S.lvlE B.r ℓ.P ℓ.ψ * B.S.lvlPr B.r ℓ.P ℓ.ψ * B.vE ℓ = B.vE ℓ := by
  obtain ⟨⟨h1, -⟩, h2⟩ := lf_v_proj h
  have h3 := (group_action_matrix_hom K B.S G B.r).2 (lvlIdem ℓ.P ℓ.ψ) (goodAt ℓ.X ℓ.P ℓ.ψ)
  rw [lf_lvl_mul_good h] at h3
  rw [(lf_lvl_proj h).2]
  calc B.S.gaMat B.r (lvlIdem ℓ.P ℓ.ψ) * B.vE ℓ
      = B.S.gaMat B.r (lvlIdem ℓ.P ℓ.ψ) * (B.vE ℓ * (B.vPr ℓ * B.vE ℓ)) := by rw [h1, Matrix.mul_one]
    _ = (B.S.gaMat B.r (lvlIdem ℓ.P ℓ.ψ) * (B.vE ℓ * B.vPr ℓ)) * B.vE ℓ := by simp only [Matrix.mul_assoc]
    _ = B.vE ℓ * B.vPr ℓ * B.vE ℓ := by rw [h2, ← h3]
    _ = B.vE ℓ := by rw [Matrix.mul_assoc, h1, Matrix.mul_one]
end Formalism.L2.DIV.BlockDat
