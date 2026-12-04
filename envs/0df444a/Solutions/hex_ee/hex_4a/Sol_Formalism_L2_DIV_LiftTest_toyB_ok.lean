-- Prove2me | solution 1 for Formalism.L2.DIV.LiftTest.toyB_ok
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:54:10.792156+00:00
-- url     : https://prove2.me/submissions/59f2a2c5-1ad2-4379-8127-0a0ea7610797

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
import Theorems.hex_9e.hex_53.Thm_Formalism_L2_DIV_LiftTest_lf_mem_cmMax_rat
import Theorems.hex_6f.hex_79.Thm_Formalism_L2_DIV_LiftTest_comm1
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c7.hex_ee.Thm_Formalism_L2_DIV_CoF_val_injective
import Theorems.hex_98.hex_1f.Thm_Formalism_L2_DIV_Test_rat_isConjAt
import Theorems.hex_ac.hex_c4.Thm_Formalism_L2_DIV_Test_regAct_good
import Theorems.hex_51.hex_64.Thm_Formalism_L2_DIV_Test_reg_H_posDef
import Theorems.hex_68.hex_66.Thm_Formalism_L2_DIV_Test_reg_good
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_c8.hex_83.Thm_Formalism_L2_NCov_maxGen_smul_one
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
open Formalism Formalism.L2 Formalism.L2.DIV Formalism.L2.DIV.LiftTest
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.Col Formalism.L2.DIV.Test
variable (G : Type) [Group G] [Fintype G]
namespace Formalism.L2.DIV.LiftTest
theorem _root_.solution : (exampleB G).Ok 1 where
  good := reg_good ℚ G
  hrat := fun _ _ => lf_mem_cmMax_rat _
  hpos := fun v => reg_H_posDef ℚ G v (rat_isConjAt v)
  act := regAct_good ℚ G
  actRat := fun _ _ _ => lf_mem_cmMax_rat _
  comm := fun i j => comm1 (V := (regCSD ℚ G).Forms) _ _
  split := by
    intro i
    rw [eq_top_iff]
    refine le_trans ?_ (le_iSup _ ((gaussBin 2 2 i.2 : ℚ)))
    exact (Formalism.L2.NCov.maxGen_smul_one (K := ℚ) (V := (regCSD ℚ G).Forms) _).ge
  opG := fun i g => comm1 (V := (regCSD ℚ G).Forms) _ _
  blocks := ⟨le_rfl, List.cons_ne_nil _ _, fun ν hν P => by
    have hν' := List.mem_singleton.1 hν
    subst hν'
    simp [firstValA]⟩
  q_pos _ := show 0 < 2 by norm_num
  pl_inj := Subtype.val_injective
end Formalism.L2.DIV.LiftTest
