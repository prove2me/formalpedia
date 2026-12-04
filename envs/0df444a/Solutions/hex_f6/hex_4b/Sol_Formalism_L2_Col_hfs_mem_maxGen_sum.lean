-- Prove2me | solution 1 for Formalism.L2.Col.hfs_mem_maxGen_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:05:18.110497+00:00
-- url     : https://prove2.me/submissions/e55d7887-62a3-4a12-91d3-04d1cd796087

import Mathlib
import Definitions.hex_72.hex_ce.Def_Formalism_LocalToGlobal_Columns_HeckeInert
import Definitions.hex_66.hex_41.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_HfsAevalRestrict
import Definitions.hex_d4.hex_6a.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_HFSLin
import Theorems.hex_b6.hex_39.Thm_Formalism_L2_Col_hfs_mem_maxGen_add
import Theorems.hex_a1.hex_38.Thm_Formalism_L2_Col_hfs_mem_maxGen_smul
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
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV
open Polynomial Module.End
variable {L W : Type} [Field L] [AddCommGroup W] [Module L W]
namespace Formalism.L2.Col
theorem _root_.solution {ι : Type} (s : Finset ι) (F : ι → Module.End L W) (c χ : ι → L)
    (hc : ∀ i ∈ s, ∀ j ∈ s, Commute (F i) (F j)) {v : W} (hv : ∀ i ∈ s, v ∈ (F i).maxGenEigenspace (χ i)) :
    v ∈ (∑ i ∈ s, c i • F i).maxGenEigenspace (∑ i ∈ s, c i * χ i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, Module.End.mem_maxGenEigenspace]
    exact ⟨1, by simp⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hcs : ∀ i ∈ s, ∀ j ∈ s, Commute (F i) (F j) := fun i hi j hj =>
      hc i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)
    refine hfs_mem_maxGen_add ?_ (hfs_mem_maxGen_smul _ _ (hv a (Finset.mem_insert_self a s)))
      (ih hcs fun i hi => hv i (Finset.mem_insert_of_mem hi))
    exact Commute.smul_left (Commute.sum_right _ _ _ fun j hj =>
      (hc a (Finset.mem_insert_self a s) j (Finset.mem_insert_of_mem hj)).smul_right _) _
end Formalism.L2.Col
