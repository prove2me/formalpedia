-- Prove2me | solution 1 for CCS.resid_empty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T20:56:23.807029+00:00
-- url     : https://prove2.me/submissions/0c108846-7e71-4183-9a9e-d7ba0c88e98b

import Definitions.hex_97.hex_67.Def_EventStructures_LTS_Basic
import Definitions.hex_b1.hex_cd.Def_EventStructures_CCS_Semantics
import Definitions.hex_c1.hex_8d.Def_EventStructures_CCS_Bisimulation
import Theorems.hex_0b.hex_dd.Thm_CCS_resid_nil
import Theorems.hex_d1.hex_b7.Thm_CCS_resid_pre_neg
import Theorems.hex_bc.hex_32.Thm_CCS_resid_sum_none
import Theorems.hex_7f.hex_57.Thm_CCS_resid_par
import Theorems.hex_94.hex_54.Thm_CCS_resid_res
import Theorems.hex_be.hex_9b.Thm_CCS_Action_strip_map
import Theorems.hex_62.hex_30.Thm_CCS_Label_co_co
import Theorems.hex_7d.hex_43.Thm_CCS_Label_strip_map
import Theorems.hex_7c.hex_09.Thm_GES_toFamily_Config
import Theorems.hex_df.hex_a2.Thm_GES_toFamily_Event
import Theorems.hex_53.hex_e0.Thm_PES_enables_iff
import Theorems.hex_df.hex_02.Thm_PES_toFamily_Config
import Theorems.hex_3c.hex_fd.Thm_PES_toFamily_Event
import Theorems.hex_3e.hex_fd.Thm_SES_toFamily_Config
attribute [local simp] CCS.Action.strip_map
attribute [local simp] CCS.Label.co_co
attribute [local simp] CCS.Label.strip_map
attribute [local simp] GES.toFamily_Config
attribute [local simp] GES.toFamily_Event
attribute [local simp] PES.enables_iff
attribute [local simp] PES.toFamily_Config
attribute [local simp] PES.toFamily_Event
attribute [local simp] SES.toFamily_Config


attribute [local simp] CCS.resid_nil

set_option autoImplicit true
open CCS ConfFamily
open CCS
universe u
variable {Name : Type u}
namespace CCS
theorem _root_.solution : ∀ {Name : Type u} (P : Process Name), resid P ∅ = P
  | _, .nil => rfl
  | _, .pre α P => resid_pre_neg (by simp)
  | _, .sum P Q => resid_sum_none (by simp) (by simp)
  | _, .par P Q => by
      rw [resid_par]
      have hL : projL (∅ : Set (semantics (.par P Q)).Event) = ∅ := by
        ext e; constructor
        · rintro ⟨u, hu, -⟩; exact hu
        · exact fun h => h.elim
      have hR : projR (∅ : Set (semantics (.par P Q)).Event) = ∅ := by
        ext f; constructor
        · rintro ⟨u, hu, -⟩; exact hu
        · exact fun h => h.elim
      rw [hL, hR, solution P, solution Q]
  | _, .res P => by
      rw [resid_res]
      have h : unres (∅ : Set (semantics (.res P)).Event) = ∅ := by
        ext y; constructor
        · rintro ⟨h, hm⟩; exact hm
        · exact fun h => h.elim
      rw [h, solution P]
end CCS
