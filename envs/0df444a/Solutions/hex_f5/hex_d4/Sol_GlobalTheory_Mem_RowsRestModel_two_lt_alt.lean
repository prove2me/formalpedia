-- Prove2me | solution 1 for GlobalTheory.Mem.RowsRestModel.two_lt_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T08:09:47.917404+00:00
-- url     : https://prove2.me/submissions/a90f7f7b-5887-4480-b8b2-0f65cfe7c59c

import Mathlib
import Definitions.hex_89.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RowsRestWordColumnUnitBaseTuple
import Definitions.hex_89.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMemberFormsNonempty
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_13.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ModelLamPDef
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_a1.hex_5f.Thm_Formalism_HC_HostRaw_two_mem_small
import Theorems.hex_4e.hex_f1.Thm_GlobalTheory_Mem_Pre_T_prime
import Theorems.hex_81.hex_ca.Thm_GlobalTheory_Mem_Pre_level_split


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.RowsRestModel
open Formalism.BasicNotions NumberField
variable {B : Base}
namespace GlobalTheory.Mem.RowsRestModel
theorem _root_.solution (B : Pre) (u : B.Word) : 2 < B.T u := by
  have h := B.level_split _ (B.T_level u)
  unfold Formalism.BasicNotions.Host.cls primeClass at h
  have h2 : B.T u ≠ 2 := by
    intro h2
    rw [if_pos (show B.T u ∈ B.host.small from h2 ▸ B.host.two_mem_small)] at h
    cases h
  have := (B.T_prime u).two_le
  omega
end GlobalTheory.Mem.RowsRestModel
