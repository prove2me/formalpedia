-- Prove2me | solution 1 for Formalism.L2.Pj.conj_mem_AA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:02:24.001827+00:00
-- url     : https://prove2.me/submissions/dd87ae00-aef3-404b-bece-721e1437399b

import Mathlib
import Definitions.hex_94.hex_f6.Def_Formalism_LocalToGlobal_ProjectiveLattices_HalfOneAddSqrtNegIsIntegral
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_f2.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostInt
import Theorems.hex_98.hex_e6.Thm_Formalism_L2_Pj_bB_ne
import Theorems.hex_96.hex_d9.Thm_Formalism_L2_Pj_algebraMap_gal_smul
import Theorems.hex_d4.hex_ce.Thm_Formalism_L2_Pj_conj_conj
import Theorems.hex_a1.hex_38.Thm_Formalism_L2_Pj_conj_inv_apply
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField Formalism.BasicNotions FractionalIdeal
open scoped Pointwise
attribute [local instance] Formalism.L2.Pj.instStarUnitaryHost
namespace Formalism.L2.Pj
theorem _root_.solution (D : D7) {a : D.host.E} (ha : a ∈ D.host.AAbar) : D.host.conj a ∈ D.host.AA := by
  obtain ⟨hB, hB'⟩ := bB_ne D
  unfold Host.AA Host.AA0
  unfold Host.AAbar at ha
  rw [← div_eq_mul_inv] at ha ⊢
  rw [mem_div_iff_of_ne_zero hB'] at ha
  rw [mem_div_iff_of_ne_zero hB]
  intro y hy
  obtain ⟨z, hz, rfl⟩ := (mem_coeIdeal _).1 hy
  have hz1 : D.host.conj • z ∈ D.host.conj • D.host.𝔟 := Ideal.smul_mem_pointwise_smul _ _ _ hz
  obtain ⟨w, hw, hw'⟩ := (mem_coeIdeal _).1 (ha _ ((mem_coeIdeal _).2 ⟨_, hz1, rfl⟩))
  have hw0 : D.host.conj⁻¹ • w ∈ D.host.ccE := Ideal.mem_pointwise_smul_iff_inv_smul_mem.1 hw
  refine (mem_coeIdeal _).2 ⟨D.host.conj⁻¹ • w, hw0, ?_⟩
  rw [algebraMap_gal_smul, conj_inv_apply, hw', algebraMap_gal_smul, map_mul, conj_conj]
end Formalism.L2.Pj
