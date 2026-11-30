-- Prove2me | solution 1 for PeterfalviProblem.inv_mem_commSubgroup
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:54:11.745812+00:00
-- url     : https://prove2.me/submissions/3dcb6dc5-0584-4567-bb44-c66ef4da624c

import Definitions.hex_1f.hex_95.Def_PeterfalviProblem_Algebra_InverseClosedSubgroup
import Definitions.hex_11.hex_00.Def_PeterfalviProblem_Proof_FieldLayers
import Definitions.hex_a8.hex_fa.Def_PeterfalviProblem_Proof_CommutingSubgroup
import Theorems.hex_46.hex_c4.Thm_PeterfalviProblem_mem_commSubgroup_inv_pow
import Theorems.hex_c1.hex_57.Thm_PeterfalviProblem_conjGen_def
import Theorems.hex_18.hex_d6.Thm_PeterfalviProblem_layerFieldHom_apply
import Theorems.hex_04.hex_a8.Thm_PeterfalviProblem_normOneMulAction_apply
import Theorems.hex_9b.hex_38.Thm_PeterfalviProblem_normOneVal_inv
import Theorems.hex_a7.hex_0f.Thm_PeterfalviProblem_normOneVal_mul
import Theorems.hex_3e.hex_a6.Thm_PeterfalviProblem_normOneVal_pow
attribute [local simp] PeterfalviProblem.conjGen_def
attribute [local simp] PeterfalviProblem.layerFieldHom_apply
attribute [local simp] PeterfalviProblem.normOneMulAction_apply
attribute [local simp] PeterfalviProblem.normOneVal_inv
attribute [local simp] PeterfalviProblem.normOneVal_mul
attribute [local simp] PeterfalviProblem.normOneVal_pow



set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
namespace PeterfalviProblem
theorem _root_.solution (data : Witness p q G) (hp : p = 3) (hq : q ≠ 0)
    (hqodd : Odd q) {e : ℕ} (he : Odd e)
    (hcube : ∀ z : GaloisField p q, z ^ (e * e * e) = z)
    (hexp : ∀ w ∈ data.U, conjGen data * w = w ^ e * conjGen data)
    {s : GaloisField p q} (hs : s ∈ commSubgroup data e) : s⁻¹ ∈ commSubgroup data e := by
  rcases eq_or_ne s 0 with rfl | hs0
  · simp
  have h1 := mem_commSubgroup_inv_pow data hp hq hqodd he hexp hs hs0
  have h1ne : (s ^ e)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ hs0)
  have h2 := mem_commSubgroup_inv_pow data hp hq hqodd he hexp h1 h1ne
  have hx2 : (((s ^ e)⁻¹) ^ e)⁻¹ = s ^ (e * e) := by
    rw [inv_pow, inv_inv, ← pow_mul]
  rw [hx2] at h2
  have h2ne : s ^ (e * e) ≠ 0 := pow_ne_zero _ hs0
  have h3 := mem_commSubgroup_inv_pow data hp hq hqodd he hexp h2 h2ne
  have hx3 : ((s ^ (e * e)) ^ e)⁻¹ = s⁻¹ := by
    rw [← pow_mul, hcube]
  rwa [hx3] at h3
end PeterfalviProblem
