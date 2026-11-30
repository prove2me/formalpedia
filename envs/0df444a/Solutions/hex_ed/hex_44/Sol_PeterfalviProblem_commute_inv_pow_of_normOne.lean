-- Prove2me | solution 1 for PeterfalviProblem.commute_inv_pow_of_normOne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:52:37.9683+00:00
-- url     : https://prove2.me/submissions/ba7d56c8-d424-4cb6-ba75-e26a028dd731

import Definitions.hex_1f.hex_95.Def_PeterfalviProblem_Algebra_InverseClosedSubgroup
import Definitions.hex_11.hex_00.Def_PeterfalviProblem_Proof_FieldLayers
import Definitions.hex_a8.hex_fa.Def_PeterfalviProblem_Proof_CommutingSubgroup
import Theorems.hex_2e.hex_56.Thm_PeterfalviProblem_commute_two_zero_of_mem
import Theorems.hex_c1.hex_57.Thm_PeterfalviProblem_conjGen_def
import Theorems.hex_18.hex_d6.Thm_PeterfalviProblem_layerFieldHom_apply
import Theorems.hex_a6.hex_77.Thm_PeterfalviProblem_layerFieldHom_two_eq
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


section
namespace PeterfalviProblem
section FixedPoint
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
private theorem commute_of_mul_left {H : Type*} [Group H] {x y z : H} (hxy : Commute (x * y) z)
    (hx : Commute x z) : Commute y z := by
  have h := hx.inv_left.mul_left hxy
  rwa [inv_mul_cancel_left] at h
private theorem commute_zero_zero (data : Witness p q G)
    (x y : Multiplicative (GaloisField p q)) :
    Commute (layerFieldHom data 0 x) (layerFieldHom data 0 y) :=
  (Commute.all x y).map _
end FixedPoint
end PeterfalviProblem
end

set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
namespace PeterfalviProblem
theorem _root_.solution (data : Witness p q G) (hp : p = 3) {e : ℕ}
    (hexp : ∀ w ∈ data.U, conjGen data * w = w ^ e * conjGen data)
    {s : GaloisField p q} (hs : s ∈ commSubgroup data e) (u : normOneUnits p q) :
    Commute (layerFieldHom data 0 (Multiplicative.ofAdd (s * normOneVal u ^ e)))
      (layerFieldHom data 1 (Multiplicative.ofAdd (normOneVal u ^ (e * e)))) := by
  have h2 := commute_two_zero_of_mem data hp hs (normOneVal u)
  rw [layerFieldHom_two_eq data hp hexp u] at h2
  simp only [normOneVal_pow] at h2
  have hcancel := commute_of_mul_left h2 (commute_zero_zero data _ _).inv_left
  have hfinal : Commute (layerFieldHom data 1
      (Multiplicative.ofAdd (normOneVal u ^ (e * e))))
      (layerFieldHom data 0 (Multiplicative.ofAdd (s * normOneVal u ^ e))) := by
    simpa using hcancel.inv_left
  exact hfinal.symm
end PeterfalviProblem
