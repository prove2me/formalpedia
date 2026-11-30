-- Prove2me | solution 1 for PeterfalviProblem.false_of_mem_commSubgroup_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:57:57.912704+00:00
-- url     : https://prove2.me/submissions/8881058f-56d0-4721-8efe-28d4bf2bbed4

import Definitions.hex_1f.hex_95.Def_PeterfalviProblem_Algebra_InverseClosedSubgroup
import Definitions.hex_11.hex_00.Def_PeterfalviProblem_Proof_FieldLayers
import Definitions.hex_a8.hex_fa.Def_PeterfalviProblem_Proof_CommutingSubgroup
import Theorems.hex_d5.hex_75.Thm_PeterfalviProblem_inv_mem_commSubgroup
import Theorems.hex_bb.hex_ea.Thm_PeterfalviProblem_InverseClosed_pow_four_eq_one_or_forall_mem
import Theorems.hex_0c.hex_f7.Thm_PeterfalviProblem_Paley_not_isSquare_neg_one
import Theorems.hex_c1.hex_57.Thm_PeterfalviProblem_conjGen_def
import Theorems.hex_18.hex_d6.Thm_PeterfalviProblem_layerFieldHom_apply
import Theorems.hex_04.hex_a8.Thm_PeterfalviProblem_normOneMulAction_apply
import Theorems.hex_9b.hex_38.Thm_PeterfalviProblem_normOneVal_inv
import Theorems.hex_a7.hex_0f.Thm_PeterfalviProblem_normOneVal_mul
import Theorems.hex_3e.hex_a6.Thm_PeterfalviProblem_normOneVal_pow
import Theorems.hex_04.hex_a7.Thm_PeterfalviProblem_not_commute_conj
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
theorem _root_.solution (data : Witness p q G) (hp : p = 3)
    (hqprime : q.Prime) (hqodd : Odd q) {e : ℕ} (he : Odd e)
    (hcube : ∀ z : GaloisField p q, z ^ (e * e * e) = z)
    (hexp : ∀ w ∈ data.U, conjGen data * w = w ^ e * conjGen data)
    {s : GaloisField p q} (hs : s ∈ commSubgroup data e) (hs0 : s ≠ 0) : False := by
  classical
  have hq0 : q ≠ 0 := hqprime.ne_zero
  subst hp
  let : Fintype (GaloisField 3 q) := Fintype.ofFinite _
  have : CharP (GaloisField 3 q) 3 := by
    rw [← Algebra.charP_iff (ZMod 3) (GaloisField 3 q) 3]
    exact ZMod.charP 3
  have hcard : Fintype.card (GaloisField 3 q) = 3 ^ q := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 3 q hq0
  have hchar2 : ringChar (GaloisField 3 q) ≠ 2 := by
    rw [ringChar.eq (GaloisField 3 q) 3]
    norm_num
  have h4card : Fintype.card (GaloisField 3 q) % 4 = 3 := by
    rw [hcard]
    have hq2 : q % 2 = 1 := Nat.odd_iff.mp hqodd
    have hk : q = 2 * (q / 2) + 1 := by omega
    rw [hk, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
    norm_num
  have hinvW : ∀ w ∈ commSubgroup data e, w⁻¹ ∈ commSubgroup data e := fun w hw =>
    inv_mem_commSubgroup data rfl hq0 hqodd he hcube hexp hw
  -- reduce both branches of the dichotomy to `1 ∈ commSubgroup`
  have hone : (1 : GaloisField 3 q) ∈ commSubgroup data e := by
    rcases InverseClosed.pow_four_eq_one_or_forall_mem (commSubgroup data e) hinvW rfl hqprime
        hcard hs hs0 with hfour | hall
    · have hnegsq : ¬ IsSquare (-1 : GaloisField 3 q) := Paley.not_isSquare_neg_one hchar2 h4card
      have hsq : s ^ 2 = 1 := by
        have hfac : (s ^ 2 - 1) * (s ^ 2 + 1) = 0 := by linear_combination hfour
        rcases mul_eq_zero.mp hfac with h | h
        · linear_combination h
        · exact absurd ⟨s, by linear_combination -h⟩ hnegsq
      have hfac : (s - 1) * (s + 1) = 0 := by linear_combination hsq
      rcases mul_eq_zero.mp hfac with h | h
      · have hs1 : s = 1 := by linear_combination h
        rwa [hs1] at hs
      · have hs1 : s = -1 := by linear_combination h
        have hneg := (commSubgroup data e).neg_mem hs
        rwa [hs1, neg_neg] at hneg
    · exact hall 1
  -- at `t = 1`, `1 ∈ commSubgroup` says that `x` commutes with `g⁻¹ x g`
  have hcomm := hone 1
  rw [one_pow, mul_one] at hcomm
  refine not_commute_conj data rfl ?_
  have ha1 : layerFieldHom data 0 (Multiplicative.ofAdd (1 : GaloisField 3 q)) = data.s := by
    simp only [layerFieldHom_apply, pow_zero, inv_one, one_mul, mul_one]
    rfl
  have hb1 : layerFieldHom data 1 (Multiplicative.ofAdd (1 : GaloisField 3 q))
      = (MulAut.conj data.y data.s)⁻¹ * data.s * MulAut.conj data.y data.s := by
    simp only [layerFieldHom_apply, pow_one, conjGen_def]
    rfl
  rwa [ha1, hb1] at hcomm
end PeterfalviProblem
