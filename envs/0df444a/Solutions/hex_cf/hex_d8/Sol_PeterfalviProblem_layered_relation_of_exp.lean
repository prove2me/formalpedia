-- Prove2me | solution 1 for PeterfalviProblem.layered_relation_of_exp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:50:22.558324+00:00
-- url     : https://prove2.me/submissions/5ef72050-b13a-4764-a23f-7843b46ba6ca

import Definitions.hex_8c.hex_97.Def_PeterfalviProblem_Proof_CubeRelation
import Definitions.hex_11.hex_00.Def_PeterfalviProblem_Proof_FieldLayers
import Theorems.hex_c1.hex_57.Thm_PeterfalviProblem_conjGen_def
import Theorems.hex_41.hex_19.Thm_PeterfalviProblem_conj_layer_of_exp
import Theorems.hex_66.hex_c0.Thm_PeterfalviProblem_conj_layer_two_of_exp
import Theorems.hex_01.hex_36.Thm_PeterfalviProblem_conj_mul_pow_three_eq_one
import Theorems.hex_04.hex_a8.Thm_PeterfalviProblem_normOneMulAction_apply
import Theorems.hex_0f.hex_e9.Thm_PeterfalviProblem_pow_three_eq_conj_mul
import Theorems.hex_15.hex_ba.Thm_PeterfalviProblem_s_pow_three
attribute [local simp] PeterfalviProblem.conjGen_def
attribute [local simp] PeterfalviProblem.normOneMulAction_apply



set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
namespace PeterfalviProblem
theorem _root_.solution (data : Witness p q G) (hp : p = 3) {e : ℕ}
    (hexp : ∀ w ∈ data.U, conjGen data * w = w ^ e * conjGen data) {v : G} (hv : v ∈ data.U) :
    (conjGen data)⁻¹ * ((conjGen data)⁻¹ * ((v ^ (e * e))⁻¹ * data.s * v ^ (e * e)) *
        conjGen data) * conjGen data *
      (((conjGen data)⁻¹ * ((v ^ e)⁻¹ * data.s * v ^ e) * conjGen data) *
        (v⁻¹ * data.s * v)) = 1 := by
  have hx3 : data.s ^ 3 = 1 := s_pow_three data hp
  have hg3 : (conjGen data) ^ 3 = 1 := by
    rw [conjGen_def, ← map_pow, hx3, map_one]
  -- The layered form of `(g x)³ = 1`.
  have hlayer : (conjGen data)⁻¹ * ((conjGen data)⁻¹ * data.s * conjGen data) * conjGen data *
      (((conjGen data)⁻¹ * data.s * conjGen data) * data.s) = 1 :=
    (pow_three_eq_conj_mul hg3 data.s).symm.trans (conj_mul_pow_three_eq_one data hp)
  -- Conjugate by `v` and push the conjugation through the three layers.
  have hconj := congrArg (fun z => v⁻¹ * z * v) hlayer
  simp only [mul_one, inv_mul_cancel] at hconj
  have hdist : v⁻¹ * ((conjGen data)⁻¹ * ((conjGen data)⁻¹ * data.s * conjGen data) *
        conjGen data * (((conjGen data)⁻¹ * data.s * conjGen data) * data.s)) * v
      = (v⁻¹ * ((conjGen data)⁻¹ * ((conjGen data)⁻¹ * data.s * conjGen data) * conjGen data) * v)
        * ((v⁻¹ * ((conjGen data)⁻¹ * data.s * conjGen data) * v) * (v⁻¹ * data.s * v)) := by
    group
  rw [hdist, conj_layer_two_of_exp (hexp v hv) (hexp (v ^ e) (data.U.pow_mem hv e)) data.s,
    conj_layer_of_exp (hexp v hv) data.s] at hconj
  exact hconj
end PeterfalviProblem
