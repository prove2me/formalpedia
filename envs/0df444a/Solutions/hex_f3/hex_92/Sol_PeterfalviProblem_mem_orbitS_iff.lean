-- Prove2me | solution 1 for PeterfalviProblem.mem_orbitS_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:48:03.077517+00:00
-- url     : https://prove2.me/submissions/fda3aa03-d185-4172-bb4f-b763db102ec9

import Definitions.hex_11.hex_00.Def_PeterfalviProblem_Proof_FieldLayers
import Definitions.hex_7c.hex_af.Def_PeterfalviProblem_Proof_FrobeniusPower
import Theorems.hex_c1.hex_57.Thm_PeterfalviProblem_conjGen_def
import Theorems.hex_20.hex_ae.Thm_PeterfalviProblem_inr_inv_mul_primeLineGenerator_mul_inr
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
theorem _root_.solution (data : Witness p q G) {s : G} :
    s ∈ orbitS data ↔ ∃ u : normOneUnits p q,
      s = data.sigma (SemidirectProduct.inl (Multiplicative.ofAdd
        (((u : (GaloisField p q)ˣ) : GaloisField p q)))) := by
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [← data.sigma_U_eq_U] at hv
    obtain ⟨w, hw, rfl⟩ := hv
    obtain ⟨u, rfl⟩ := hw
    refine ⟨u⁻¹, ?_⟩
    rw [Witness.s, ← map_inv, ← map_mul, ← map_mul]
    congr 1
    rw [inr_inv_mul_primeLineGenerator_mul_inr]
    simp
  · rintro ⟨u, rfl⟩
    refine ⟨data.sigma (SemidirectProduct.inr u⁻¹), ?_, ?_⟩
    · rw [← data.sigma_U_eq_U]
      exact ⟨SemidirectProduct.inr u⁻¹, ⟨u⁻¹, rfl⟩, rfl⟩
    · rw [Witness.s, ← map_inv, ← map_mul, ← map_mul]
      congr 1
      rw [inr_inv_mul_primeLineGenerator_mul_inr]
      simp
end PeterfalviProblem
