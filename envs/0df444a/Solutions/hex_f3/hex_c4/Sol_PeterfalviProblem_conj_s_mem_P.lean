-- Prove2me | solution 1 for PeterfalviProblem.conj_s_mem_P
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:48:18.967027+00:00
-- url     : https://prove2.me/submissions/6bfafbb3-3e5b-43c9-a203-0fc701039d2a

import Definitions.hex_11.hex_00.Def_PeterfalviProblem_Proof_FieldLayers
import Definitions.hex_7c.hex_af.Def_PeterfalviProblem_Proof_FrobeniusPower
import Theorems.hex_20.hex_ae.Thm_PeterfalviProblem_inr_inv_mul_primeLineGenerator_mul_inr


set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
namespace PeterfalviProblem
theorem _root_.solution (data : Witness p q G) {v : G} (hv : v ∈ data.U) :
    v⁻¹ * data.s * v ∈ data.P := by
  rw [← data.sigma_U_eq_U] at hv
  obtain ⟨w, ⟨u, rfl⟩, rfl⟩ := hv
  rw [← data.sigma_P_eq_P, Witness.s, ← map_inv, ← map_mul, ← map_mul,
    inr_inv_mul_primeLineGenerator_mul_inr]
  exact ⟨_, ⟨_, rfl⟩, rfl⟩
end PeterfalviProblem
