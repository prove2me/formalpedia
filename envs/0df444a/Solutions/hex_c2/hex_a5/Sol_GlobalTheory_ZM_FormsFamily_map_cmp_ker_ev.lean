-- Prove2me | solution 1 for GlobalTheory.ZM.FormsFamily.map_cmp_ker_ev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T07:40:07.023194+00:00
-- url     : https://prove2.me/submissions/0a8c655c-c992-4e00-a0da-eb00debaa46d

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_a7.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProjectiveCokerOfIsLocallyConstantFinrankRange
import Definitions.hex_de.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EvalEqZeroOfMemVanIdeal
import Theorems.hex_57.hex_73.Thm_GlobalTheory_ZM_FormsFamily_cmp_tmul
import Theorems.hex_2f.hex_1e.Thm_GlobalTheory_ZM_FormsFamily_range_cmp
import Theorems.hex_b8.hex_5f.Thm_GlobalTheory_ZM_FormsFamily_ev_apply
import Theorems.hex_be.hex_a0.Thm_GlobalTheory_ZM_FormsFamily_eval_eq_zero_of_mem_vanIdeal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Module
open Function (Injective)
open scoped TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.ZM GlobalTheory.ZM.FormsFamily
variable {R σ Hh : Type} [CommRing R]
namespace GlobalTheory.ZM.FormsFamily
theorem _root_.solution [Finite Hh] (B : Type) [CommRing B] [Algebra R B] (d : ℕ) (p : Hh → σ → R) :
    (LinearMap.ker ((ev d p).baseChange B)).map (cmp B d) =
      homogeneousSubmodule σ B d ⊓ (vanIdeal d fun h i => algebraMap R B (p h i)).restrictScalars B := by
  classical
  letI := Fintype.ofFinite Hh
  have key : ∀ z h, TensorProduct.piScalarRight R B B Hh ((ev d p).baseChange B z) h =
      eval (fun i => algebraMap R B (p h i)) (cmp B d z) := by
    intro z h
    induction z with
    | zero => simp
    | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
    | tmul b F =>
      rw [cmp_tmul, smul_eval, LinearMap.baseChange_tmul, TensorProduct.piScalarRight_apply,
        TensorProduct.piScalarRightHom_tmul]
      beta_reduce
      rw [ev_apply, Algebra.smul_def, mul_comm, eval_map]
      congr 1
      rw [← eval₂_id, eval₂_comp_left, RingHom.comp_id]
      rfl
  ext F
  constructor
  · rintro ⟨z, hz, rfl⟩
    have h1 : cmp B d z ∈ homogeneousSubmodule σ B d := range_cmp (R := R) B d ▸ LinearMap.mem_range_self _ z
    refine ⟨h1, Ideal.subset_span ⟨h1, fun h => ?_⟩⟩
    rw [← key, LinearMap.mem_ker.1 hz]
    simp
  · rintro ⟨h1, h2⟩
    rw [← range_cmp (R := R) B d] at h1
    obtain ⟨z, rfl⟩ := h1
    refine ⟨z, ?_, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, ← (TensorProduct.piScalarRight R B B Hh).map_eq_zero_iff]
    ext h
    rw [key]
    exact eval_eq_zero_of_mem_vanIdeal h2 h
end GlobalTheory.ZM.FormsFamily
