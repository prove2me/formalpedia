-- Prove2me | solution 1 for GlobalTheory.LoopV.Cell.stab_cell
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T03:21:36.321794+00:00
-- url     : https://prove2.me/submissions/4df944a4-779a-4860-8285-745747c8e4d9

import Mathlib
import Definitions.hex_cb.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OfRoots
import Definitions.hex_a2.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramUnipotentStabilizerBruhatCellConjRoot
import Theorems.hex_7f.hex_8f.Thm_GlobalTheory_LoopV_Cell_ptMat_monomial
import Theorems.hex_6b.hex_87.Thm_GlobalTheory_LoopV_Cell_mono_roots
import Theorems.hex_9a.hex_33.Thm_GlobalTheory_LoopV_Cell_isUpUni_iff_sub
import Theorems.hex_7a.hex_ba.Thm_GlobalTheory_LoopV_Cell_conj_sub_one
import Theorems.hex_cb.hex_f6.Thm_GlobalTheory_LoopV_Cell_mem_stabU_iff_sub
import Theorems.hex_bb.hex_44.Thm_GlobalTheory_LoopV_Cell_up_det
import Theorems.hex_46.hex_03.Thm_GlobalTheory_LoopV_Cell_lo_det
import Theorems.hex_f2.hex_22.Thm_GlobalTheory_LoopV_Cell_ptMat_det
import Theorems.hex_2f.hex_3f.Thm_GlobalTheory_LoopV_Cell_mem_lieU_cell
import Theorems.hex_b2.hex_6d.Thm_GlobalTheory_LoopV_Cell_mem_lieU_ptMat
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.MainNotions.S GlobalTheory.LoopV
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.LoopV GlobalTheory.LoopV.Cell
variable {K : Type} [Field K] {N : ℕ}
namespace GlobalTheory.LoopV.Cell
theorem _root_.solution : ∀ (K : Type) [Field K] (N : ℕ) (L U : Matrix (Fin N) (Fin N) K) (p : Point K N), IsLoUni L → IsUpUni U → (∀ a, a ∈ stabU (L * ptMat p * U) ↔ U * a * U⁻¹ ∈ stabU (ptMat p)) ∧ (∀ x, x ∈ lieU (L * ptMat p * U) ↔ U * x * U⁻¹ ∈ lieU (ptMat p)) ∧ (∀ a, a ∈ stabU (ptMat p) ↔ IsUpUni a ∧ ∀ i j, i < j → (i, j) ∉ roots (ptMat p) → a i j = 0) ∧ (∀ x, x ∈ lieU (ptMat p) ↔ ∀ i j, (i, j) ∉ roots (ptMat p) → x i j = 0) := by
  intro K _ N L U p hL hU
  have hw := ptMat_det p
  have dU := up_det hU
  have hZ : IsUnit (L * ptMat p * U).det := by
    rw [Matrix.det_mul, Matrix.det_mul]
    exact ((lo_det hL).mul hw).mul dU
  obtain ⟨σ, d, hd, hm⟩ := ptMat_monomial p
  have hroot : ∀ i j, (i, j) ∈ roots (ptMat p) → i < j := fun i j hr => ((mono_roots hd hm i j).1 hr).1
  refine ⟨fun a => ?_, fun x => mem_lieU_cell hL hU hw x, fun a => ?_, fun x => mem_lieU_ptMat p x⟩
  · rw [mem_stabU_iff_sub hZ, mem_lieU_cell hL hU hw, mem_stabU_iff_sub hw, conj_sub_one dU]
  · rw [mem_stabU_iff_sub hw, mem_lieU_ptMat, isUpUni_iff_sub]
    constructor
    · intro h
      refine ⟨fun i j hji => h i j fun hr => absurd (hroot i j hr) (not_lt.2 hji), fun i j hij hr => ?_⟩
      have := h i j hr
      rwa [Matrix.sub_apply, Matrix.one_apply, if_neg hij.ne, sub_zero] at this
    · rintro ⟨hu, hr⟩ i j hn
      rcases lt_or_ge i j with hij | hji
      · rw [Matrix.sub_apply, Matrix.one_apply, if_neg hij.ne, sub_zero]
        exact hr i j hij hn
      · exact hu i j hji
end GlobalTheory.LoopV.Cell
