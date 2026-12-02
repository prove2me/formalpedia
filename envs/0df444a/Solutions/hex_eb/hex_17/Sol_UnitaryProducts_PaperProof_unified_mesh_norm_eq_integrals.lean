-- Prove2me | solution 1 for UnitaryProducts.PaperProof.unified_mesh_norm_eq_integrals
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:19:45.194172+00:00
-- url     : https://prove2.me/submissions/ead5950a-3bd3-48ed-b9eb-e06874decf3c

module
public import Mathlib
public import Definitions.hex_95.hex_20.Def_UnitaryProducts_PaperProof_TightFTC
public import Theorems.hex_c1.hex_21.Thm_UnitaryProducts_PaperProof_unified_finite_integral_chain

set_option autoImplicit true
@[expose] public section
public section
open Set MeasureTheory Real
open scoped Topology BigOperators
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
local notation "J" => Icc (0 : ℝ) 1
namespace UnitaryProducts.PaperProof
theorem _root_.solution {F : ℝ → E}
    (hF : ContDiffOn ℝ 1 F J) {T : ℕ} (hT : 0 < T) :
    (∑ j ∈ Finset.range T, ‖F (((j : ℝ) + 1) / T) - F (j / T)‖) =
      ∑ j ∈ Finset.range T,
        ‖∫ s in (j : ℝ) / T..((j : ℝ) + 1) / T, derivWithin F J s‖ := by
  have htr : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
  have hmem (j : ℕ) (hj : j ≤ T) : (j : ℝ) / T ∈ J :=
    ⟨by positivity, (div_le_one htr).mpr (by exact_mod_cast hj)⟩
  have hchain := unified_finite_integral_chain T (fun _ ↦ F)
    (fun j ↦ (j : ℝ) / T) (fun j ↦ ((j + 1 : ℕ) : ℝ) / T)
    (fun _ _ ↦ hF) (fun j hj ↦ hmem j hj.le) (fun j hj ↦ hmem (j + 1) hj)
    (fun j _ ↦ div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j) htr.le)
  simpa only [Nat.cast_add, Nat.cast_one] using hchain.1
end UnitaryProducts.PaperProof
