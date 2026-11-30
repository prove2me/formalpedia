-- Prove2me | solution 1 for Nikodym.Scaffold.floor_trace_mem_Icc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:16:10.554253+00:00
-- url     : https://prove2.me/submissions/2120116e-88de-408f-85a1-cf3bda9137ed

import Definitions.hex_a0.hex_e8.Def_Nikodym_Construction_Digits
import Definitions.hex_77.hex_39.Def_Nikodym_Construction_Parameters
import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers
import Theorems.hex_f0.hex_15.Thm_Nikodym_Scaffold_abs_trace_le


set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}
namespace Nikodym.Scaffold
theorem _root_.solution (h : Scaffold b σ φ K₀ K₁) {T : ℝ} {x : R}
    (hx : ∀ i, |σ i x| ≤ T) :
    ⌊trace σ x⌋ ∈ Finset.Icc (-⌊(Fintype.card ι : ℝ) * T⌋) ⌊(Fintype.card ι : ℝ) * T⌋ := by
  obtain ⟨z, hz⟩ := h.trace_int x
  have hz' : trace σ x = z := hz
  have habs := abs_trace_le σ hx
  rw [hz', abs_le] at habs
  rw [hz', Int.floor_intCast, Finset.mem_Icc]
  constructor
  · rw [neg_le]
    exact Int.le_floor.mpr (by push_cast; linarith [habs.1])
  · exact Int.le_floor.mpr habs.2
end Nikodym.Scaffold
