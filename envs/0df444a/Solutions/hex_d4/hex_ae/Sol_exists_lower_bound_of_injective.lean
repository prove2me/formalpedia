-- Prove2me | solution 1 for exists_lower_bound_of_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:18:41.795129+00:00
-- url     : https://prove2.me/submissions/4c2c7231-0f02-4b12-8aef-a0e8775ae88a

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_ca.hex_6e.Thm_exists_gap_of_isCompactOperator

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Module Set Metric Filter Topology Complex MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
omit [CompleteSpace E]
theorem _root_.solution {U₀ : E →L[ℂ] E}
    (hC : IsCompactOperator ((U₀ - 1 : E →L[ℂ] E) : E → E)) {θ : ℝ} (hθ : exp (θ * I) ≠ 1)
    (hinj : ∀ x, U₀ x = exp (θ * I) • x → x = 0) :
    ∃ g > 0, ∀ x, g * ‖x‖ ≤ ‖(U₀ - exp (θ * I) • 1) x‖ := by
  obtain ⟨η, hη, g, hg, hgap⟩ := exists_gap_of_isCompactOperator hC hθ ⊥
    (fun v hv => by
      rw [Submodule.mem_bot]
      refine hinj v ?_
      simpa [sub_eq_zero] using hv)
  refine ⟨g, hg, fun x => ?_⟩
  simpa using hgap 0 (by simpa using hη.le) x (by simp)
