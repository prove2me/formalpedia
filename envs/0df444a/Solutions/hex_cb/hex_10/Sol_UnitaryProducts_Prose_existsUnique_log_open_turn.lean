-- Prove2me | solution 1 for UnitaryProducts.Prose.existsUnique_log_open_turn
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:38:57.848198+00:00
-- url     : https://prove2.me/submissions/db062479-2bad-437d-a4e6-d1a3e9e7c72f

module
public import Mathlib.Algebra.Order.Round
public import Definitions.hex_fc.hex_eb.Def_UnitaryProducts_Comparison_OneSize
public import Definitions.hex_42.hex_c6.Def_UnitaryProducts_Spectral_CircularBands
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks
public import Theorems.hex_dc.hex_2b.Thm_UnitaryProducts_Prose_eigenvalues_mem_open_turn_of_norm
public import Theorems.hex_dd.hex_80.Thm_UnitaryProducts_Prose_eq_of_evol_eq_open_turn
public import Theorems.hex_b6.hex_3c.Thm_UnitaryProducts_continuous_log_of_cut


set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter MeasureTheory UnitaryProducts.Corrector
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Prose
theorem _root_.solution (W : unitary 𝕄) (α : ℝ)
    (hcut : Complex.exp (-I * (α : ℂ)) ∉ spectrum ℂ (W : 𝕄)) :
    ∃! H : 𝕄, ∃ hH : H.IsHermitian,
      (∀ i, hH.eigenvalues i ∈ Ioo α (α + 2 * π)) ∧ evol H 1 = (W : 𝕄) := by
  obtain ⟨G, _, hG, hlog⟩ := continuous_log_of_cut (fun _ : Unit ↦ W) (fun _ ↦ α)
    continuous_const continuous_const (fun _ ↦ hcut)
  refine ⟨G (), ⟨hG (), eigenvalues_mem_open_turn_of_norm (hG ()) (hlog ()).2,
    (hlog ()).1⟩, ?_⟩
  rintro K ⟨hK, hev, he⟩
  exact eq_of_evol_eq_open_turn hK (hG ()) hev
    (eigenvalues_mem_open_turn_of_norm (hG ()) (hlog ()).2) (he.trans (hlog ()).1.symm)
end UnitaryProducts.Prose
