-- Prove2me | solution 1 for UnitaryProducts.PaperProof.exists_odd_resonant_width
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:21:49.739161+00:00
-- url     : https://prove2.me/submissions/43dfe970-9583-424d-aff3-0a7c930cf6f5

module
public import Definitions.hex_83.hex_e4.Def_UnitaryProducts_PaperProof_ExamplesPi
public import Definitions.hex_7b.hex_fe.Def_UnitaryProducts_PaperProof_OddResonance
public import Theorems.hex_2a.hex_84.Thm_UnitaryProducts_PaperProof_exists_odd_odd_resonant_width

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Real Set Filter
open scoped Topology
open UnitaryProducts UnitaryProducts.PaperProof
namespace UnitaryProducts.PaperProof
theorem _root_.solution {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ (ω : ℝ) (T m : ℕ), a < ω ∧ ω < b ∧ 0 < T ∧
      (T : ℝ) * ω = (2 * m + 1) * π := by
  obtain ⟨ω, T, m, hlo, hhi, hT, _, hres⟩ := exists_odd_odd_resonant_width ha hab
  exact ⟨ω, T, m, hlo, hhi, hT, hres⟩
end UnitaryProducts.PaperProof
