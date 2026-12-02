-- Prove2me | solution 1 for UnitaryProducts.Paper.evolution_spec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:29:00.912049+00:00
-- url     : https://prove2.me/submissions/4a1e9000-001b-43e4-bf20-f449a08e6b81

module
public import Definitions.hex_73.hex_7e.Def_UnitaryProducts_Prose_UnitStepsCorrector
public import Definitions.hex_e3.hex_20.Def_UnitaryProducts_Prose_Introduction
public import Definitions.hex_78.hex_83.Def_UnitaryProducts_Paper_SpectralWindow
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Theorems.hex_a4.hex_fc.Thm_UnitaryProducts_Paper_generatedEvolution_spec
public import Theorems.hex_06.hex_80.Thm_UnitaryProducts_Paper_regulated_evolution
public import Theorems.hex_da.hex_8b.Thm_UnitaryProducts_Paper_regulated_rescale


set_option autoImplicit true
@[expose] public section
public section
open Set Real Complex Filter
open UnitaryProducts.Paper.UnitStepsProse
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Paper
theorem _root_.solution {H : ℝ → 𝕄} {T : ℝ} (hT : 0 < T)
    (hH : IsTimeDepHamiltonian H) (hr : IsRegulated H 0 1) :
    IsEvolution (fun t ↦ H (t / T)) (evolution H T) 0 T := by
  obtain ⟨U, hU, _⟩ := regulated_evolution hT
    (fun _ ht ↦ hH _ ⟨div_nonneg ht.1 hT.le, (div_le_one hT).mpr ht.2⟩)
    (regulated_rescale hT hr)
  exact generatedEvolution_spec ⟨U, hU⟩
end UnitaryProducts.Paper
