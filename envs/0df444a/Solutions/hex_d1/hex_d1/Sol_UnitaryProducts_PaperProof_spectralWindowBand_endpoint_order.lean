-- Prove2me | solution 1 for UnitaryProducts.PaperProof.spectralWindowBand_endpoint_order
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:42:26.510089+00:00
-- url     : https://prove2.me/submissions/b3f731f9-96c4-435e-8d74-cb92c01b5f8f

module
public import Definitions.hex_78.hex_83.Def_UnitaryProducts_Paper_SpectralWindow
public import Definitions.hex_fc.hex_d3.Def_UnitaryProducts_Paper_FineStepBounds
public import Definitions.hex_29.hex_4d.Def_UnitaryProducts_PaperProof_WalkBandGap
public import Theorems.hex_13.hex_05.Thm_UnitaryProducts_Paper_norm_of_mem_spectrum
public import Theorems.hex_24.hex_31.Thm_UnitaryProducts_Paper_phase_of_unit


set_option autoImplicit true
@[expose] public section
public section
open Complex Real Set
open UnitaryProducts UnitaryProducts.Paper
open scoped Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution {U : 𝕄} {a b : ℝ}
    (hband : spectralWindowBand true U a b) : a < b ∧ b < a + 2 * π := by
  obtain ⟨z, _, x, hx, _⟩ := hband.2.1
  have hab : a < b := hx.1.trans hx.2
  obtain ⟨z, hzs, hzout⟩ := hband.2.2.1
  obtain ⟨y, hy, hey⟩ := phase_of_unit (norm_of_mem_spectrum hband.1 hzs) a
  have hys : Complex.exp (-I * (y : ℂ)) ∈ spectrum ℂ U := by
    rw [← hey]
    exact hzs
  have hay : a < y := by
    apply lt_of_le_of_ne hy.1
    intro he
    exact hband.2.2.2.1 (he ▸ hys)
  have hby : b ≤ y := by
    apply le_of_not_gt
    intro hyb
    exact hzout ⟨y, ⟨hay, hyb⟩, hey.symm⟩
  exact ⟨hab, hby.trans_lt hy.2⟩
end UnitaryProducts.PaperProof
