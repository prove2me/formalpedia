-- Prove2me | solution 1 for UnitaryProducts.Prose.exists_unitProduct_of_unitaries
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:45:35.947156+00:00
-- url     : https://prove2.me/submissions/abe0ad0d-655f-465b-9f50-d7297c35eb2d

module
public import Definitions.hex_82.hex_fc.Def_UnitaryProducts_PaperProof_UniformConstants
public import Definitions.hex_b5.hex_51.Def_UnitaryProducts_Evolution_RoundedClockEvolution
public import Definitions.hex_76.hex_94.Def_UnitaryProducts_Prose_UnitaryFactors
public import Theorems.hex_73.hex_69.Thm_UnitaryProducts_Paper_unitary_product_evolution
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Real Set Filter
open UnitaryProducts.Paper UnitaryProducts.PaperProof
open scoped Topology Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Prose
namespace UnitaryProducts.Prose
theorem _root_.solution {d T : ℕ} (hT : 0 < T)
    (U : ℕ → Matrix (Fin d) (Fin d) ℂ) (hU : ∀ j < T, star (U j) * U j = 1) :
    ∃ H : ℝ → Matrix (Fin d) (Fin d) ℂ,
      (∀ s, (H s).IsHermitian) ∧
      (∀ j < T, evol (H (j / T)) 1 = U j) ∧
      (unitProduct H T).1 = ((List.range T).map U).reverse.prod := by
  obtain ⟨A, hA, hAU, hprod⟩ := unitary_product_evolution T U hU
  let H := fun s : ℝ ↦ A ⌊s * T⌋₊
  have hT0 : (T : ℝ) ≠ 0 := (Nat.cast_pos.mpr hT).ne'
  have hs (j : ℕ) : H (j / T) = A j := by
    dsimp only [H]
    rw [div_mul_cancel₀ _ hT0, Nat.floor_natCast]
  refine ⟨H, fun s ↦ hA _, fun j hj ↦ ?_, ?_⟩
  · rw [hs]
    exact hAU j hj
  · simpa only [unitProduct, hs] using hprod
end UnitaryProducts.Prose
