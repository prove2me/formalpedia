-- Prove2me | solution 1 for GlobalTheory.T.heisenberg_coords_formula
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:53:55.032741+00:00
-- url     : https://prove2.me/submissions/f5bf23b4-5e78-4ce9-8b94-7c4c8188e689

import Mathlib
import Definitions.hex_da.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergCoordsFormula
import Mathlib
import Definitions.hex_cf.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisZero
import Definitions.hex_cf.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergCoordsFormulaStatement
import Theorems.hex_d9.hex_91.Thm_GlobalTheory_QhtUnip_heis_rel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.QhtUnip
set_option maxHeartbeats 1000000
theorem solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), (∀ e, σ (σ e) = e) → ∀ (B : Base F E) {m : ℕ} (W : Spc F E (m + 2)) (r s : ℕ), W.IsSkew σ B r s →
    ∀ (W₁ : Spc F E m) (H : Plane E (m + 2) m) (i₀ i₁ : ℕ), H.IsAdapted σ B W W₁ i₀ i₁ → ∀ (g : UA σ W.J) (a w : Fin m → AE F E) (α : AE F E), crd H g = Heisenberg₂ a w α →
      (∀ k, a k = -∑ j, inclR (F := F) (AF F) (W₁.J k j) * cA σ (w j)) ∧
      cA σ (2 * α + ∑ j, ∑ k, w j * inclR (F := F) (AF F) (W₁.J j k) * cA σ (w k)) =
        2 * α + ∑ j, ∑ k, w j * inclR (F := F) (AF F) (W₁.J j k) * cA σ (w k) := by
  first | exact @GlobalTheory.QhtUnip.heis_rel | exact GlobalTheory.QhtUnip.heis_rel | (intros; apply GlobalTheory.QhtUnip.heis_rel <;> assumption)
