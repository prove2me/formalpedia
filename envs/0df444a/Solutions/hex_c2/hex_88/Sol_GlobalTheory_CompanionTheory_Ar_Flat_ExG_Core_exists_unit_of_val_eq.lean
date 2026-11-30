-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.ExG.Core.exists_unit_of_val_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:38:50.309505+00:00
-- url     : https://prove2.me/submissions/9099f9e5-02f9-4a2e-ad79-9a1373307304

import Mathlib
import Definitions.hex_66.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_EigCoordApply
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrAlphaDeterminantOrder
import Definitions.hex_c7.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ValuationLatticeMatrixReduction

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped NNReal
open NumberField GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.ExG
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.ExG GlobalTheory.CompanionTheory.Ar.Flat.ExG.Core
namespace GlobalTheory.CompanionTheory.Ar.Flat.ExG.Core
theorem _root_.solution {C : Type} [Field C] {w : Valuation C ℝ≥0} {x y : C} (hy : y ≠ 0)
    (h : w x = w y) : ∃ ε : (w.valuationSubring)ˣ, x = (ε : w.valuationSubring) * y := by
  have hwy : w y ≠ 0 := (w.ne_zero_iff).2 hy
  have hx : x ≠ 0 := (w.ne_zero_iff).1 (h ▸ hwy)
  have ht : x / y ≠ 0 := div_ne_zero hx hy
  have h1 : w (x / y) = 1 := by rw [map_div₀, h, div_self hwy]
  have h2 : w (x / y)⁻¹ = 1 := by rw [map_inv₀, h1, inv_one]
  refine ⟨⟨⟨x / y, (w.mem_valuationSubring_iff _).2 h1.le⟩,
    ⟨(x / y)⁻¹, (w.mem_valuationSubring_iff _).2 h2.le⟩,
    Subtype.ext (mul_inv_cancel₀ ht), Subtype.ext (inv_mul_cancel₀ ht)⟩, ?_⟩
  show x = x / y * y
  rw [div_mul_cancel₀ _ hy]
end GlobalTheory.CompanionTheory.Ar.Flat.ExG.Core
