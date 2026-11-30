-- Prove2me | solution 1 for GlobalTheory.T.isInvertibleUnitaryAdelicMatrix_of_rational_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:35:26.568968+00:00
-- url     : https://prove2.me/submissions/561286ad-0b02-4753-ad2c-c1c7227479ce

import Mathlib
import Definitions.hex_85.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsInvertibleUnitaryAdelicMatrixOfRationalUnitary
import Mathlib
import Definitions.hex_26.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InstMeasurableSpaceRealSU
import Definitions.hex_2a.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsInvertibleUnitaryAdelicMatrixOfRationalUnitaryStatement
import Theorems.hex_43.hex_e2.Thm_GlobalTheory_RatUnit_isUA_ratM


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.AdLat GlobalTheory.UCls ReciprocityTheory.ChartRestriction.G.FD
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (G : Matrix (Fin r) (Fin r) E) (γ : Matrix (Fin r) (Fin r) E), γ.det ≠ 0 → (∀ x y, herm G (γ *ᵥ x) (γ *ᵥ y) = herm G x y) → IsUA (IsCMField.complexConj E) G (ratM (maximalRealSubfield E) γ) := by
  first | exact @GlobalTheory.RatUnit.isUA_ratM | exact GlobalTheory.RatUnit.isUA_ratM | (intros; apply GlobalTheory.RatUnit.isUA_ratM <;> assumption)
end _root_.GlobalTheory.T
