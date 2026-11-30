-- Prove2me | solution 1 for GlobalTheory.AlmostEt.Inhab.isDerOn_derivative
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:51:17.572872+00:00
-- url     : https://prove2.me/submissions/dd54a1bf-2909-4553-accd-2d024a4c6833

import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_07.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsTrDataGaussianIntOne
import Theorems.hex_1c.hex_0b.Thm_GlobalTheory_AlmostEt_Inhab_isDerOn_derivation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AlmostEt GlobalTheory.AlmostEt.Inhab
namespace GlobalTheory.AlmostEt.Inhab
theorem _root_.solution :
    IsDerOn (⊤ : Subalgebra ℚ (Polynomial ℚ))
      (Polynomial.derivative : Polynomial ℚ → Polynomial ℚ) ∧
    Polynomial.derivative (Polynomial.X : Polynomial ℚ) = 1 :=
  ⟨isDerOn_derivation (Polynomial.derivative' : Derivation ℚ (Polynomial ℚ) (Polynomial ℚ)) ⊤,
    Polynomial.derivative_X⟩
end GlobalTheory.AlmostEt.Inhab
