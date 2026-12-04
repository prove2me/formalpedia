-- Prove2me | solution 1 for GlobalTheory.InvTranspose.ordV_of_mul_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:18:47.345888+00:00
-- url     : https://prove2.me/submissions/4b0fb5e6-7875-4742-ad91-3b6ca93d2633

import Mathlib
import Definitions.hex_f3.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisOfRegularForms
import Definitions.hex_74.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalFunctionDualLabel
import Theorems.hex_28.hex_b7.Thm_Formalism_UG_P_spherical_ordV_mul
import Theorems.hex_75.hex_28.Thm_Formalism_UG_P_spherical_ordV_unit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain NumberField Formalism.UG Formalism.IndefR.Mult GlobalTheory.SphPar Polynomial
open GlobalTheory GlobalTheory.InvTranspose
variable (E : Type) [Field E] [NumberField E] (P : HeightOneSpectrum (𝓞 E)) {n : ℕ}
namespace GlobalTheory.InvTranspose
theorem _root_.solution {x y : P.adicCompletion E} (h : x * y = 1) : ordV E P x = -ordV E P y := by
  have hx : x ≠ 0 := left_ne_zero_of_mul_eq_one h
  have hy : y ≠ 0 := right_ne_zero_of_mul_eq_one h
  have h1 := Formalism.UG.P.spherical_ordV_mul E P x y hx hy
  have h2 := Formalism.UG.P.spherical_ordV_unit E P 1 1 (one_mem _) (one_mem _) (mul_one 1)
  rw [h, h2] at h1
  omega
end GlobalTheory.InvTranspose
