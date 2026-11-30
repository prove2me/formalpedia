-- Prove2me | solution 1 for GlobalTheory.CyclotomicQExpansion.Api.cm_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:31:09.85206+00:00
-- url     : https://prove2.me/submissions/f030e19a-7154-4357-92d9-e62a12e495b7

import Mathlib
import Definitions.hex_d2.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Letter
import Definitions.hex_6c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsRootOfIsAlgClosed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups
open GlobalTheory GlobalTheory.CyclotomicQExpansion
open GlobalTheory.KZ
variable {R : Type*} [CommRing R]
open GlobalTheory.CyclotomicQExpansion.Api
namespace GlobalTheory.CyclotomicQExpansion.Api
attribute [local simp] _root_.GlobalTheory.CyclotomicQExpansion.Api.coeff_cm
theorem _root_.solution (c : ℚ → R) (φ ψ : HahnSeries ℚ R) : cm c (φ + ψ) = cm c φ + cm c ψ := by
  ext r; simp [mul_add]
end GlobalTheory.CyclotomicQExpansion.Api
