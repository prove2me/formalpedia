-- Prove2me | solution 1 for GlobalTheory.DetCondCheck.map_rt_eq_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:07:53.330565+00:00
-- url     : https://prove2.me/submissions/02e54024-0c0e-4ba4-a432-2fa8a48e302f

import Mathlib
import Definitions.hex_bb.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomLieEquivScalarTmul
import Definitions.hex_b2.hex_b2.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_DetCondOfNotIsSquare
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul



set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.DetCondCheck
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.DetCondCheck
theorem _root_.solution (H : Host E) {k : Type} [Field k] {ρ : k} (hρ : ρ ^ 2 = -(H.d : k))
    (τ : 𝓞 E →+* k) (h : τ H.rt ≠ ρ) : τ H.rt = -ρ := by
  have h1 : (τ H.rt) ^ 2 = ρ ^ 2 := by rw [← map_pow, H.rt_sq, hρ]; simp
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp h1).resolve_left h
end GlobalTheory.DetCondCheck
