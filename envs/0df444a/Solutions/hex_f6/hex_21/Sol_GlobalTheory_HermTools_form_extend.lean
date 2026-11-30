-- Prove2me | solution 1 for GlobalTheory.HermTools.form_extend
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:13:21.560133+00:00
-- url     : https://prove2.me/submissions/a9bd4b51-4434-401f-8edd-0e4a4134c829

import Mathlib
import Definitions.hex_9a.hex_40.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_CountSt
import Definitions.hex_80.hex_94.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_InhabSt
import Definitions.hex_b3.hex_23.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LinearIndependentBasisCoords
import Theorems.hex_4a.hex_cf.Thm_GlobalTheory_HermTools_IsExtension_basis_apply
import Theorems.hex_52.hex_e1.Thm_ReciprocityTheory_GeometryOfNumbersTheory_HermFam_form_smul_left
import Theorems.hex_28.hex_0b.Thm_ReciprocityTheory_GeometryOfNumbersTheory_HermFam_form_sum_left
import Theorems.hex_c0.hex_59.Thm_ReciprocityTheory_GeometryOfNumbersTheory_HermFam_form_sum_right

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HermTools.IsExtension.basis_apply

set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HermTools
open ReciprocityTheory.GeometryOfNumbersTheory Matrix NumberField
open scoped ComplexOrder ComplexConjugate
variable {K E : Type*} [Field K] [Field E] {V V' : Type*} [AddCommGroup V] [Module K V]
variable [AddCommGroup V'] [Module E V'] {j : K →+* E}
variable {ι : V →ₛₗ[j] V'} (hι : IsExtension ι)
variable [FiniteDimensional K V]
namespace GlobalTheory.HermTools
theorem _root_.solution (h : HermFam K V) (τ : E →+* ℂ) (x y : V) :
    (extend hι h).form τ (ι x) (ι y) = h.form (τ.comp j) x y := by
  let b := Module.finBasis K V
  have e (i k) : (extend hι h).form τ (ι (b i)) (ι (b k)) = h.form (τ.comp j) (b i) (b k) := by
    rw [← hι.basis_apply, ← hι.basis_apply]
    exact form_ofGram _ _ _ τ i k
  rw [← b.sum_repr x, ← b.sum_repr y]
  simp only [map_sum, map_smulₛₗ, HermFam.form_sum_left, HermFam.form_sum_right, HermFam.form_smul_left,
    HermFam.smul_right, e, RingHom.comp_apply]
end GlobalTheory.HermTools
