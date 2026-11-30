-- Prove2me | solution 1 for GlobalTheory.Cut.ShaBound.coc_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T05:47:11.968392+00:00
-- url     : https://prove2.me/submissions/7a70167b-62de-4e83-9345-f860417cb796

import Mathlib
import Definitions.hex_17.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LenCob
import Definitions.hex_91.hex_95.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ActDEqOfEqOne
import Definitions.hex_12.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthCyclotomicBlockCocyclesLeSha

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Cut
open Formalism.GaloisCohomology Pointwise
open GlobalTheory GlobalTheory.Cut GlobalTheory.Cut.ShaBound
variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω]
namespace GlobalTheory.Cut.ShaBound
theorem _root_.solution {R Γ M : Type} [CommRing R] [Group Γ] [AddCommGroup M] [Module R M] (ρ : Representation R Γ M)
    (f : Γ → M) (hf : ∀ g h, f (g * h) = f g + ρ g (f h)) (g h : Γ) (m : M) (hm : f h = ρ h m - m) :
    f (g * h * g⁻¹) = ρ (g * h * g⁻¹) (ρ g m - f g) - (ρ g m - f g) := by
  have h1 : f (g * h * g⁻¹ * g) = f (g * h * g⁻¹) + ρ (g * h * g⁻¹) (f g) := hf _ _
  rw [inv_mul_cancel_right, hf g h, hm] at h1
  have h2 : ρ (g * h * g⁻¹) (ρ g m) = ρ g (ρ h m) := by
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right, map_mul, Module.End.mul_apply]
  rw [map_sub, h2, ← sub_eq_iff_eq_add.2 h1, map_sub]
  abel
end GlobalTheory.Cut.ShaBound
