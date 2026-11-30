-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.halfModulus_hlR_swap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T15:57:36.634152+00:00
-- url     : https://prove2.me/submissions/3c7de006-a6d3-4581-840e-e3c7758dee4e

import Mathlib
import Definitions.hex_11.hex_bb.Def_GroundTheory_AutomorphicForms_MacdonaldSpherical
import Definitions.hex_72.hex_51.Def_GroundTheory_AutomorphicForms_MacdonaldNormalization
import Definitions.hex_7f.hex_1d.Def_GroundTheory_AutomorphicForms_MacdonaldFormula
import Theorems.hex_64.hex_33.Thm_GroundTheory_Automorphic_Spherical_rhoPair_comp_swap
import Theorems.hex_c4.hex_1e.Thm_GroundTheory_Automorphic_Spherical_hlR_swap
import Theorems.hex_46.hex_88.Thm_GroundTheory_Automorphic_Spherical_sqrtQ_sq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Spherical
open MeasureTheory Matrix GLnLocal Iwasawa HeckeAlgebra AddMonoidAlgebra Finset
open scoped ValuativeRel
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
namespace GroundTheory.Automorphic.Spherical
theorem _root_.solution (z : Fin n → ℂˣ) {μ : Fin n → ℤ} {i j : Fin n}
    (hij : (j : ℕ) = i + 1) (hμ : μ j = μ i + 1) :
    halfModulus F (μ ∘ Equiv.swap i j) * evalAt z (hlR ((qF F : ℂ))⁻¹ (μ ∘ Equiv.swap i j)) =
      halfModulus F μ * evalAt z (hlR ((qF F : ℂ))⁻¹ μ) := by
  rw [hlR_swap _ hij hμ, map_smul, smul_eq_mul, halfModulus_eq, halfModulus_eq,
    rhoPair_comp_swap hij hμ, neg_add, zpow_add₀ sqrtQ_ne_zero, ← sqrtQ_sq]
  rw [show (sqrtQ F) ^ (-2 : ℤ) = ((sqrtQ F) ^ 2)⁻¹ by rw [_root_.zpow_neg]; norm_cast]
  ring
end GroundTheory.Automorphic.Spherical
