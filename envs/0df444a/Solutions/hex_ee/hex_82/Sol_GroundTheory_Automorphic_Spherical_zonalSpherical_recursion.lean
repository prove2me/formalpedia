-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.zonalSpherical_recursion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T15:52:08.869616+00:00
-- url     : https://prove2.me/submissions/9ac512b0-704f-456f-9204-3358ec750245

import Mathlib
import Definitions.hex_a6.hex_f9.Def_GroundTheory_AutomorphicForms_MacdonaldHecke
import Definitions.hex_11.hex_bb.Def_GroundTheory_AutomorphicForms_MacdonaldSpherical
import Theorems.hex_2f.hex_88.Thm_GroundTheory_Automorphic_Spherical_zonalSpherical_mul_left
import Theorems.hex_99.hex_d1.Thm_GroundTheory_Automorphic_Spherical_sum_zonalSpherical_gMat
import Theorems.hex_ab.hex_04.Thm_GroundTheory_Automorphic_GLnLocal_isCompact_integralGL
import Theorems.hex_f6.hex_fb.Thm_GroundTheory_Automorphic_Spherical_evalAt_satakeTransform_minusculeHecke
import Theorems.hex_bd.hex_c7.Thm_GroundTheory_Automorphic_Spherical_sum_gMat_torusPow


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
open MeasureTheory Matrix GLnLocal Iwasawa HeckeAlgebra Parabolic AddMonoidAlgebra Finset
open scoped ValuativeRel Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
attribute [local instance] GroundTheory.Automorphic.Spherical.fintypeResidue'
variable [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {μ : Measure (GL (Fin n) F)} [μ.IsHaarMeasure]
namespace GroundTheory.Automorphic.Spherical
theorem _root_.solution (z : Fin n → ℂˣ) {l : Fin n → ℤ} (hl : Antitone l) {r : ℕ}
    (hr : r ≤ n) :
    sqrtQ F ^ (r * (n - r)) * evalAt z (esymmL n r) * zonalSpherical μ z (torusPow F n l) =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
        (kappa F S : ℂ) * zonalSpherical μ z (torusPow F n (l + lamS S)) := by
  have hK : (μ.real (integralGL F n : Set (GL (Fin n) F)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2
      (measureReal_compactOpen_pos μ (isCompact_integralGL F n) (isOpen_integralGL F n)).ne'
  have h1 := sum_zonalSpherical_gMat (μ := μ) z r (torusPow F n l)
  rw [evalAt_satakeTransform_minusculeHecke z hr] at h1
  rw [← Finset.sum_congr rfl fun S _ => sum_gMat_torusPow (f := zonalSpherical μ z)
    (fun u hu g => zonalSpherical_mul_left z hu.2 g) hl S, h1]
  field_simp
end GroundTheory.Automorphic.Spherical
