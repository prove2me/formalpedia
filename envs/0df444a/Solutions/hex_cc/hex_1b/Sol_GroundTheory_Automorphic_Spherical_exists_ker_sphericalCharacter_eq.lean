-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.exists_ker_sphericalCharacter_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T05:28:38.727156+00:00
-- url     : https://prove2.me/submissions/8cb7e210-67cb-47ab-af86-df6477a19f9a

import Mathlib
import Definitions.hex_48.hex_d0.Def_GroundTheory_AutomorphicForms_SphericalIntegral
import Definitions.hex_69.hex_22.Def_GroundTheory_AutomorphicForms_Spherical
import Theorems.hex_67.hex_26.Thm_GroundTheory_Automorphic_Spherical_evalAt_comp_satakeHom
import Theorems.hex_b1.hex_4c.Thm_GroundTheory_Automorphic_Spherical_exists_ker_evalAt_comp_eq
import Theorems.hex_a7.hex_f2.Thm_GroundTheory_Automorphic_Spherical_isIntegral_satake
import Theorems.hex_05.hex_50.Thm_GroundTheory_Automorphic_Spherical_satakeHom_injective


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
open MeasureTheory GLnLocal Iwasawa Parabolic HeckeAlgebra HeckeAlgebraLevel
open GroundTheory.Automorphic.Spherical
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {μ : Measure (GL (Fin n) F)} [μ.IsHaarMeasure]
namespace GroundTheory.Automorphic.Spherical
theorem _root_.solution (I : Ideal (SphericalHecke μ (F := F) (n := n)))
    [I.IsMaximal] : ∃ w : Fin n → ℂˣ,
      RingHom.ker (sphericalCharacter μ (isUnramified_unramifiedChar (F := F) w)) = I := by
  haveI := isIntegral_satake (μ := μ) (F := F) (n := n)
  obtain ⟨w, hw⟩ := exists_ker_evalAt_comp_eq (satakeHom μ) satakeHom_injective I
  exact ⟨w, by rw [← evalAt_comp_satakeHom]; exact hw⟩
end GroundTheory.Automorphic.Spherical
