-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.finrank_fixedVectors_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T08:56:05.204579+00:00
-- url     : https://prove2.me/submissions/50512aee-15bc-4a34-ad8c-b17dad1bf627

import Mathlib
import Definitions.hex_ea.hex_ec.Def_GroundTheory_AutomorphicForms_SatakeTriangular
import Definitions.hex_69.hex_22.Def_GroundTheory_AutomorphicForms_Spherical
import Definitions.hex_d1.hex_9b.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsSideLast
import Definitions.hex_74.hex_40.Def_GroundTheory_AutomorphicForms_Satake
import Theorems.hex_5c.hex_ea.Thm_GroundTheory_Automorphic_Spherical_exists_satakeParameter
import Theorems.hex_29.hex_85.Thm_GroundTheory_Automorphic_Spherical_smul_fixedVectors_eq
import Theorems.hex_ab.hex_04.Thm_GroundTheory_Automorphic_GLnLocal_isCompact_integralGL
import Theorems.hex_44.hex_20.Thm_GroundTheory_Automorphic_HeckeAlgebra_isSimpleModule_fixedVectors


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
universe u
open GroundTheory GroundTheory.Automorphic
open MeasureTheory GLnLocal Iwasawa HeckeAlgebra HeckeAlgebraLevel AddMonoidAlgebra
open GroundTheory.Automorphic.Spherical
variable {n : ℕ}
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
namespace GroundTheory.Automorphic.Spherical
theorem _root_.solution {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GL (Fin n) F) V} (hρ : IsSmooth ρ) [ρ.IsIrreducible]
    (hK : fixedVectors ρ (integralGL F n) ≠ ⊥) :
    Module.finrank ℂ (fixedVectors ρ (integralGL F n)) = 1 := by
  borelize (GL (Fin n) F)
  have hKc := isCompact_integralGL F n
  have hKo := isOpen_integralGL F n
  obtain ⟨z, hz⟩ := exists_satakeParameter (μ := (Measure.haar : Measure (GL (Fin n) F))) hρ hK
  obtain ⟨v₀, hv₀, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
  have hv₀' : (⟨v₀, hv₀⟩ : fixedVectors ρ (integralGL F n)) ≠ 0 :=
    fun h => h0 (congrArg Subtype.val h)
  have hsimple := isSimpleModule_fixedVectors (μ := (Measure.haar : Measure (GL (Fin n) F)))
    hKc hKo hρ hK
  have hsurj := ((isSimpleModule_iff_toSpanSingleton_surjective).1 hsimple).2 _ hv₀'
  have htop : (ℂ ∙ (⟨v₀, hv₀⟩ : fixedVectors ρ (integralGL F n))) = ⊤ := by
    refine Submodule.eq_top_iff'.2 fun v => ?_
    obtain ⟨h, rfl⟩ := hsurj v
    rw [LinearMap.toSpanSingleton_apply, smul_fixedVectors_eq hz]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  rw [← finrank_top, ← htop, finrank_span_singleton hv₀']
end GroundTheory.Automorphic.Spherical
