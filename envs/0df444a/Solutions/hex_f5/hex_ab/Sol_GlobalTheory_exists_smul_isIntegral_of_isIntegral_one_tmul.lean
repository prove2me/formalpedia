-- Prove2me | solution 1 for GlobalTheory.exists_smul_isIntegral_of_isIntegral_one_tmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:13:33.971251+00:00
-- url     : https://prove2.me/submissions/58623f1b-d688-4cea-932a-14d7913e7101

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_e9.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteSpreadsOutFromLocalizationAtPrime

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {R : Type} [CommRing R] (M : Submonoid R)
    (Rm : Type) [CommRing Rm] [Algebra R Rm] [IsLocalization M Rm]
    {B : Type} [CommRing B] [Algebra R B] (b : B)
    (hb : IsIntegral Rm ((1 : Rm) ⊗ₜ[R] b)) : ∃ s ∈ M, IsIntegral R (s • b) := by
  letI : Algebra B (Rm ⊗[R] B) := Algebra.TensorProduct.rightAlgebra
  haveI : IsLocalization (Algebra.algebraMapSubmonoid B M) (Rm ⊗[R] B) :=
    IsLocalization.tensorRight Rm M
  obtain ⟨⟨m, hm⟩, h1⟩ := IsIntegral.exists_multiple_integral_of_isLocalization M _ hb
  have h2 : IsIntegral R (algebraMap B (Rm ⊗[R] B) (m • b)) := by
    have e : algebraMap B (Rm ⊗[R] B) (m • b) = m • ((1 : Rm) ⊗ₜ[R] b) := by
      rw [← TensorProduct.tmul_smul]; rfl
    rw [e]; exact h1
  obtain ⟨m', hm', h3⟩ := IsLocalization.exists_isIntegral_smul_of_isIntegral_map
    (Sₘ := Rm ⊗[R] B) M h2
  exact ⟨m' * m, M.mul_mem hm' hm, by rwa [mul_smul]⟩
end GlobalTheory
