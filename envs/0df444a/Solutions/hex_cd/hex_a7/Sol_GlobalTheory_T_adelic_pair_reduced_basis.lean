-- Prove2me | solution 1 for GlobalTheory.T.adelic_pair_reduced_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T05:28:14.770592+00:00
-- url     : https://prove2.me/submissions/2d3864ad-009b-40ba-83e5-ffb939c0298f

import Mathlib
import Definitions.hex_88.hex_16.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_AdelicPairReducedBasis
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_b6.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_AdelicPairReducedBasisStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_c4.hex_f3.Thm_GlobalTheory_AdeleFree_finiteAdele_free


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
open NumberField IsDedekindDomain
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (β : Type) [Fintype β] (ω : Module.Basis β ℤ (𝓞 F)), ∃ (R : Type) (_ : CommRing R) (_ : Algebra ℚ R) (R₀ : Subring R) (_ : Algebra R (FiniteAdeleRing (𝓞 F) F)) (b : Module.Basis β R (FiniteAdeleRing (𝓞 F) F)), AdelicPair R R₀ ∧ IsReduced R ∧ (∀ i, b i = algebraMap F (FiniteAdeleRing (𝓞 F) F) (ω i : 𝓞 F)) ∧ ∀ a : FiniteAdeleRing (𝓞 F) F, (∀ v, (a : FiniteAdeleRing (𝓞 F) F) v ∈ HeightOneSpectrum.adicCompletionIntegers F v) ↔ ∀ i, b.repr a i ∈ R₀ := by
  first | exact @GlobalTheory.AdeleFree.finiteAdele_free | exact GlobalTheory.AdeleFree.finiteAdele_free | (intros; apply GlobalTheory.AdeleFree.finiteAdele_free <;> assumption)
end _root_.GlobalTheory.T
