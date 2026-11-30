-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LatGlue.exists_matrix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:18:09.05763+00:00
-- url     : https://prove2.me/submissions/def0956c-df4c-4564-b472-eb7a256c7205

import Mathlib
import Definitions.hex_4b.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EtaleLocalizationAtPrimeTensorOfLowHeight
import Definitions.hex_b8.hex_76.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIsLocalRingIsFractionRingStalk
import Definitions.hex_98.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkSpecializes
import Definitions.hex_f8.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapGermEqGenMapGerm
import Definitions.hex_a5.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeGlueOverPrimes

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LatGlue
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
variable {E : Type} [AddCommGroup E] [Module Ω E]
namespace GlobalTheory.CompanionTheory.Ar.LatGlue
theorem _root_.solution {r : ℕ} (b c : Fin r → E) (hc : LinearIndependent Ω c)
    (hs : Submodule.span Ω (Set.range b) ≤ Submodule.span Ω (Set.range c)) :
    ∃ A : Fin r → Fin r → Ω, (∀ i, b i = ∑ j, A i j • c j) ∧
      ∀ R : Subring Ω, (∀ i, b i ∈ Submodule.span R (Set.range c)) → ∀ i j, A i j ∈ R := by
  have h1 : ∀ i, ∃ f : Fin r → Ω, ∑ j, f j • c j = b i := fun i =>
    (Submodule.mem_span_range_iff_exists_fun Ω).1 (hs (Submodule.subset_span ⟨i, rfl⟩))
  choose A hA using h1
  refine ⟨A, fun i => (hA i).symm, fun R hR i j => ?_⟩
  obtain ⟨f, hf⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 (hR i)
  have h0 : ∑ k, ((f k : Ω) - A i k) • c k = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib]
    rw [hA i, sub_eq_zero, ← hf]
    rfl
  have := Fintype.linearIndependent_iff.1 hc _ h0 j
  rw [← sub_eq_zero.1 this]
  exact (f j).2
end GlobalTheory.CompanionTheory.Ar.LatGlue
