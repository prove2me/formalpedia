-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.StdSmoothChart.exists_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:24:48.505817+00:00
-- url     : https://prove2.me/submissions/87d362ce-e498-4596-8191-1aa2ba19750d

import Mathlib
import Definitions.hex_a7.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_OneLeftSpMap
import Definitions.hex_ac.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ImplicitFunctionHolomorphicStatement
import Definitions.hex_8e.hex_d0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AnChart
import Definitions.hex_fa.hex_df.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DerivationDeterminesChart

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.StdSmoothChart
open MvPolynomial
variable {R A ι σ : Type} [CommRing R] [CommRing A] [Algebra R A] [Fintype σ]
namespace GlobalTheory.CompanionTheory.Ar.StdSmoothChart
theorem _root_.solution (P : Algebra.SubmersivePresentation R A ι σ) {S : Type} [CommRing S]
    (f : MvPolynomial ι R →+* S) (hf : ∀ j, f (P.relation j) = 0) :
    ∃ χ : A →+* S, ∀ p : MvPolynomial ι R, χ (algebraMap P.Ring A p) = f p :=
  ⟨(algebraMap P.Ring A).liftOfSurjective P.algebraMap_surjective ⟨f, by
      show P.ker ≤ _
      rw [← P.span_range_relation_eq_ker, Ideal.span_le]
      rintro _ ⟨j, rfl⟩; exact hf j⟩, fun p => RingHom.liftOfRightInverse_comp_apply _ _ _ _ p⟩
end GlobalTheory.CompanionTheory.Ar.StdSmoothChart
