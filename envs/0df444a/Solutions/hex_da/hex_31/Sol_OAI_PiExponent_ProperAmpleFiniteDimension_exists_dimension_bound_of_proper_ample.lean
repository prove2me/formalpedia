-- Prove2me | solution 1 for OAI.PiExponent.ProperAmpleFiniteDimension.exists_dimension_bound_of_proper_ample
-- status  : ACCEPTED   (prove)
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T11:01:37.146928+00:00
-- url     : https://prove2.me/submissions/1b411052-80a4-4cd7-8888-e5a8e1a86d9f

import Mathlib
import Definitions.hex_dd.hex_f2.Def_OAIQ068A046
import Definitions.hex_48.hex_72.Def_OAIQ068A045
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
import Definitions.hex_3b.hex_29.Def_PiBaseB_ClearedMinor
import Definitions.hex_f3.hex_eb.Def_PiBaseB_TaylorDenominator
import Definitions.hex_0e.hex_dd.Def_PiBaseB_GeneralInterpolation
namespace OAI

noncomputable section
namespace PiExponent.ProperAmpleFiniteDimension
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry PiExponentSeshadri.Projective

section Graded
variable {A S : Type*} [CommRing A] [SetLike S A] [AddSubmonoidClass S A]
    (G : ℕ → S) [GradedRing G]

theorem projectivePrime_isInducing : Topology.IsInducing (projectivePrime G) := by
  constructor
  apply TopologicalSpace.ext_isClosed
  intro Z
  rw [ProjectiveSpectrum.isClosed_iff_zeroLocus, isClosed_induced_iff]
  constructor
  · rintro ⟨s,rfl⟩
    exact ⟨PrimeSpectrum.zeroLocus s, PrimeSpectrum.isClosed_zeroLocus s, rfl⟩
  · rintro ⟨T,hT,hTZ⟩
    obtain ⟨s,rfl⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus T).mp hT
    exact ⟨s,hTZ.symm⟩

theorem projectiveSpectrum_dimension_le :
    topologicalKrullDim (ProjectiveSpectrum G) ≤ ringKrullDim A := by
  simpa only [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim] using
    (projectivePrime_isInducing G).topologicalKrullDim_le
end Graded

theorem projectiveSpace_dimension_le_card (K σ : Type) [Field K] [Finite σ] :
    topologicalKrullDim (ProjectiveO1.projectiveSpace K σ) ≤ Nat.card σ := by
  let := MvPolynomial.gradedAlgebra (R := K) (σ := σ)
  change topologicalKrullDim (ProjectiveSpectrum (PolyGrade K σ)) ≤ _
  have h := projectiveSpectrum_dimension_le (PolyGrade K σ)
  simpa only [MvPolynomial.ringKrullDim_of_isNoetherianRing,
    ringKrullDim_eq_zero_of_field, zero_add] using h

theorem closedImmersion_dimension_le {X Y : Scheme} (i : X ⟶ Y)
    [IsClosedImmersion i] : topologicalKrullDim X ≤ topologicalKrullDim Y :=
  i.isEmbedding.isInducing.topologicalKrullDim_le

theorem _root_.PiBaseBProof.OAI_PiExponent_ProperAmpleFiniteDimension_exists_dimension_bound_of_proper_ample {X : Scheme.{0}}
    (p : X ⟶ Spec (CommRingCat.of ℂ)) [IsProper p]
    (H : LineBundle X) (hH : H.IsAmple) :
    ∃ d : ℕ, topologicalKrullDim X ≤ (d : WithBot ℕ∞) := by
  classical
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  let : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  let : IsNoetherian X := ⟨⟩
  obtain ⟨n, hn, σ, hσ, s, hs, hclosed⟩ := H.ample_projective_sections_noetherian p hH
  let : Fintype σ := hσ
  let k := p.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom
  let i : X ⟶ ProjectiveO1.projectiveSpace ℂ σ := sectionsMorphism k s hs
  have : IsClosedImmersion i := hclosed
  exact ⟨Nat.card σ, (closedImmersion_dimension_le i).trans
    (projectiveSpace_dimension_le_card ℂ σ)⟩

end PiExponent.ProperAmpleFiniteDimension

end

end OAI

theorem solution : type_of% @PiBaseBProof.OAI_PiExponent_ProperAmpleFiniteDimension_exists_dimension_bound_of_proper_ample := @PiBaseBProof.OAI_PiExponent_ProperAmpleFiniteDimension_exists_dimension_bound_of_proper_ample
