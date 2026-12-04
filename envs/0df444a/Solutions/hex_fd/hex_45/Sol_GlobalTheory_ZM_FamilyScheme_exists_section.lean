-- Prove2me | solution 1 for GlobalTheory.ZM.FamilyScheme.exists_section
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:12:59.835316+00:00
-- url     : https://prove2.me/submissions/282402e8-bf49-42d3-92c5-36e296263e16

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_61.hex_27.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ProjectiveRepresentationPullbackCoordinates
import Definitions.hex_5b.hex_81.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLocalMultiplicationPullbackThetaEmbeddingI
import Definitions.hex_41.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SecCoordBcScaleUnique
import Definitions.hex_ea.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SpMapCompRingHomComp
import Definitions.hex_91.hex_81.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFlatProjectiveThroughPointsGoodFibresStatement
import Definitions.hex_98.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SmoothAndGeomConnectedOfVeryDense
import Definitions.hex_0b.hex_85.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaEmbeddingSectionsBaseChangeAffineStatement
import Definitions.hex_37.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TorsionSectionCoordsThetaTimesRootsStatement
import Definitions.hex_60.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLocalMultiplicationPullbackThetaEmbeddingStatement
import Definitions.hex_9a.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EmbeddedAbelianVarietyCutOutByTorsionFormsStatement
import Definitions.hex_19.hex_13.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaCosetNonvanishingOfHasThStatement
import Definitions.hex_f4.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaSchemeSectionsGoodFibres
import Theorems.hex_f4.hex_6f.Thm_GlobalTheory_ZM_FamilyScheme_spMap_id
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_40.hex_58.Thm_GlobalTheory_TorsionZero_top_le_iff
import Theorems.hex_e2.hex_21.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_id
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.ZM GlobalTheory.ZM.FamilyScheme
namespace GlobalTheory.ZM.FamilyScheme
theorem _root_.solution {R σ : Type} [CommRing R] [IsReduced R] {I : Ideal (MvPolynomial σ R)} {Z : Over (Sp R)}
    {M : LB Z.left} {th : σ → M.Sec} (hP : ProjRep I Z.hom M th) (p : σ → R) {P : Set (Ideal R)} (hvd : VeryDense P)
    (h : ∀ q ∈ P, ∃ (K : Type) (_ : Field K) (x : R →+* K) (y : Sp K ⟶ Z.left), RingHom.ker x = q ∧
      y ≫ Z.hom = spMap x ∧ SecCoord M th y (fun a => x (p a))) :
    ∃ sc : Out.baseOver (Sp R) ⟶ Z, SecCoord M th sc.left p := by
  have hu : Ideal.span (Set.range p) = ⊤ := by
    by_contra hne
    obtain ⟨q, hq, hle⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨q', hq', hpr, hqq, -⟩ := hvd q 1 hq.isPrime ((Ideal.ne_top_iff_one q).1 hq.ne_top)
    obtain ⟨K, _, x, y, hx, hy, hc⟩ := h q' hq'
    have h1 := (hP.2.1 K x y _ hy hc).1
    have h2 : Ideal.span (Set.range fun a => x (p a)) ≤ ⊥ := by
      rw [Ideal.span_le]
      rintro _ ⟨a, rfl⟩
      have h3 : p a ∈ RingHom.ker x := by
        rw [hx]
        exact hqq (hle (Ideal.subset_span ⟨a, rfl⟩))
      exact h3
    rw [h1] at h2
    exact absurd (top_le_iff.1 h2) bot_ne_top
  have hF : ∀ F ∈ I, MvPolynomial.eval₂ (RingHom.id R) p F = 0 := by
    intro F hF
    apply IsNilpotent.eq_zero
    rw [nilpotent_iff_mem_prime]
    intro q hq
    by_contra hn
    obtain ⟨q', hq', hpr, hqq, hf⟩ := hvd q _ hq hn
    obtain ⟨K, _, x, y, hx, hy, hc⟩ := h q' hq'
    have h1 := (hP.2.1 K x y _ hy hc).2 F hF
    apply hf
    rw [← hx, RingHom.mem_ker, MvPolynomial.eval₂_comp_left, RingHom.comp_id]
    exact h1
  obtain ⟨y, ⟨hy, hc⟩, -⟩ := hP.2.2 R (RingHom.id R) p hu hF
  exact ⟨Over.homMk y (hy.trans (spMap_id R)), hc⟩
end GlobalTheory.ZM.FamilyScheme
