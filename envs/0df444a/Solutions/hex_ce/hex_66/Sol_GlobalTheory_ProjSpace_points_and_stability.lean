-- Prove2me | solution 1 for GlobalTheory.ProjSpace.points_and_stability
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T05:20:49.169623+00:00
-- url     : https://prove2.me/submissions/165aeb75-4dda-4b79-a23f-96b8562acdbb

import Mathlib
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_35.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsIsGenOfUniqueFactorizationMonoid
import Definitions.hex_e4.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_AwayLiftCompFromZeroRingHom
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_60.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverOfIsPullback
import Definitions.hex_72.hex_af.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsClosedImmersionSigmaDesc
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Theorems.hex_8d.hex_63.Thm_GlobalTheory_ProjSpace_exists_primitive_eq
import Theorems.hex_8c.hex_d9.Thm_GlobalTheory_ProjSpace_existsUnique_extend
import Theorems.hex_5d.hex_7e.Thm_P2M_GlobalTheory_ProjSpace_exists_comp_vPlus__eq_pt_iff_bd768fd103b5
import Theorems.hex_5a.hex_3d.Thm_P2M_GlobalTheory_ProjSpace_range_vPlus__3444cedc0f47
import Theorems.hex_ed.hex_3b.Thm_GlobalTheory_ProjSpace_isProjOver_comp_of_isClosedImmersion
import Theorems.hex_d1.hex_77.Thm_GlobalTheory_ProjSpace_isProjOver_pullback_snd
import Theorems.hex_b3.hex_49.Thm_GlobalTheory_ProjSpace_isProjOver_pullback
import Theorems.hex_4b.hex_7a.Thm_GlobalTheory_ProjSpace_isProjOver_sigmaDesc
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi (LB)
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap PSpace resG IsProjOver)
open GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.ProjFrac
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.ProjSpace
variable {R : Type} [CommRing R] {N : ℕ} {A B : Type} [CommRing A] [CommRing B] {Y Z : Scheme.{0}}
variable (I : HomogeneousIdeal (grading R N))
variable (R N)
namespace GlobalTheory.ProjSpace
theorem _root_.solution :
    (∀ (A : Type) [CommRing A] [Algebra R A],
      (∀ (v : Fin (N + 1) → A) (hv : Ideal.span (Set.range v) = ⊤),
        pt (algebraMap R A) v hv ≫ PSpace.str R N = spMap (algebraMap R A) ∧
        (∀ i, pt (algebraMap R A) v hv ⁻¹ᵁ chart R N i = PrimeSpectrum.basicOpen (v i)) ∧
        (∀ (B : Type) [CommRing B] [Algebra R B] (ψ : A →ₐ[R] B), ∃ h : Ideal.span (Set.range (ψ ∘ v)) = ⊤,
          spMap (ψ : A →+* B) ≫ pt (algebraMap R A) v hv = pt (algebraMap R B) (ψ ∘ v) h) ∧
        ∀ (w : Fin (N + 1) → A) (hw : Ideal.span (Set.range w) = ⊤),
          pt (algebraMap R A) v hv = pt (algebraMap R A) w hw ↔ ∃ u : Aˣ, w = u • v) ∧
      ((IsLocalRing A ∨ Subsingleton (CommRing.Pic A)) → ∀ φ : Sp A ⟶ PSpace R N,
        φ ≫ PSpace.str R N = spMap (algebraMap R A) →
          ∃ (v : Fin (N + 1) → A) (hv : Ideal.span (Set.range v) = ⊤), φ = pt (algebraMap R A) v hv)) ∧
    (∀ (V K : Type) [CommRing V] [IsDomain V] [ValuationRing V] [Field K] [Algebra V K] [IsFractionRing V K]
      (c : R →+* V) (φ : Sp K ⟶ PSpace R N), φ ≫ PSpace.str R N = spMap ((algebraMap V K).comp c) →
        (∃ (w : Fin (N + 1) → V) (hw : Ideal.span (Set.range w) = ⊤), (∃ i, w i = 1) ∧
          spMap (algebraMap V K) ≫ pt c w hw = φ) ∧
        ∃! ψ : Sp V ⟶ PSpace R N, ψ ≫ PSpace.str R N = spMap c ∧ spMap (algebraMap V K) ≫ ψ = φ) ∧
    (∀ (R' : Type) [CommRing R'] (c : R →+* R') (Y : Scheme.{0}) (f : Y ⟶ Sp R),
      IsProjOver f → IsProjOver (pullback.snd f (spMap c))) ∧
    (∀ (Y Z : Scheme.{0}) (g : Z ⟶ Y) (f : Y ⟶ Sp R), IsClosedImmersion g → IsProjOver f → IsProjOver (g ≫ f)) ∧
    (∀ (ι : Type) [Finite ι] (T : ι → Scheme.{0}) (f : ∀ i, T i ⟶ Sp R),
      (∀ i, IsProjOver (f i)) → IsProjOver (Sigma.desc f)) ∧
    (∀ (Y Z : Scheme.{0}) (f : Y ⟶ Sp R) (g : Z ⟶ Sp R),
      IsProjOver f → IsProjOver g → IsProjOver (pullback.fst f g ≫ f)) ∧
    ∀ I : HomogeneousIdeal (grading R N), IsClosedImmersion (vPlusι I) ∧
      Set.range (vPlusι I) = ProjectiveSpectrum.zeroLocus (grading R N) I ∧
      ∀ (A : Type) [CommRing A] (c : R →+* A) (v : Fin (N + 1) → A) (hv : Ideal.span (Set.range v) = ⊤),
        (∃ ψ : Sp A ⟶ VPlus I, ψ ≫ vPlusι I = pt c v hv) ↔ ∀ f ∈ I, eval₂ c v f = 0 := by
  refine ⟨fun A _ _ => ⟨fun v hv => ⟨pt_str _ v hv, pt_preimage_chart _ v hv, fun B _ _ ψ =>
      ⟨span_range_comp_eq_top v hv (ψ : A →+* B), ?_⟩, fun w hw => pt_eq_pt_iff _ hv hw⟩, fun h φ hφ => ?_⟩,
    fun V K _ _ _ _ _ _ c φ hφ => ⟨exists_primitive_eq c φ hφ, existsUnique_extend c φ hφ⟩,
    fun _ _ c _ _ h => isProjOver_pullback_snd c h,
    fun _ _ g _ _ h => isProjOver_comp_of_isClosedImmersion g h,
    fun _ _ _ f h => isProjOver_sigmaDesc f h, fun _ _ _ _ => isProjOver_pullback,
    fun I => ⟨inferInstance, range_vPlusι I, fun _ _ => exists_comp_vPlusι_eq_pt_iff I⟩⟩
  · rw [spMap_pt]
    congr 1
    exact ψ.comp_algebraMap
  · have : Subsingleton (CommRing.Pic A) := h.elim (fun _ => inferInstance) id
    exact exists_eq_pt _ φ hφ
end GlobalTheory.ProjSpace
