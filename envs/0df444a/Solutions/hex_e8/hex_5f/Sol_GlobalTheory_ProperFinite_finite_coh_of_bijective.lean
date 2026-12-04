-- Prove2me | solution 1 for GlobalTheory.ProperFinite.finite_coh_of_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T08:01:02.66949+00:00
-- url     : https://prove2.me/submissions/1cec3348-e5f5-4207-9e3b-df5f77bc59da

import Mathlib
import Definitions.hex_53.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPowVanishingIdealLeAnnihilator
import Definitions.hex_95.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechModulesFunctorShortExactOfIsAffineOpen
import Definitions.hex_37.hex_28.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_HigherDirectImagesVanishOfIsAffineHom
import Definitions.hex_24.hex_48.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallySubsingletonCohTwistZOfIsProjOver
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_0c.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteCohOfForallModification
import Theorems.hex_98.hex_29.Thm_GlobalTheory_QCoh_app_surjective_of_epi_of_isAffineOpen
import Theorems.hex_bb.hex_25.Thm_P2M_GlobalTheory_cohOn_forall_finite__9ed7f3adb97b
import Theorems.hex_04.hex_1c.Thm_P2M_GlobalTheory_cohOn_forall_finite__c3d9f8ce7a16
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.QCoh GlobalTheory.Twist
open GlobalTheory GlobalTheory.ProperFinite
variable {X X' : Scheme.{0}}
namespace GlobalTheory.ProperFinite
theorem _root_.solution [IsLocallyNoetherian X] (R : Type) [CommRing R] [IsNoetherianRing R]
    [Algebra R Γ(X, ⊤)]
    (ih : ∀ E : X.Modules, IsFiniteQC E → VanishesSomewhere E → ∀ p, Module.Finite R (coh E p))
    {F G : X.Modules} [IsFiniteQC F] [IsFiniteQC G] (φ : F ⟶ G) {W : X.Opens} (hW : (W : Set X).Nonempty)
    (hφ : ∀ V ≤ W, IsAffineOpen V → Function.Bijective (φ.app V)) (hG : ∀ p, Module.Finite R (coh G p)) :
    ∀ p, Module.Finite R (coh F p) := by
  let ψ : F ⟶ kernel (cokernel.π φ) := Abelian.factorThruImage φ
  have hψ : ψ ≫ kernel.ι _ = φ := Abelian.image.fac φ
  have : Epi ψ := inferInstanceAs (Epi (Abelian.factorThruImage φ))
  have h₂ : (ShortComplex.mk (kernel.ι (cokernel.π φ)) (cokernel.π φ) (kernel.condition _)).ShortExact :=
    { exact := ShortComplex.exact_kernel _ }
  have h₁ : (ShortComplex.mk (kernel.ι ψ) ψ (kernel.condition _)).ShortExact :=
    { exact := ShortComplex.exact_kernel _ }
  have hC := ih (cokernel φ) inferInstance ⟨W, hW, fun V hV ha => by
    refine subsingleton_of_forall_eq 0 fun c => ?_
    obtain ⟨g, rfl⟩ := app_surjective_of_epi_of_isAffineOpen (cokernel.π φ) ha c
    obtain ⟨f, rfl⟩ := (hφ V hV ha).2 g
    change (φ ≫ cokernel.π φ).app V f = 0
    rw [cokernel.condition]
    rfl⟩
  have hK := ih (kernel ψ) inferInstance ⟨W, hW, fun V hV ha => by
    refine subsingleton_of_forall_eq 0 fun c => injective_kernel_ι_app ψ V ((hφ V hV ha).1 ?_)
    change (kernel.ι ψ ≫ φ).app V c = (kernel.ι ψ ≫ φ).app V 0
    rw [show kernel.ι ψ ≫ φ = 0 from (congrArg (_ ≫ ·) hψ.symm).trans (by rw [kernel.condition_assoc, zero_comp])]
    rfl⟩
  exact cohOn.forall_finite₂ R h₁ ⊤ hK (cohOn.forall_finite₁ R h₂ ⊤ hG hC)
end GlobalTheory.ProperFinite
