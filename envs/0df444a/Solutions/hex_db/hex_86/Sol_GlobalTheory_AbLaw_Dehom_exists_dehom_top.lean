-- Prove2me | solution 1 for GlobalTheory.AbLaw.Dehom.exists_dehom_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:07:30.593129+00:00
-- url     : https://prove2.me/submissions/9b9c51df-2bae-4e0e-8627-6a3ab35e46ca

import Mathlib
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_57.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_ExistsAwayFracOfMemHomLoc
import Definitions.hex_df.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeTotalComplexAcyclicOfSlicesInductionOnCard
import Definitions.hex_8d.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_TwistedSectionsLocaliseToChartsStatement
import Definitions.hex_1b.hex_04.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsDehomogenisationTwistedChart
import Theorems.hex_e5.hex_7b.Thm_GlobalTheory_AbLaw_Dehom_divPow_zero
import Theorems.hex_24.hex_5b.Thm_GlobalTheory_AbLaw_Dehom_divPow_injective
import Theorems.hex_58.hex_91.Thm_GlobalTheory_AbLaw_Dehom_dehom_of
import Theorems.hex_50.hex_c7.Thm_GlobalTheory_AbLaw_Dehom_ratio_self
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.GrSum.map_of



set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry DirectSum TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbLaw
noncomputable section
open GlobalTheory GlobalTheory.AbLaw GlobalTheory.AbLaw.Dehom
open SecOn
variable {Y : Scheme.{0}} {M H : LB Y} {V : Y.Opens}
variable {R : Type} [CommRing R] (f : Y ⟶ Spec (CommRingCat.of R)) {ι : Type} (s : ι → LB.Sec H)
  (hx : OperatorsCommute (ι := ι) (A := fun t => SecOnR f (tw M H t) V)
    fun i t => SecOnR.mulSec f M t (s i) V)
  (i : ι) (h : V ≤ nonzeroLocus (s i)) (r : ι → Γ(Y, V))
  (hr : ∀ j k, rs Y (inf_le_right : V ⊓ H.U k ≤ H.U k) ((s j).f k) =
    rs Y (inf_le_left : V ⊓ H.U k ≤ V) (r j) * rs Y (inf_le_right : V ⊓ H.U k ≤ H.U k) ((s i).f k))
namespace GlobalTheory.AbLaw.Dehom
theorem _root_.solution
    (hx : ∀ V : Y.Opens, OperatorsCommute (ι := ι) (A := fun t => SecOnR f (tw M H t) V)
      fun i t => SecOnR.mulSec f M t (s i) V)
    (i : ι) (h : V ≤ nonzeroLocus (s i)) (r : ι → Γ(Y, V))
    (hr : ∀ j k, rs Y (inf_le_right : V ⊓ H.U k ≤ H.U k) ((s j).f k) =
      rs Y (inf_le_left : V ⊓ H.U k ≤ V) (r j) *
        rs Y (inf_le_right : V ⊓ H.U k ≤ H.U k) ((s i).f k))
    (h₁ : ∀ (t : ℤ) (a : SecOnR f (tw M H t) ⊤), SecOnR.restrict f _ (le_top : V ≤ ⊤) a = 0 →
      ∃ k : ℕ, xProd R {i} ^ k • GrSum.of (hx ⊤) t a = 0)
    (h₂ : ∀ (t : ℤ) (y : SecOnR f (tw M H t) V), ∃ (k : ℕ) (t' : ℤ) (a : SecOnR f (tw M H t') ⊤),
      GrSum.of (hx V) t' (SecOnR.restrict f _ le_top a) = xProd R {i} ^ k • GrSum.of (hx V) t y) :
    ∃ ε : GrSum (hx ⊤) →ₛₗ[MvPolynomial.eval₂Hom (cst f V) r] SecOn (tw M H 0) V,
      Function.Surjective ε ∧
      (∀ n, ∀ y ∈ GrSum.grading (hx ⊤) n, ε y = 0 →
        ∃ k : ℕ, (MvPolynomial.X i : MvPolynomial ι R) ^ k • y = 0) ∧
      ∀ a : SecOn (tw M H 0) ⊤,
        ε (GrSum.of (hx ⊤) 0 (SecOnR.of f _ ⊤ a)) = SecOn.restrict _ le_top a := by
  have hp : xProd R {i} = MvPolynomial.X i := Finset.prod_singleton _ _
  rw [hp] at h₁ h₂
  have hi := ratio_self s i h r hr
  obtain ⟨ρ, hρ⟩ : ∃ ρ : GrSum (hx ⊤) →ₗ[MvPolynomial ι R] GrSum (hx V), ∀ t a,
      ρ (GrSum.of (hx ⊤) t a) = GrSum.of (hx V) t (SecOnR.restrict f _ le_top a) :=
    ⟨_, GrSum.map_of (hx ⊤) (hx V) (fun t => SecOnR.restrict f (tw M H t) le_top) fun j t a =>
      (SecOn.mulSec_restrict (s j) le_top a).symm⟩
  let ε : GrSum (hx ⊤) →ₛₗ[MvPolynomial.eval₂Hom (cst f V) r] SecOnR f (tw M H 0) V :=
    (dehom f s (hx V) i h r hr).comp ρ
  have hε (t : ℤ) (a : SecOnR f (tw M H t) ⊤) : ε (GrSum.of (hx ⊤) t a) =
      dehom f s (hx V) i h r hr (GrSum.of (hx V) t (SecOnR.restrict f _ le_top a)) := by
    rw [← hρ]
    exact LinearMap.comp_apply _ _ _
  have s₁ : Function.Surjective ε := fun y => by
    obtain ⟨k, t, a, e⟩ := h₂ 0 y
    refine ⟨GrSum.of (hx ⊤) t a, (hε t a).trans ?_⟩
    rw [e, map_smulₛₗ, map_pow, MvPolynomial.eval₂Hom_X', hi, one_pow, one_smul, dehom_of]
    exact divPow_zero (s i) h y
  have s₂ : ∀ n, ∀ y ∈ GrSum.grading (hx ⊤) n, ε y = 0 →
      ∃ k : ℕ, (MvPolynomial.X i : MvPolynomial ι R) ^ k • y = 0 := by
    rintro n _ ⟨a, rfl⟩ ha
    rw [hε, dehom_of] at ha
    exact h₁ n a ((map_eq_zero_iff _ (divPow_injective (s i) h n)).1 ha)
  have s₃ (a : SecOnR f (tw M H 0) ⊤) :
      ε (GrSum.of (hx ⊤) 0 a) = SecOnR.restrict f _ le_top a := by
    rw [hε, dehom_of]
    exact divPow_zero (s i) h _
  exact ⟨ε, s₁, s₂, s₃⟩
end GlobalTheory.AbLaw.Dehom
