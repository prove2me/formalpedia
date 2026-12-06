-- Prove2me | solution 1 for GlobalTheory.UnramAdm.unr_subset
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:34:21.768819+00:00
-- url     : https://prove2.me/submissions/76b7280d-35e1-4f7c-8af6-355a2501a61b

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_88.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReductionSameSSOfLattices
import Definitions.hex_03.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFrobeniusGenDegreeHomToZl
import Definitions.hex_4b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleClassesPropsOfFlatCoefficient
import Definitions.hex_8c.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleQuotientOfFullRepresentation
import Theorems.hex_39.hex_9b.Thm_GlobalTheory_AdmClasses_exists_pow_smul_eq_zero
import Theorems.hex_03.hex_76.Thm_GlobalTheory_AdmLoc_twist_twCoef
import Theorems.hex_a4.hex_60.Thm_GlobalTheory_IndefiniteRowSideFullHecke_AdmissibleCharUnramified_cocycle_add
import Theorems.hex_2a.hex_6b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_AdmissibleCharUnramified_twCoef_chi_one
import Theorems.hex_2b.hex_41.Thm_GlobalTheory_UnramAdm_admissible_crystallineCharacterQuotient
import Theorems.hex_29.hex_2b.Thm_GlobalTheory_UnramAdm_exists_mu
import Theorems.hex_3e.hex_a2.Thm_GlobalTheory_UnramAdm_ext_mem
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace GlobalTheory.AdmLoc
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions TensorProduct
open Formalism.MainNotions.N (twistRep coefRep)
open Formalism.GaloisCohomology (scalRep)
open ReciprocityTheory.Def (Z1 B1 H1 d0 d1 C1)
open scoped Pointwise
section Rep
variable {O G : Type} [CommRing O] [Group G]
variable {M M' : Type} [AddCommGroup M] [Module O M] [AddCommGroup M'] [Module O M']
end Rep
end GlobalTheory.AdmLoc
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries TensorProduct Pointwise
open Formalism.MainNotions.N (twistRep coefRep)
open Formalism.GaloisCohomology (scalRep)
open ReciprocityTheory.Def (Z1 H1 H2)
noncomputable section
open GlobalTheory GlobalTheory.UnramAdm
variable {l : ℕ} [Fact l.Prime] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR) {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {n : ℕ} (emb : ZMod n → (K₀ →ₐ[Qp] LL))
    (Γ : GalData G Qp LL O) [Algebra ℤ_[l] O]
theorem solution (hR : IsTopologicalRing LL) (hO : IsDomain O) (hD : IsDiscreteValuationRing O)
    (hFr : IsFractionRing O LL) (hch : CharZero O) (hu : ¬ IsUnit ((l : ℕ) : O))
    (hfin : ∀ m : ℕ, Finite (O ⧸ Ideal.span {((l : ℕ) : O) ^ m}))
    (hcont : Continuous fun x : ℤ_[l] => algebraMap O LL (algebraMap ℤ_[l] O x)) (I : Subgroup G)
    (hgen : ∃ (F : G) (ν : G →* Multiplicative ℤ_[l]), Continuous ν ∧ (∀ σ ∈ I, ν σ = 1) ∧
      ν F = Multiplicative.ofAdd 1 ∧ (Subgroup.closure (insert F (I : Set G))).topologicalClosure = ⊤)
    {r : ℕ} (D : TopData n r) (hl : Irreducible Γ.lam) (hG : IsTopGal PD emb D Γ)
    (hsum : ∀ (T T' T'' : LocLat G Qp LL O) (U U' : ZMod n → Multiset ℤ) (e : T''.V ≃ₗ[LL] (T.V × T'.V)),
      (∀ σ x, e (T''.ρ σ x) = (T.ρ σ (e x).1, T'.ρ σ (e x).2)) → CrysWith PD emb T.ρ U →
      CrysWith PD emb T'.ρ U' → CrysWith PD emb T''.ρ (fun i => U i + U' i))
    (htw : ∀ (T : LocLat G Qp LL O) (U : ZMod n → Multiset ℤ) (θ : G →* Oˣ) (a : ZMod n → ℤ),
      CrysWith PD emb T.ρ U → IsCrysChar PD emb θ a →
      CrysWith PD emb (twistRep T.ρ (chiLL LL θ)) (fun i => (U i).map (· + a i)) ∧
      IsCrysChar PD emb θ⁻¹ (fun i => -a i))
    (hε : IsCrysChar PD emb Γ.ε (fun _ => -1))
    (hun : ∀ μ : G →* Oˣ, (Continuous fun σ => algebraMap O LL (μ σ)) → (∀ σ ∈ I, μ σ = 1) →
      IsCrysChar PD emb μ (fun _ => 0))
    (hcl : GlobalTheory.AdmClasses.ClosedClass (fun (N : Type) [AddCommGroup N] [Module O N] (π : Representation O G N) =>
      Admissible PD emb Γ D.t D.Ut π))
    (X : Type) [AddCommGroup X] [Module O X] [Finite X] (hX : Admissible PD emb Γ D.t D.Ut (coefRep (Γ.Wchi 1) X)) :
    GlobalTheory.IndefiniteRowSideFullHecke.AdmissibleCharUnramified.homModInertia Γ X I ⊆ adm PD emb Γ D.t D.Ut (Γ.Wchi 1) X := by
  rintro _ ⟨z, rfl, hz⟩
  obtain ⟨a, ha1, ha⟩ := GlobalTheory.AdmClasses.exists_pow_smul_eq_zero hl X
  have hp : Γ.lam ∣ ((l : ℕ) : O) := by
    rw [← Ideal.mem_span_singleton, ← hl.maximalIdeal_eq]
    exact hu
  have hpa := pow_dvd_pow_of_dvd hp a
  have h0 : ((l : ℕ) : O) ^ a ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : l.Prime).ne_zero)
  have hM : ∀ m : O ⊗[O] X, ((l : ℕ) : O) ^ a • m = 0 := by
    intro m
    obtain ⟨d, hd⟩ := hpa
    rw [hd, mul_smul, smul_tensor_eq_zero ha]
  obtain ⟨F, ν, hν, hI, hF, hG'⟩ := hgen
  obtain ⟨μ, w, hμ, hμI, hw, hzw⟩ := exists_mu I F ν hν hI hF hG' a ha1 hcont hM _ z.2.1.1
    (GlobalTheory.IndefiniteRowSideFullHecke.AdmissibleCharUnramified.cocycle_add Γ X z) hz
  have hf : Finite (O ⧸ Ideal.span {(((l : ℕ) : O) ^ a) ^ 2}) := by
    rw [← pow_mul]; exact hfin _
  have key : ∀ μ : G →* Oˣ, (Continuous fun g => algebraMap O LL (μ g)) → (∀ σ ∈ I, μ σ = 1) →
      (∀ g, Γ.lam ∣ (μ g : O) - 1) →
      Admissible PD emb Γ D.t D.Ut (scalRep (O ⧸ Ideal.span {(((l : ℕ) : O) ^ a) ^ 2}) (Γ.χ₁ * μ)) :=
    fun μ h1 h2 h3 => admissible_crystallineCharacterQuotient PD emb Γ D hl hG hsum htw hε μ (hun μ h1 h2) h3 (pow_ne_zero 2 h0)
  refine ⟨a, ha, ha1, z, rfl, ?_⟩
  refine ext_mem hcl _ (GlobalTheory.IndefiniteRowSideFullHecke.AdmissibleCharUnramified.twCoef_chi_one Γ X) _ hpa h0 z _ μ w
    hw _ hzw ?_ (key 1 (continuous_const (y := algebraMap O LL 1)) (fun _ _ => rfl) fun g => ⟨0, by simp⟩) (key μ hμ hμI fun g => ?_)
  · rw [twist_twCoef]
    exact hX
  · rw [hw, add_sub_cancel_left]
    exact ((dvd_pow_self _ (by omega)).trans hpa).mul_right _
