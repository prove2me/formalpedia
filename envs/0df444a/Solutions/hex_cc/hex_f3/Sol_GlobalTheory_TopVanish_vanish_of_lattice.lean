-- Prove2me | solution 1 for GlobalTheory.TopVanish.vanish_of_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T06:03:22.713625+00:00
-- url     : https://prove2.me/submissions/cfdedac1-ba42-4e95-b48c-ed6859af0e74

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_89.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HomToCharacterLineEqZeroStatement
import Definitions.hex_f3.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousFixingSubgroupEquiv
import Definitions.hex_e7.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsOpenOfFgOfSpanEqTop
import Definitions.hex_c9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteQuotientPow
import Definitions.hex_37.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersCompleteDVR
import Definitions.hex_22.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VanishOfLattice
import Theorems.hex_3e.hex_01.Thm_GlobalTheory_TopVanish_exists_equiv
import Theorems.hex_e5.hex_f0.Thm_GlobalTheory_TopVanish_lc_reduction
import Theorems.hex_8f.hex_23.Thm_GlobalTheory_TopVanish_vanish_of_model
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries TensorProduct
open Formalism.MainNotions.N (twistRep coefRep GoodO)
open GlobalTheory GlobalTheory.TopVanish
namespace GlobalTheory.TopVanish
theorem _root_.solution (hT : Formalism.GaloisCohomology.LocalTateDualityK) {l : ℕ} [Fact l.Prime] (K : FinExt l) {LL O k : Type}
    [Field LL] [Algebra ℚ_[l] LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL] [Field k] [Finite k]
    [CharP k l] [Algebra O k] (hO : GoodO (Qp := ℚ_[l]) LL O) (Γ : GalData ↥(GK K) ℚ_[l] LL O) (hlam : Γ.lam ≠ 0)
    (hχ : Continuous fun g => algebraMap O LL (Γ.χ₁ g)) (A : Ob k ↥(GK K))
    (q : ↥Γ.T₀.L.T →ₗ[O] (Fin A.m → k)) (hq : Function.Surjective q) (hk : KerIs Γ.lam q)
    (hqρ : ∀ σ x, q (twistRep Γ.W₀ Γ.χ₁⁻¹ σ x) = A.ρ σ (q x)) (ω : ↥(GK K) →* kˣ)
    (hω : ∀ g, (ω g : k) = ((Formalism.GaloisCohomology.cycK l K.1 1 (K.1.fixingSubgroupEquiv g) : ZMod (l ^ 1)).val : k))
    (h : ∀ e : ℤ, -1 ≤ e → e < 1 → ∀ (A₁ : Ob k ↥(GK K)) (j : (Fin A₁.m → k) →ₗ[k] (Fin A.m → k))
      (p : (Fin A₁.m → k) →ₗ[k] (Fin 1 → k)), IsHom A₁ A j → Function.Injective j →
      IsHom A₁ (chr (ω ^ (-e))) p → p = 0) :
    (GlobalTheory.IndefiniteRowSideFullHecke.InvariantsVanishing.resRep Γ).invariants = ⊥ ∧ Subsingleton (ReciprocityTheory.Def.H2 (GlobalTheory.IndefiniteRowSideFullHecke.InvariantsVanishing.resRep Γ) ⊤) := by
  obtain ⟨E, hE, hs⟩ := exists_equiv q hq hk
  have hE' : ∀ g m, E (GlobalTheory.IndefiniteRowSideFullHecke.InvariantsVanishing.resRep Γ g m) = A.ρ g (E m) := fun g m => by
    obtain ⟨x, rfl⟩ := hs m
    rw [coefRep_tmul, hE, hE, hqρ]
  refine vanish_of_model hT K _ (fun m => ?_) A E.toAddEquiv hE' ω hω h
  obtain ⟨x, rfl⟩ := hs m
  have hχ' : Continuous fun g => algebraMap O LL (Γ.χ₁⁻¹ g) := by
    refine (hχ.comp continuous_inv).congr fun g => ?_
    rw [Function.comp_apply, map_inv, MonoidHom.inv_apply]
  have h1 := lc_reduction hO (twLat Γ.T₀ Γ.χ₁⁻¹ hχ') hlam q hk x
  refine IsLocallyConstant.desc _ E ?_ E.injective
  have h2 : (E ∘ fun g => GlobalTheory.IndefiniteRowSideFullHecke.InvariantsVanishing.resRep Γ g (x ⊗ₜ 1)) =
      fun g => q (latRep (twLattice Γ.T₀.L Γ.χ₁⁻¹) g x) := funext fun g => by
    rw [Function.comp_apply, coefRep_tmul, hE, latRep_twLattice]
  exact h2 ▸ h1
end GlobalTheory.TopVanish
