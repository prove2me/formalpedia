-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GrowthOfInvariants.growth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:17:14.668139+00:00
-- url     : https://prove2.me/submissions/24cfe0e3-d544-40e8-bb6d-8847a9d6937e

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d3.hex_f9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ChainRows
import Definitions.hex_f9.hex_33.Def_Development_AutomorphicSpectrum_Definitions_NonGaloisLines_TopLine
import Definitions.hex_7a.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_GoodOAdicCompleteCompactBasisStatement
import Definitions.hex_87.hex_4e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsSmulMemBis
import Definitions.hex_d3.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_GrowthGaloisInvariantsModPrimePowerLattice
import Theorems.hex_40.hex_b0.Thm_GlobalTheory_CompanionTheory_GrowthOfInvariants_card_quot_pow
import Theorems.hex_29.hex_8c.Thm_GlobalTheory_CompanionTheory_GrowthOfInvariants_card_le_of_fibers
import Theorems.hex_11.hex_5b.Thm_GlobalTheory_CompanionTheory_GrowthOfInvariants_finite_quot_smul_top
import Theorems.hex_ca.hex_2f.Thm_GlobalTheory_CompanionTheory_GrowthOfInvariants_card_quot_free
import Theorems.hex_60.hex_a8.Thm_GlobalTheory_CompanionTheory_GrowthOfInvariants_finite_quot_pow
import Theorems.hex_c0.hex_41.Thm_GlobalTheory_CompanionTheory_GrowthOfInvariants_exists_equiv_fixT
import Theorems.hex_2b.hex_e7.Thm_GlobalTheory_CompanionTheory_GrowthOfInvariants_connW_eq_zero_iff
import Theorems.hex_57.hex_1e.Thm_GlobalTheory_CompanionTheory_GrowthOfInvariants_finite_range_connW
import Theorems.hex_2f.hex_b6.Thm_GlobalTheory_CompanionTheory_GrowthOfInvariants_phi_injective
import Theorems.hex_ac.hex_8d.Thm_GlobalTheory_CompanionTheory_GrowthOfInvariants_smul_inv_smul_tower
import Theorems.hex_a7.hex_93.Thm_GlobalTheory_CompanionTheory_GrowthOfInvariants_lift_mem_coW
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module GlobalTheory.CompanionTheory.LocDual
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GrowthOfInvariants
variable {G : Type} [Group G] [TopologicalSpace G] {Qp LL O : Type} [Field Qp] [Field LL]
  [Algebra Qp LL] [CommRing O] [Algebra O LL] [TopologicalSpace LL]
  (A : GRep G Qp LL O) (LA : Lattice (O := O) A.ρ)
namespace GlobalTheory.CompanionTheory.GrowthOfInvariants
theorem _root_.solution [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O LL]
    (hfin : Module.Finite O (LatticeCohomology LA)) {ϖ : O} (hϖ : Irreducible ϖ)
    (hq : Finite (O ⧸ Ideal.span {ϖ})) :
    ∃ C : ℕ, ∀ (r : ℕ) (hI : StableSub LA (Ideal.span {ϖ ^ r} • ⊤ : Submodule O ↥LA.T)),
      Nat.card (O ⧸ Ideal.span {ϖ}) ^ (r * finrank LL ↥(H0V A.ρ)) ≤
        Nat.card {x : ↥LA.T ⧸ (Ideal.span {ϖ ^ r} • ⊤ : Submodule O ↥LA.T) // ∀ g, actQ LA _ hI g x = x} ∧
      Nat.card {x : ↥LA.T ⧸ (Ideal.span {ϖ ^ r} • ⊤ : Submodule O ↥LA.T) // ∀ g, actQ LA _ hI g x = x} ≤
        C * Nat.card (O ⧸ Ideal.span {ϖ}) ^ (r * finrank LL ↥(H0V A.ρ)) := by
  haveI hR := finite_range_connW A LA hfin hϖ hq
  refine ⟨Nat.card ↥(LinearMap.range (connW A LA)), fun r hI => ?_⟩
  have ha : ϖ ^ r ≠ 0 := pow_ne_zero r hϖ.ne_zero
  obtain ⟨e⟩ := exists_equiv_fixT A LA
  haveI : Finite (O ⧸ (Ideal.span {ϖ ^ r} : Ideal O)) := finite_quot_pow hϖ.ne_zero hq r
  haveI : Module.Finite O ↥LA.T := Module.Finite.iff_fg.mpr LA.fg
  haveI : Module.Finite O ↥(fixT A LA) := Module.Finite.equiv e.symm
  haveI hTI := finite_quot_smul_top (M := ↥LA.T) (Ideal.span {ϖ ^ r} : Ideal O)
  haveI hE := finite_quot_smul_top (M := ↥(fixT A LA)) (Ideal.span {ϖ ^ r} : Ideal O)
  have hcE : Nat.card (↥(fixT A LA) ⧸ (Ideal.span {ϖ ^ r} • ⊤ : Submodule O ↥(fixT A LA))) =
      Nat.card (O ⧸ Ideal.span {ϖ}) ^ (r * finrank LL ↥(H0V A.ρ)) := by
    rw [card_quot_free e, card_quot_pow ϖ hϖ.ne_zero r, pow_mul]
  have hcQ : Nat.card {x : ↥LA.T ⧸ (Ideal.span {ϖ ^ r} • ⊤ : Submodule O ↥LA.T) // ∀ g, actQ LA _ hI g x = x} =
      Nat.card ↥(fixQ A LA _ hI) := rfl
  rw [hcQ, ← hcE]
  constructor
  · exact Nat.card_le_card_of_injective _ (phi_injective A LA ha hI)
  · let I : Submodule O ↥LA.T := Ideal.span {ϖ ^ r} • ⊤
    let sec : (↥LA.T ⧸ I) → ↥LA.T := Function.surjInv (Submodule.mkQ_surjective I)
    have hsec : ∀ y, I.mkQ (sec y) = y := Function.surjInv_eq _
    have hlift : ∀ x : ↥(fixQ A LA I hI), ∀ g, actT LA g (sec x) - sec x ∈ I := by
      intro x g
      have h1 : actQ LA I hI g (x : ↥LA.T ⧸ I) = x := x.2 g
      have h2 : (Submodule.Quotient.mk (actT LA g (sec x)) : ↥LA.T ⧸ I) =
          Submodule.Quotient.mk (sec x) := by
        change actQ LA I hI g (I.mkQ (sec x)) = I.mkQ (sec x)
        rw [hsec]
        exact h1
      exact (Submodule.Quotient.eq I).mp h2
    let w : ↥(fixQ A LA I hI) → ↥(coW A LA) := fun x =>
      ⟨(algebraMap O LL (ϖ ^ r))⁻¹ • ((sec x : ↥LA.T) : A.V), lift_mem_coW A LA ha _ (hlift x)⟩
    refine card_le_of_fibers (fun x => (connW A LA).rangeRestrict (w x)) (phi A LA _ hI).toAddMonoidHom ?_
    intro x y hxy
    have h1 : connW A LA (w x - w y) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact congrArg Subtype.val hxy
    obtain ⟨u, hu, hcu⟩ := (connW_eq_zero_iff A LA _).mp h1
    let m0 : ↥LA.T := sec x - sec y - (ϖ ^ r) • (⟨u, hu⟩ : ↥LA.T)
    have hz : (m0 : A.V) = (ϖ ^ r) • (((w x : A.V) - (w y : A.V)) - u) := by
      change ((sec x : ↥LA.T) : A.V) - ((sec y : ↥LA.T) : A.V) - (ϖ ^ r) • u = _
      rw [smul_sub, smul_sub]
      change _ = (ϖ ^ r) • ((algebraMap O LL (ϖ ^ r))⁻¹ • ((sec x : ↥LA.T) : A.V)) -
        (ϖ ^ r) • ((algebraMap O LL (ϖ ^ r))⁻¹ • ((sec y : ↥LA.T) : A.V)) - _
      rw [smul_inv_smul_tower A ha, smul_inv_smul_tower A ha]
    have hm0 : m0 ∈ fixT A LA := by
      refine (mem_fixT A LA).mpr fun g => ?_
      have h2 : A.ρ g u - u = A.ρ g ((w x : A.V) - (w y : A.V)) - ((w x : A.V) - (w y : A.V)) :=
        congrFun hcu g
      have h3 : A.ρ g (((w x : A.V) - (w y : A.V)) - u) = ((w x : A.V) - (w y : A.V)) - u := by
        rw [sub_eq_sub_iff_add_eq_add] at h2
        rw [map_sub (A.ρ g), sub_eq_sub_iff_add_eq_add, ← h2, add_comm]
      rw [hz, (A.ρ g).map_smul_of_tower, h3]
    refine ⟨Submodule.Quotient.mk ⟨m0, hm0⟩, Subtype.ext ?_⟩
    change (x : ↥LA.T ⧸ I) - y = I.mkQ m0
    have h4 : I.mkQ ((ϖ ^ r) • (⟨u, hu⟩ : ↥LA.T)) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr (mem_span_smul_top.mpr ⟨_, rfl⟩)
    change _ = I.mkQ (sec x - sec y - (ϖ ^ r) • (⟨u, hu⟩ : ↥LA.T))
    rw [map_sub, map_sub, h4, hsec, hsec, sub_zero]
end GlobalTheory.CompanionTheory.GrowthOfInvariants
