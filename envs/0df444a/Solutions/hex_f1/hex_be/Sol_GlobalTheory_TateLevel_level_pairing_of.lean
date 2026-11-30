-- Prove2me | solution 1 for GlobalTheory.TateLevel.level_pairing_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T05:58:27.613802+00:00
-- url     : https://prove2.me/submissions/136f7d35-b761-4c65-b1e2-9c8f05cedba8

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_e3.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamificationTwoAndConjugationAtQAndD
import Definitions.hex_76.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeDualPairingCyclotomic
import Definitions.hex_c1.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemOfForallAnnihilatorAnnihilatorFieldModInteger
import Definitions.hex_32.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TateH2PeriodDatum
import Definitions.hex_74.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TatePairingLatticeQuotientsNondegenerate
import Definitions.hex_b7.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TatePairingLatticeLevelPrimePow
import Theorems.hex_f2.hex_77.Thm_GlobalTheory_TateLevel_exists_level_pow
import Theorems.hex_28.hex_fb.Thm_GlobalTheory_TateLevel_level_pairing_abstract
import Theorems.hex_57.hex_81.Thm_GlobalTheory_TateLevel_nondeg_transfer
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_2e.hex_54.Thm_GlobalTheory_TateFin_actQ_locallyConstant
import Theorems.hex_6c.hex_de.Thm_GlobalTheory_TateFin_mem_pow_smul_top


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
open GlobalTheory GlobalTheory.TateLevel
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR] [TopologicalSpace Qp]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    {O : Type} [CommRing O] [Algebra O LL]
namespace GlobalTheory.TateLevel
theorem _root_.solution (hG : GoodO (Qp := Qp) LL O)
    (L1 : Lattice (O := O) (charRep (cycLL PD LL)))
    (hL1 : L1.T = LinearMap.range (Algebra.linearMap O LL))
    (A A' : GRep G Qp LL O) (LA : Lattice (O := O) A.ρ) (LA' : Lattice (O := O) A'.ρ)
    (m : A.V →ₗ[LL] A'.V →ₗ[LL] LL) (hd : IsDualLat1 PD LA LA' m)
    (e0 : Nonempty (ReciprocityTheory.Def.H2 (repD L1) (⊤ : Submodule O (LL ⧸ L1.T)) ≃ₗ[O] (LL ⧸ L1.T)))
    (hnd : ∀ (ϖ : O), Irreducible ϖ → ∀ (n : ℕ)
      (hI : StableSub LA (Ideal.span {ϖ ^ n} • ⊤ : Submodule O ↥LA.T))
      (hI' : StableSub LA' (Ideal.span {ϖ ^ n} • ⊤ : Submodule O ↥LA'.T)),
      ∀ c ∈ quotientCocycles LA _ hI, (∀ c' ∈ quotientCocycles LA' _ hI', CobO PD L1 (fun x => (algebraMap O LL ϖ)⁻¹ ^ n *
        m (Formalism.MainNotions.LocalSituation.liftQ LA _ (c x.1)) (A'.ρ x.1 (Formalism.MainNotions.LocalSituation.liftQ LA' _ (c' x.2))))) →
        c ∈ BQ LA _ hI)
    (l : ℕ) (hlL : ((l : ℕ) : LL) ≠ 0) (r : ℕ)
    (hI : StableSub LA (Ideal.span {((l : ℕ) : O) ^ r} • ⊤ : Submodule O ↥LA.T))
    (hI' : StableSub LA' (Ideal.span {((l : ℕ) : O) ^ r} • ⊤ : Submodule O ↥LA'.T)) :
    ∃ β : QuotientCohomology LA' _ hI' →ₗ[O] QuotientCohomology LA _ hI →ₗ[O] (LL ⧸ LinearMap.range (Algebra.linearMap O LL)),
      (∀ c, (∀ y, β y c = 0) → c = 0) ∧
      ∀ (d : ↥(latticeCocycles LA)) (h : redT LA _ d ∈ quotientCocycles LA _ hI) (c' : ↥(quotientCocycles LA' _ hI')),
        β (Submodule.Quotient.mk c') (Submodule.Quotient.mk ⟨redT LA _ d, h⟩) = 0 →
        CobO PD L1 (cupLD LA' m (d : G → A.V) (fun g => (Submodule.Quotient.mk
          ((((l : ℕ) : LL) ^ r)⁻¹ • Formalism.MainNotions.LocalSituation.liftQ LA' _ ((c' : G → ↥LA'.T ⧸
            (Ideal.span {((l : ℕ) : O) ^ r} • ⊤ : Submodule O ↥LA'.T)) g)) : A'.V ⧸ LA'.T))) := by
  obtain ⟨⟨hO, hDVR, hFr⟩, -, -, htr, hopen⟩ := hG
  haveI := hO
  haveI := hDVR
  haveI := hFr
  haveI := htr
  have hlm : algebraMap O LL ((l : ℕ) : O) = ((l : ℕ) : LL) := map_natCast _ _
  have hl0 : ((l : ℕ) : O) ≠ 0 := fun h => hlL (by rw [← hlm, h, map_zero])
  have hsinv : (algebraMap O LL ((l : ℕ) : O))⁻¹ ^ r = (((l : ℕ) : LL) ^ r)⁻¹ := by
    rw [hlm, inv_pow]
  have hTT : ∀ x ∈ LA.T, ∀ y ∈ LA'.T, m x y ∈ L1.T := fun x hx y hy => by
    obtain ⟨a, ha⟩ := (hd.2 y).1 hy x hx
    rw [hL1, ha]
    exact ⟨a, rfl⟩
  have hsI : ∀ t ∈ (Ideal.span {((l : ℕ) : O) ^ r} • ⊤ : Submodule O ↥LA.T), ∀ y ∈ LA'.T,
      (((l : ℕ) : LL) ^ r)⁻¹ * m (t : A.V) y ∈ L1.T := by
    intro t ht y hy
    have h1 := (GlobalTheory.TateFin.mem_pow_smul_top (LL := LL) LA.T hl0 r t).1 ht
    rw [hsinv] at h1
    have h2 := hTT _ h1 y hy
    rwa [map_smul, LinearMap.smul_apply, smul_eq_mul] at h2
  have hsI' : ∀ x ∈ LA.T, ∀ t ∈ (Ideal.span {((l : ℕ) : O) ^ r} • ⊤ : Submodule O ↥LA'.T),
      (((l : ℕ) : LL) ^ r)⁻¹ * m x (t : A'.V) ∈ L1.T := by
    intro x hx t ht
    have h1 := (GlobalTheory.TateFin.mem_pow_smul_top (LL := LL) LA'.T hl0 r t).1 ht
    rw [hsinv] at h1
    have h2 := hTT x hx _ h1
    rwa [map_smul, smul_eq_mul] at h2
  have hlc' := fun y => GlobalTheory.TateFin.actQ_locallyConstant hopen A' LA' hl0 r hI' y
  refine (exists_level_pow (LL := LL) (pow_ne_zero r hl0)).elim fun ϖ h1 => h1.elim fun n h2 =>
    h2.elim fun u h3 => ?_
  have hsu := h3.2.2
  rw [map_pow, hlm] at hsu
  exact level_pairing_abstract L1 hL1 hd _ _ _ hsI hsI' hI hI' hlc'
    (e0.some.trans (Submodule.quotEquivOfEq _ _ hL1))
    (nondeg_transfer L1 m _ _ h3.2.1 _ _ u hsu (hnd ϖ h3.1 n) hI hI')
end GlobalTheory.TateLevel
