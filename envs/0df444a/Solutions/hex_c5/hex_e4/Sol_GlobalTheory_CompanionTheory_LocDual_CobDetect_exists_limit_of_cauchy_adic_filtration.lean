-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocDual.CobDetect.exists_limit_of_cauchy_adic_filtration
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T00:10:40.356258+00:00
-- url     : https://prove2.me/submissions/d2b62900-b51f-466b-84ec-84216ef066e5

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d3.hex_f9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ChainRows
import Definitions.hex_f9.hex_33.Def_Development_AutomorphicSpectrum_Definitions_NonGaloisLines_TopLine
import Definitions.hex_7a.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_GoodOAdicCompleteCompactBasisStatement
import Definitions.hex_4c.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIntegralOfNormLeOne
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_64.hex_d9.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsMore
import Definitions.hex_e1.hex_37.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_ExistsLimitOfCauchyAdicFiltration
import Theorems.hex_7c.hex_c5.Thm_GlobalTheory_CompanionTheory_LocDual_CobDetect_lim_O
import Theorems.hex_74.hex_bf.Thm_GlobalTheory_CompanionTheory_LocDual_CobDetect_eT_mem_pw_iff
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocDual GlobalTheory.CompanionTheory.LocDual.CobDetect
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] {O : Type} [CommRing O] [Algebra O LL]
variable {PD} (L1 : WeaklyAdmissibleFiltrations.Lattice (O := O) (charRep (cycLL PD LL)))
namespace GlobalTheory.CompanionTheory.LocDual.CobDetect
theorem _root_.solution (hT : L1.T = LinearMap.range (Algebra.linearMap O LL))
    (hinj : Function.Injective (algebraMap O LL)) (ϖ : O) (hc : IsAdicComplete (Ideal.span {ϖ}) O)
    (a : ℕ → ↥L1.T) (h : ∀ n, a (n + 1) - a n ∈ pw L1 ϖ n) :
    ∃ b, ∀ n, b - a n ∈ pw L1 ϖ n := by
  set e := eT L1 hT hinj with he
  obtain ⟨b, hb⟩ := lim_O ϖ hc (fun n => e.symm (a n)) fun n => by
    rw [← eT_mem_pw_iff L1 hT hinj, ← he, map_sub, e.apply_symm_apply, e.apply_symm_apply]
    exact h n
  refine ⟨e b, fun n => ?_⟩
  have h1 := (eT_mem_pw_iff L1 hT hinj ϖ n _).2 (hb n)
  rwa [← he, map_sub, e.apply_symm_apply] at h1
end GlobalTheory.CompanionTheory.LocDual.CobDetect
