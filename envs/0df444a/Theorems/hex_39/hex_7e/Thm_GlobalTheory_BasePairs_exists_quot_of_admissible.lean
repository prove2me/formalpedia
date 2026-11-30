-- Prove2me | Theorems.hex_39.hex_7e.Thm_GlobalTheory_BasePairs_exists_quot_of_admissible
-- name    : GlobalTheory.BasePairs.exists_quot_of_admissible
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:29:03.906045+00:00
-- url     : https://prove2.me/theorems/397e2e6b-62ac-5eac-880f-a905be89e172
-- title:
--   Base Pairs: exists quot of admissible
-- statement:
--   The Base Pairs construction uses the exists quot of admissible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsQuotOfAdmissible.lean#L97-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsQuotOfAdmissible.lean#L97-L117

import Mathlib
import Definitions.hex_2c.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JSmul
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_71.hex_24.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyEquivOfSemilinear
import Definitions.hex_0d.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleOfSurjective
import Definitions.hex_88.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReductionSameSSOfLattices
import Definitions.hex_2a.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleStd
import Definitions.hex_29.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSeriesOfExact
import Definitions.hex_82.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PhiGammaLatticeFamiliesShiftInclusion
import Definitions.hex_f8.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralCyclotomicChar
import Definitions.hex_81.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsQuotOfAdmissible
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps GlobalTheory.Present Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open Formalism.MainNotions.N (twistRep coefRep)
open Formalism.GaloisCohomology (scalRep)
open scoped LaurentSeries PowerSeries Pointwise
open GlobalTheory GlobalTheory.BasePairs
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {n : ℕ} {emb : ZMod n → (K₀ →ₐ[Qp] LL)}
    {Γ : GalData G Qp LL O} {k : Type} [Field k] [Algebra O k]

theorem GlobalTheory.BasePairs.exists_quot_of_admissible (hs : Function.Surjective (algebraMap O k)) (h0 : algebraMap O k Γ.lam = 0)
    (hθ : Continuous fun g => algebraMap O LL (Γ.χ₁⁻¹ g)) {t : ℕ} {U : ZMod n → Multiset ℤ}
    (A : Ob k G) (N : Type) [AddCommGroup N] [Module O N] (π : Representation O G N)
    (e : N ≃ₗ[O] (Fin A.m → k)) (hπ : Admissible PD emb Γ t U π)
    (he : ∀ σ x, e (twistRep π Γ.χ₁⁻¹ σ x) = A.ρ σ (e x)) :
    ∃ (μ : ℕ) (T : LocLat G Qp LL O), SumFull PD emb Γ t U μ T ∧
      ∀ (C : Ob k G) (q : ↥(twLat T Γ.χ₁⁻¹ hθ).L.T →ₗ[O] (Fin C.m → k)), Onto (twLat T Γ.χ₁⁻¹ hθ) C q →
        KerIs Γ.lam q → ∃ a, IsHom C A a ∧ Function.Surjective a := by sorry
