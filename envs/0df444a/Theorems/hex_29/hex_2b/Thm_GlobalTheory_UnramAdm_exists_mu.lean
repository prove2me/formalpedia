-- Prove2me | Theorems.hex_29.hex_2b.Thm_GlobalTheory_UnramAdm_exists_mu
-- name    : GlobalTheory.UnramAdm.exists_mu
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:48:54.681656+00:00
-- url     : https://prove2.me/theorems/292b9e33-1676-59b4-9bb0-a16cd2170c81
-- title:
--   Unram Adm: exists mu
-- statement:
--   The Unram Adm construction uses the exists mu property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdmissibleQuotientOfFullRepresentation.lean#L406-L465
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdmissibleQuotientOfFullRepresentation.lean#L406-L465

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_88.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReductionSameSSOfLattices
import Definitions.hex_03.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFrobeniusGenDegreeHomToZl
import Definitions.hex_4b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleClassesPropsOfFlatCoefficient
import Definitions.hex_8c.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleQuotientOfFullRepresentation
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.UnramAdm.exists_mu {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (I : Subgroup G) (F : G)
    (ν : G →* Multiplicative ℤ_[l]) (hν : Continuous ν) (hI : ∀ σ ∈ I, ν σ = 1) (hF : ν F = Multiplicative.ofAdd 1)
    (hG : (Subgroup.closure (insert F (I : Set G))).topologicalClosure = ⊤) (a : ℕ) (ha : 1 ≤ a)
    {O LL : Type} [CommRing O] [Field LL] [Algebra O LL] [Algebra ℤ_[l] O] [TopologicalSpace LL]
    (hcont : Continuous fun x : ℤ_[l] => algebraMap O LL (algebraMap ℤ_[l] O x))
    {M : Type} [AddCommGroup M] [Module O M] (hM : ∀ m : M, ((l : ℕ) : O) ^ a • m = 0) (z : G → M)
    (hz : IsLocallyConstant z) (hm : ∀ g h, z (g * h) = z g + z h) (hzI : ∀ g ∈ I, z g = 0) :
    ∃ (μ : G →* Oˣ) (w : G → O), (Continuous fun g => algebraMap O LL (μ g)) ∧ (∀ σ ∈ I, μ σ = 1) ∧
      (∀ g, (μ g : O) = 1 + ((l : ℕ) : O) ^ a * w g) ∧ ∀ g, z g = w g • z F := by sorry
