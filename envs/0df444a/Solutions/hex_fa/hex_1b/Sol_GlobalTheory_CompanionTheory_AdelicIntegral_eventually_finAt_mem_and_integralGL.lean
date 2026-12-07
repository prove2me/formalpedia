-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AdelicIntegral.eventually_finAt_mem_and_integralGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:43:28.067571+00:00
-- url     : https://prove2.me/submissions/98953385-6925-4b70-8145-8085563ae43c

import Mathlib
import Definitions.hex_50.hex_6b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_ConstantTermModerateGrowth
import Definitions.hex_ba.hex_80.Def_GroundTheory_AutomorphicForms_ReductionFinite
import Definitions.hex_ed.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EventuallyFinAtMemAndIntegralGL
import Theorems.hex_8a.hex_b1.Thm_GroundTheory_Automorphic_Reduction_continuous_finAt
import Theorems.hex_d9.hex_27.Thm_GroundTheory_Automorphic_Reduction_isOpen_setOf_forall_not_mem_imp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AdelicIntegral
namespace GlobalTheory.CompanionTheory.AdelicIntegral
theorem _root_.solution :
    ∀ (S : Finset Pl) (g₀ : G2) (U : ∀ v : Pl, Set (GL (Fin 2) (Qv v))), (∀ v ∈ S, U v ∈ nhds (finAt v g₀)) →
  (∀ v ∉ S, finAt v g₀ ∈ integralGL (Qv v) 2) →
  ∀ᶠ g in nhds g₀, (∀ v ∈ S, finAt v g ∈ U v) ∧ ∀ v ∉ S, finAt v g ∈ integralGL (Qv v) 2 := by
  intro S g₀ U hU hint
  have h₁ : ∀ᶠ g in nhds g₀, ∀ v ∈ S, finAt v g ∈ U v :=
    (Filter.eventually_all_finset S).2 fun v hv =>
      (GroundTheory.Automorphic.Reduction.continuous_finAt v).continuousAt.eventually_mem (hU v hv)
  have h₂ : ∀ᶠ g in nhds g₀, ∀ v ∉ S, finAt v g ∈ integralGL (Qv v) 2 :=
    (GroundTheory.Automorphic.Reduction.isOpen_setOf_forall_not_mem_imp S).mem_nhds hint
  exact h₁.and h₂
end GlobalTheory.CompanionTheory.AdelicIntegral
