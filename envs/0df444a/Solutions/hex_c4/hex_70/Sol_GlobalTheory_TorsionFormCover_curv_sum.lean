-- Prove2me | solution 1 for GlobalTheory.TorsionFormCover.curv_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:12:35.81164+00:00
-- url     : https://prove2.me/submissions/d063e288-14f8-4931-b489-db03bbc076bd

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_ab.hex_be.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAddFundamentalDomainLatticeDomain
import Definitions.hex_e7.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteQuotientOfIsLatLeStatement
import Definitions.hex_ac.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainIntegralRatioStatement
import Definitions.hex_60.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainIntegralFinsetSumStatement
import Definitions.hex_b6.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralZeroOfTwistedPeriodicStatement
import Definitions.hex_ab.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSectionTwistDecompositionStatement
import Definitions.hex_f3.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnFinsetLinearStatement
import Definitions.hex_83.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableAtSuperconnFibreStatement
import Definitions.hex_09.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SetIntegralFinsetSumOfPeriodic
import Theorems.hex_37.hex_7a.Thm_GlobalTheory_TorsionFormCover_superconn_finset_sum
import Theorems.hex_7a.hex_4f.Thm_GlobalTheory_TorsionFormCover_differentiableAt_superconn
import Theorems.hex_6b.hex_42.Thm_GlobalTheory_mem_prodLpLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.mem_prodLpLattice



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped Real ContDiff
open GlobalTheory GlobalTheory.TorsionFormCover
namespace GlobalTheory.TorsionFormCover
theorem _root_.solution {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {g n : ℕ} {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ} {h : Pt E g → ℝ}
    (hτ : IsPeriodMap B τ) (hh : ContDiffOn ℝ ∞ h (cov B g)) (hpos : ∀ P ∈ cov B g, 0 < h P)
    (β : Fin n → E) (b : E) (hb : b ∈ B) (u : ℝ) {ι : Type} (s : Finset ι) (a : ι → ℂ)
    (f : ι → (Fin g → ℂ) → Ext (n + n + g)) (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i))
    (z : Fin g → ℂ) :
    curv τ h β b u (fun y => ∑ i ∈ s, a i • f i y) z = ∑ i ∈ s, a i • curv τ h β b u (f i) z := by
  unfold curv
  have inner : (superconn τ h β u fun P : Pt E g => ∑ i ∈ s, a i • f i P.2) =
      fun P => ∑ i ∈ s, a i • superconn τ h β u (fun Q : Pt E g => f i Q.2) P := by
    funext P
    exact superconn_finset_sum τ h β u s a (fun i Q => f i Q.2) P fun i hi =>
      ((hf i hi).differentiable (by simp)).differentiableAt.comp P differentiableAt_snd
  rw [inner]
  exact superconn_finset_sum τ h β u s a (fun i => superconn τ h β u fun Q : Pt E g => f i Q.2) (b, z)
    fun i hi => differentiableAt_superconn hτ hh hpos β u (f i) (hf i hi) b hb z
end GlobalTheory.TorsionFormCover
