-- Prove2me | solution 1 for GlobalTheory.Cusp.Cocompact.isProbabilityMeasure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T02:58:11.524697+00:00
-- url     : https://prove2.me/submissions/2dc2237c-4cac-4ad2-ac8c-a0d443dc4807

import Mathlib
import Definitions.hex_f4.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AestronglyMeasurableQuotMeasureIffLift
import Definitions.hex_8b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IntegrableOnFundamentalDomainOfCocompact
import Definitions.hex_86.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstTermOnMulLeftOfNormalizer
import Theorems.hex_be.hex_f7.Thm_GlobalTheory_Cusp_Cocompact_measure_ne_top

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set GlobalTheory.AutomorphicL2Unitary
open scoped ENNReal Pointwise
noncomputable section
open GlobalTheory GlobalTheory.Cusp
variable {G : Type} [Group G] [TopologicalSpace G] (Γ N : Subgroup G)
variable [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [DiscreteTopology Γ]
  [LocallyCompactSpace N]
variable {Γ N} {φ ψ : G → ℂ} {μ : Measure N} {𝓕 : Set N}
open GlobalTheory.Cusp.Cocompact
variable (hc : Cocompact Γ N)
include hc
namespace GlobalTheory.Cusp.Cocompact
theorem _root_.solution : IsProbabilityMeasure (probMeasure Γ N) :=
  ⟨ENNReal.inv_mul_cancel (NeZero.ne _) (by
    rw [quotMeasure_univ (isFundamentalDomain_stdDom _ _)]; exact hc.measure_ne_top (isFundamentalDomain_stdDom _ _))⟩
end GlobalTheory.Cusp.Cocompact
