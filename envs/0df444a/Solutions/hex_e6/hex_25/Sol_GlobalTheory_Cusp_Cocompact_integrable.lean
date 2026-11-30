-- Prove2me | solution 1 for GlobalTheory.Cusp.Cocompact.integrable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T02:58:08.646249+00:00
-- url     : https://prove2.me/submissions/7b8cf042-1d87-4ad9-8c89-ac2bc7a94bd2

import Mathlib
import Definitions.hex_f4.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AestronglyMeasurableQuotMeasureIffLift
import Definitions.hex_8b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IntegrableOnFundamentalDomainOfCocompact
import Definitions.hex_86.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstTermOnMulLeftOfNormalizer
import Theorems.hex_3b.hex_b3.Thm_GlobalTheory_Cusp_leftInv_integrand
import Theorems.hex_52.hex_24.Thm_GlobalTheory_Cusp_Cocompact_integrableOn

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
theorem _root_.solution (hφ : LeftInv Γ φ) (hφc : Continuous φ) (x : G) :
    Integrable (fun q : Quot (Γ.subgroupOf N) => φ ((q.out : N) * x)) (probMeasure Γ N) := by
  have h := isFundamentalDomain_stdDom (Γ.subgroupOf N) Measure.haar
  refine Integrable.smul_measure (memLp_one_iff_integrable.1 ((memLp_quotMeasure_iff h).2 ?_))
    (ENNReal.inv_ne_top.2 (NeZero.ne _))
  rw [show lift _ (fun q : Quot (Γ.subgroupOf N) => φ ((q.out : N) * x)) = _ from
    (leftInv_integrand (N := N) hφ x).lift_descend]
  exact memLp_one_iff_integrable.2 (hc.integrableOn h hφ hφc x)
end GlobalTheory.Cusp.Cocompact
