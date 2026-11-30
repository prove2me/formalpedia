-- Prove2me | Theorems.hex_40.hex_40.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_WeightCocycle_core_be858ea49524
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_WeightCocycle_core_be858ea49524
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:09:15.634291+00:00
-- url     : https://prove2.me/theorems/40402ab1-6f20-5dc7-baad-40e5887c0629
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit Weight Cocycle core be858ea49524: P2 M Ground Theory Heights  Heights Analytic Limit Weight Cocycle core be858ea49524
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit Weight Cocycle core be858ea49524 construction uses the P2 M Ground Theory Heights  Heights Analytic Limit Weight Cocycle core be858ea49524 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PWeightCocycle.lean#L195-L275
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PWeightCocycle.lean#L195-L275

import Mathlib
import Definitions.hex_5a.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_ConvergenceStatements
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_de.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PWeightCocycle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open MeasureTheory Finset
open ReciprocityTheory.AnForm.M
noncomputable section
open GroundTheory.Heights₂.Heights.AnalyticLimit.WeightCocycle
variable {X : Type} [TopologicalSpace X]
variable [CompactSpace X] [T2Space X]

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_WeightCocycle_core_be858ea49524 {e : ℕ} (A : FinHolAtlas (e + 1) X) (a p q : LocPot X) (u v : X → ℝ)
    (ha : IsPotential A a) (hp : IsPotential A p) (hq : IsPotential A q) (hu : A.Smooth u)
    (hv : A.Smooth v) (hpu : ∀ z y, p.φ z y = a.φ z y + u y)
    (hqv : ∀ z y, q.φ z y = a.φ z y + v y) :
    (∑ k ∈ range (e + 1 + 1),
        mInt A (tupleOfList (e + 1) (List.replicate k p ++ List.replicate (e + 1 - k) a)) u) -
      (∑ k ∈ range (e + 1 + 1),
        mInt A (tupleOfList (e + 1) (List.replicate k q ++ List.replicate (e + 1 - k) a)) v) =
      ∑ k ∈ range (e + 1 + 1),
        mInt A (tupleOfList (e + 1) (List.replicate k p ++ List.replicate (e + 1 - k) q))
          (fun z => u z - v z) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«WeightCocycle».«core» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_WeightCocycle_core_be858ea49524
