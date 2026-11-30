-- Prove2me | Theorems.hex_24.hex_b7.Thm_ReciprocityTheory_AnForm_P_mixed_integral_inclusion_exclusion
-- name    : ReciprocityTheory.AnForm.P.mixed_integral_inclusion_exclusion
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T02:24:25.646639+00:00
-- url     : https://prove2.me/theorems/24b7defd-6a1c-45fb-b4e8-c35ad1e76824
-- title:
--   P: mixed integral inclusion exclusion
-- statement:
--   The P construction uses the mixed integral inclusion exclusion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/MixedIntegralInclusionExclusion.lean#L57-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/MixedIntegralInclusionExclusion.lean#L57-L80

import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
import Definitions.hex_b7.hex_5b.Def_ReciprocityTheory_AnalyticForms_LeviForms_MixedIntegralInclusionExclusion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.P
open MeasureTheory ReciprocityTheory.AnForm.M FinHolAtlas Filter Topology
open scoped ContDiff
noncomputable section

theorem ReciprocityTheory.AnForm.P.mixed_integral_inclusion_exclusion : ∀ {e : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] (A : FinHolAtlas e X)
    (Θ : LocPot X) (P : Fin e → LocPot X), IsPotential A Θ → (∀ i, IsPotential A (P i)) →
    ∀ g : X → ℝ, Continuous g →
      mInt A (fun i => P i + Θ.rsmul (-1)) g =
        ∑ S : Finset (Fin e), (-1 : ℝ) ^ (e - S.card) *
          mInt A (fun i => if i ∈ S then P i else Θ) g := by sorry
