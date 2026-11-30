-- Prove2me | Theorems.hex_21.hex_68.Thm_ReciprocityTheory_AnForm_P_TailChernBound_exists_levi_nonneg_chern_bound
-- name    : ReciprocityTheory.AnForm.P.TailChernBound.exists_levi_nonneg_chern_bound
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:33:30.923893+00:00
-- url     : https://prove2.me/theorems/21686fc2-b302-5543-9fc3-06542c54963d
-- title:
--   Tail Chern Bound: exists levi nonneg chern bound
-- statement:
--   The Tail Chern Bound construction uses the exists levi nonneg chern bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/TailBoundA.lean#L186-L274
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/LeviForms/TailBoundA.lean#L186-L274

import Definitions.hex_3c.hex_fa.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailCut
import Definitions.hex_f9.hex_78.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PLLocalStatement
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_c1.hex_8d.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_SNCAtlas
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_7d.hex_bb.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_DegreeInhab
import Definitions.hex_52.hex_50.Def_ReciprocityTheory_AnalyticForms_LeviForms_PullDominateStatement
import Definitions.hex_56.hex_8e.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftB
import Definitions.hex_1c.hex_8d.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBoundA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.P
open Filter Topology MeasureTheory ReciprocityTheory.AnForm.M FinHolAtlas
open scoped ContDiff
noncomputable section
open ReciprocityTheory.AnForm.P.TailChernBound
variable {e : ℕ} {X : Type} [TopologicalSpace X]

theorem ReciprocityTheory.AnForm.P.TailChernBound.exists_levi_nonneg_chern_bound [CompactSpace X] (A : FinHolAtlas e X) (Θ L : LocPot X)
    (hΘ : IsPotential A Θ) (hpos : IsPosPot A Θ) (hL : IsPotential A L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, (∀ a : ℝ, -|a| ≤ ε * a) → ∀ x k,
      ∀ y ∈ (A.chart k).target ∩ (A.chart k).symm ⁻¹' (Θ.U x ∩ L.U x), ∀ v : Fin e → ℂ,
        0 ≤ levi ((fun z => C * Θ.φ x z + ε * L.φ x z) ∘ (A.chart k).symm) y v := by sorry
