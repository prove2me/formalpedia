-- Prove2me | Theorems.hex_02.hex_13.Thm_ReciprocityTheory_ChartRestriction_DS_fdS_main
-- name    : ReciprocityTheory.ChartRestriction.DS.fdS_main
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:57:07.587841+00:00
-- url     : https://prove2.me/theorems/0213228a-d533-5518-bdf8-162213bc8e11
-- title:
--   DS: fd S main
-- statement:
--   The DS construction uses the fd S main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/FdStep.lean#L68-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/FdStep.lean#L68-L132

import Definitions.hex_51.hex_dd.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_ProdSubLtEqFactorial
import Definitions.hex_a1.hex_6a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_FdStep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.fdS_main {ε : Fin n → Bool} {h : ℝ} (dfun : (Fin n → ℝ) → ℝ)
    (hstep : ∀ (μ : Fin n → ℝ) (s : Fin n), IsHCParam μ → GapAtLeast ε μ h → GapAtLeast ε (μ + Pi.single s 1) h →
      StrictAnti (μ + Pi.single s 1) → dfun (μ + Pi.single s 1) = dfun μ * ratioV μ s)
    {lam : Fin n → ℝ} (hlam : IsHCParam lam) (hgap : GapAtLeast ε lam h) :
    ∀ (N : ℕ) (c : Fin n → ℕ), Antitone c → ∑ i, c i = N →
      dfun (lam + fun i => (c i : ℝ)) / Vand (lam + fun i => (c i : ℝ)) = dfun lam / Vand lam := by sorry
