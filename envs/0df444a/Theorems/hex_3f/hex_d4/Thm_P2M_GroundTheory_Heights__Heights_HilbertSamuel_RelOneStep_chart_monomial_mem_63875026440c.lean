-- Prove2me | Theorems.hex_3f.hex_d4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_RelOneStep_chart_monomial_mem_63875026440c
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_RelOneStep_chart_monomial_mem_63875026440c
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:24:14.793012+00:00
-- url     : https://prove2.me/theorems/3fd45008-680d-5413-bee9-3a166cf3dff4
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Rel One Step chart monomial mem 63875026440c: P2 M Ground Theory Heights  Heights Hilbert Samuel Rel One Step chart monomial mem 63875026440c
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Rel One Step chart monomial mem 63875026440c construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Rel One Step chart monomial mem 63875026440c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PRelOneStep.lean#L15-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PRelOneStep.lean#L15-L31

import Mathlib
import Definitions.hex_b9.hex_56.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsRelOneStep
import Definitions.hex_d6.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsRelTorsionBound
import Definitions.hex_4a.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsRelChartPoly
import Definitions.hex_76.hex_45.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRelOneStep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.RelOneStep

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_RelOneStep_chart_monomial_mem_63875026440c {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)] {Ω : Type*} [Field Ω]
    (R : Subalgebra ℤ Ω) (y : (Σ k, ι k) → Ω) (b : K → ℕ) (c : ∀ k, ι k) :
    ∏ k, y ⟨k, c k⟩ ^ b k ∈ relSecM R y b := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«RelOneStep».«chart_monomial_mem» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_RelOneStep_chart_monomial_mem_63875026440c
