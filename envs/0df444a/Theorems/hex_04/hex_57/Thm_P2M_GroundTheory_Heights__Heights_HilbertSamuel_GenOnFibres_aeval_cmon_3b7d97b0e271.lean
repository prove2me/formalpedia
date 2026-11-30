-- Prove2me | Theorems.hex_04.hex_57.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_aeval_cmon_3b7d97b0e271
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_aeval_cmon_3b7d97b0e271
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:06:27.177056+00:00
-- url     : https://prove2.me/theorems/0457dfc1-d4f3-53e7-8d4a-92acd5601f34
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Gen On Fibres aeval cmon 3b7d97b0e271: P2 M Ground Theory Heights  Heights Hilbert Samuel Gen On Fibres aeval cmon 3b7d97b0e271
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Gen On Fibres aeval cmon 3b7d97b0e271 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Gen On Fibres aeval cmon 3b7d97b0e271 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenOnFibres.lean#L109-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGenOnFibres.lean#L109-L110

import Mathlib
import Definitions.hex_02.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPerturb
import Definitions.hex_39.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenOnFibres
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.GenOnFibres
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ω : Type} [Field Ω] (y : (Σ k, ι k) → Ω)

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_aeval_cmon_3b7d97b0e271 (c : ∀ k, ι k) (e : K → ℕ) : aeval y (cmon c e) = ∏ k, y ⟨k, c k⟩ ^ e k := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GenOnFibres».«aeval_cmon» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_aeval_cmon_3b7d97b0e271
