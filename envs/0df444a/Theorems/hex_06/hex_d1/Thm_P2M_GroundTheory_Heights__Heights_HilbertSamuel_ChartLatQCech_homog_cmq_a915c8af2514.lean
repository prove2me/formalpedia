-- Prove2me | Theorems.hex_06.hex_d1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_homog_cmq_a915c8af2514
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_homog_cmq_a915c8af2514
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:32:46.212483+00:00
-- url     : https://prove2.me/theorems/06d16057-13f8-569b-b0aa-c571077be523
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Lat QCech homog cmq a915c8af2514: P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Lat QCech homog cmq a915c8af2514
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Lat QCech homog cmq a915c8af2514 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Lat QCech homog cmq a915c8af2514 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartLatQCech.lean#L24-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartLatQCech.lean#L24-L25

import Mathlib
import Definitions.hex_b0.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsChartLatQCech
import Definitions.hex_39.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenOnFibres
import Definitions.hex_93.hex_cd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PZeroCocycleSection
import Definitions.hex_cc.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChartLatQCech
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.ChartLatQCech
set_option linter.unusedSectionVars false
open GenOnFibres ZeroCocycleSection
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_homog_cmq_a915c8af2514 (c : ∀ k, ι k) (e : K → ℕ) : IsMultiHomog (cmq c e) e := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ChartLatQCech».«homog_cmq» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartLatQCech_homog_cmq_a915c8af2514
