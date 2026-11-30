-- Prove2me | Theorems.hex_0f.hex_a4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_zcomb_metric_identity_4bd17e1ae35e
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_zcomb_metric_identity_4bd17e1ae35e
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:29:50.366133+00:00
-- url     : https://prove2.me/theorems/0fa426d9-cca0-531d-87d7-a6d36653a0dd
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel zcomb metric identity 4bd17e1ae35e: P2 M Ground Theory Heights  Heights Hilbert Samuel zcomb metric identity 4bd17e1ae35e
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel zcomb metric identity 4bd17e1ae35e construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel zcomb metric identity 4bd17e1ae35e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ZcombIsConjInvariantH.lean#L31-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ZcombIsConjInvariantH.lean#L31-L37

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_ef.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKodairaSection
import Definitions.hex_6b.hex_47.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionProduct
import Definitions.hex_ac.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPerturbSemipos
import Definitions.hex_9d.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNefAmpleGeneric
import Definitions.hex_b5.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNefAmpleFibre
import Definitions.hex_49.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsZCombLimit
import Definitions.hex_a6.hex_de.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ZcombIsConjInvariantH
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
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_zcomb_metric_identity_4bd17e1ae35e {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (q k p n : ℕ) :
    a ^ (q * n) = (a ^ ((q : ℤ) - k * p) * b ^ (p : ℤ)) ^ n * (a ^ (k : ℤ) * b ^ (-1 : ℤ)) ^ (p * n) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«zcomb_metric_identity» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_zcomb_metric_identity_4bd17e1ae35e
