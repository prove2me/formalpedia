-- Prove2me | Theorems.hex_04.hex_14.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_hermLine_eq_of_a_h_c41feb9d44bc
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_hermLine_eq_of_a_h_c41feb9d44bc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:27:51.6073+00:00
-- url     : https://prove2.me/theorems/0414ac1a-0898-5d5e-8b08-6cf478044154
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel herm Line eq of a h c41feb9d44bc: P2 M Ground Theory Heights  Heights Hilbert Samuel herm Line eq of a h c41feb9d44bc
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel herm Line eq of a h c41feb9d44bc construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel herm Line eq of a h c41feb9d44bc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/EvalEqZeroOfAevalEqZero.lean#L18-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/EvalEqZeroOfAevalEqZero.lean#L18-L23

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_2c.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_IsConeAnalyticSubset
import Definitions.hex_01.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_EvalEqZeroOfAevalEqZero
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm.M MeasureTheory
noncomputable section
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_hermLine_eq_of_a_h_c41feb9d44bc {A B : HermLine ι} (ha : A.a = B.a) (hh : A.h = B.h) : A = B := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«hermLine_eq_of_a_h» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_hermLine_eq_of_a_h_c41feb9d44bc
