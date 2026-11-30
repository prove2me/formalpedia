-- Prove2me | Theorems.hex_39.hex_d0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_leviForm_eq_of_eventuallyEq_add_const_53c697e16123
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_leviForm_eq_of_eventuallyEq_add_const_53c697e16123
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:40:58.144027+00:00
-- url     : https://prove2.me/theorems/39d08cb5-2bcb-5c79-9c1d-e6455a8256e8
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel levi Form eq of eventually Eq add const 53c697e16123: P2 M Ground Theory Heights  Heights Hilbert Samuel levi Form eq of eventually Eq add const 53c6
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel levi Form eq of eventually Eq add const 53c697e16123 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel levi Form eq of eventually Eq add const 53c697e16123 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PTwistMetric.lean#L19-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PTwistMetric.lean#L19-L25

import Mathlib
import Definitions.hex_13.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwistMetric
import Definitions.hex_c2.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsEmbeddingWeight
import Definitions.hex_89.hex_73.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwistIntersectionAnyDegree
import Definitions.hex_52.hex_26.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PTwistMetric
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory NumberField Filter Topology

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_leviForm_eq_of_eventuallyEq_add_const_53c697e16123 {κ : Type*} [Fintype κ] (φ ψ : (κ → ℂ) → ℝ) (c : ℝ)
    (z w : κ → ℂ) (h : ψ =ᶠ[𝓝 z] fun x => φ x + c) : leviForm ψ z w = leviForm φ z w := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«leviForm_eq_of_eventuallyEq_add_const» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_leviForm_eq_of_eventuallyEq_add_const_53c697e16123
