-- Prove2me | Theorems.hex_41.hex_ab.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_isConjInvariantH_constShift_71247cd1805f
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_isConjInvariantH_constShift_71247cd1805f
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:27:53.174132+00:00
-- url     : https://prove2.me/theorems/41abc9ca-c897-5dda-baf0-352c7eda3e7e
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel is Conj Invariant H const Shift 71247cd1805f: P2 M Ground Theory Heights  Heights Hilbert Samuel is Conj Invariant H const Shift 71247cd1805f
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel is Conj Invariant H const Shift 71247cd1805f construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel is Conj Invariant H const Shift 71247cd1805f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/IsSemipositiveRelConstShift.lean#L33-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/IsSemipositiveRelConstShift.lean#L33-L36

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_68.hex_59.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsConstantShift
import Definitions.hex_dd.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_IsSemipositiveRelConstShift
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
noncomputable section
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
omit [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_isConjInvariantH_constShift_71247cd1805f {A : HermLine ι} (hA : IsConjInvariantH A) (η : ℝ) :
    IsConjInvariantH (HermLine.constShift A η) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«isConjInvariantH_constShift» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_isConjInvariantH_constShift_71247cd1805f
