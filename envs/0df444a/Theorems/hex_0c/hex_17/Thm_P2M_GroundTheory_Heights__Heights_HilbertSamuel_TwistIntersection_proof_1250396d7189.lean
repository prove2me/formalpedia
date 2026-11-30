-- Prove2me | Theorems.hex_0c.hex_17.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwistIntersection_proof_1250396d7189
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwistIntersection_proof_1250396d7189
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:50:42.642038+00:00
-- url     : https://prove2.me/theorems/0c170fdd-7d40-5ed6-977a-54abe9dc3895
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Twist Intersection proof 1250396d7189: P2 M Ground Theory Heights  Heights Hilbert Samuel Twist Intersection proof 1250396d7189
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Twist Intersection proof 1250396d7189 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Twist Intersection proof 1250396d7189 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PTwistIntersection.lean#L74-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PTwistIntersection.lean#L74-L166

import Mathlib
import Definitions.hex_63.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwistIntersection
import Definitions.hex_a9.hex_83.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsEmbeddingPieces
import Definitions.hex_b9.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_Statements
import Definitions.hex_43.hex_15.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PTwistIntersection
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter Topology
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.TwistIntersection
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwistIntersection_proof_1250396d7189 (hPc : EmbeddingPieces.Statement) (hDG : GroundTheory.Heights₂.Heights.Inter.DegreeGeneric.Statement) :
    TwistIntersection.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«TwistIntersection».«proof» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwistIntersection_proof_1250396d7189
