-- Prove2me | Theorems.hex_11.hex_3a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_nefOnGenericDeg_of_semipos_9ec4f9edb667
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_nefOnGenericDeg_of_semipos_9ec4f9edb667
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:31:47.590903+00:00
-- url     : https://prove2.me/theorems/113a0485-5e7d-4a41-bf73-0340a465f53a
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel nef On Generic Deg of semipos 9ec4f9edb667: P2 M Ground Theory Heights  Heights Hilbert Samuel nef On Generic Deg of semipos 9ec4f9edb667
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel nef On Generic Deg of semipos 9ec4f9edb667 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel nef On Generic Deg of semipos 9ec4f9edb667 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PKodairaSection.lean#L18-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PKodairaSection.lean#L18-L29

import Mathlib
import Definitions.hex_ef.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKodairaSection
import Definitions.hex_b4.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKodairaGeneric
import Definitions.hex_3e.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsChartDenominator
import Definitions.hex_b2.hex_8d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionSupBound
import Definitions.hex_b9.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_Statements
import Definitions.hex_8e.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsAntisym
import Definitions.hex_18.hex_db.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PKodairaSection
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
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_nefOnGenericDeg_of_semipos_9ec4f9edb667 (hN : NefOnGenericOfSemipos.Statement)
    (hD : GroundTheory.Heights₂.Heights.Inter.DegreeGeneric.Statement) {P P0 : Ideal (MRing ι)} {M : HermLine ι}
    (hP0 : P0 ≤ P) (hs : IsSemipositiveRel P0 P M) : NefOnGenericDeg P M.a := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«nefOnGenericDeg_of_semipos» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_nefOnGenericDeg_of_semipos_9ec4f9edb667
