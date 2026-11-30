-- Prove2me | Theorems.hex_17.hex_b2.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_fsH_isConjInvariantH_e1374fea78da
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_fsH_isConjInvariantH_e1374fea78da
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:27:17.675409+00:00
-- url     : https://prove2.me/theorems/17b2188b-0a43-5805-ba2e-b5df84a79049
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel fs H is Conj Invariant H e1374fea78da: P2 M Ground Theory Heights  Heights Hilbert Samuel fs H is Conj Invariant H e1374fea78da
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel fs H is Conj Invariant H e1374fea78da construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel fs H is Conj Invariant H e1374fea78da property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ZcombIsConjInvariantH.lean#L26-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ZcombIsConjInvariantH.lean#L26-L29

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_fsH_isConjInvariantH_e1374fea78da (ι : K → Type) [∀ k, Fintype (ι k)] : IsConjInvariantH (fsH ι) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«fsH_isConjInvariantH» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_fsH_isConjInvariantH_e1374fea78da
