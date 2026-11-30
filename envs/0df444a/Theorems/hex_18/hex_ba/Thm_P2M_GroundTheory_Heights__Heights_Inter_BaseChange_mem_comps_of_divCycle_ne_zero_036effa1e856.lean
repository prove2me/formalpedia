-- Prove2me | Theorems.hex_18.hex_ba.Thm_P2M_GroundTheory_Heights__Heights_Inter_BaseChange_mem_comps_of_divCycle_ne_zero_036effa1e856
-- name    : P2M_GroundTheory_Heights__Heights_Inter_BaseChange_mem_comps_of_divCycle_ne_zero_036effa1e856
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T08:54:46.106802+00:00
-- url     : https://prove2.me/theorems/18ba3eb2-5315-419c-bc99-e93b4e31636a
-- title:
--   P2 M Ground Theory Heights  Heights Inter Base Change mem comps of div Cycle ne zero 036effa1e856: P2 M Ground Theory Heights  Heights Inter Base Change mem comps of div Cycle ne zero 036effa1e856
-- statement:
--   The P2 M Ground Theory Heights  Heights Inter Base Change mem comps of div Cycle ne zero 036effa1e856 construction uses the P2 M Ground Theory Heights  Heights Inter Base Change mem comps of div Cycle ne zero 036effa1e856 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PBaseChange.lean#L50-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PBaseChange.lean#L50-L55

import Mathlib
import Definitions.hex_9a.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_AnalyticResolutionHypothesesProjectiveLine
import Definitions.hex_76.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_Assembly
import Definitions.hex_04.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_AssemblyCN
import Definitions.hex_cd.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_LengthLocalizedModuleQuotient
import Definitions.hex_d9.hex_5d.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_LocalMultRadical
import Definitions.hex_f9.hex_be.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
open GroundTheory.Heights₂.Heights.NumbersDVR (MRing IsMultiHomogIdeal IsMultiProjPrime)
noncomputable section
open GroundTheory.Heights₂.Heights.Inter.BaseChange
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Inter_BaseChange_mem_comps_of_divCycle_ne_zero_036effa1e856 {R : Type} [CommRing R] {P W : Ideal (MRing ι R)}
    {f : MRing ι R} (h : NumbersDVR.divCycle P f W ≠ 0) : W ∈ comps P f := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Inter».«BaseChange».«mem_comps_of_divCycle_ne_zero» := P2M_GroundTheory_Heights__Heights_Inter_BaseChange_mem_comps_of_divCycle_ne_zero_036effa1e856
