-- Prove2me | Theorems.hex_13.hex_42.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SemiampleNefAlt_divCycle_eq_zero_of_not_mem_divSupp_265f512cfe39
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SemiampleNefAlt_divCycle_eq_zero_of_not_mem_divSupp_265f512cfe39
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T16:36:32.68392+00:00
-- url     : https://prove2.me/theorems/1342debc-0361-5f44-8ff9-4687c58a774d
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Semiample Nef Alt div Cycle eq zero of not mem div Supp 265f512cfe39: P2 M Ground Theory Heights  Heights Hilbert Samuel Semiample Nef Alt div Cycle
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Semiample Nef Alt div Cycle eq zero of not mem div Supp 265f512cfe39 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Semiample Nef Alt div Cycle eq zero of not mem div Supp 265f512cfe39 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSemiampleNef.lean#L131-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSemiampleNef.lean#L131-L135

import Mathlib
import Definitions.hex_44.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSemiampleNef
import Definitions.hex_78.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PGeoNumCut
import Definitions.hex_c3.hex_c5.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PDivCycleMul
import Definitions.hex_0c.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PVocabDivCycle
import Definitions.hex_04.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRed
import Definitions.hex_d5.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSemiampleNef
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
open MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.SemiampleNefAlt
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SemiampleNefAlt_divCycle_eq_zero_of_not_mem_divSupp_265f512cfe39 {P : Ideal (ReciprocityTheory.ChartRestriction.G.Geo.MRing ι)}
    {f : ReciprocityTheory.ChartRestriction.G.Geo.MRing ι} {U : Ideal (ReciprocityTheory.ChartRestriction.G.Geo.MRing ι)}
    (hU : U ∉ ReciprocityTheory.ChartRestriction.G.Geo.divSupp P f) : NumbersDVR.divCycle P f U = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SemiampleNefAlt».«divCycle_eq_zero_of_not_mem_divSupp» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SemiampleNefAlt_divCycle_eq_zero_of_not_mem_divSupp_265f512cfe39
