-- Prove2me | Theorems.hex_14.hex_e9.Thm_GlobalTheory_SW_WeilLevel_relIndex_nsmul
-- name    : GlobalTheory.SW.WeilLevel.relIndex_nsmul
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T06:49:11.983561+00:00
-- url     : https://prove2.me/theorems/14e9ca64-41aa-4542-bee1-ede584eb3566
-- title:
--   Weil Level: rel Index nsmul
-- statement:
--   The Weil Level construction uses the rel Index nsmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/WeilActionLevelSupNormUniformInLattice.lean#L61-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/WeilActionLevelSupNormUniformInLattice.lean#L61-L97

import Mathlib
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_90.hex_30.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_NotAdmissibleHalfLatticeFamily
import Definitions.hex_ea.hex_99.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FinsumQuotientOfLe
import Definitions.hex_4d.hex_07.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_UnitaryActHalfSpace
import Definitions.hex_ec.hex_28.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HermitianWeilActionUnitaryGroupTestFunctions
import Definitions.hex_ba.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HermitianHeisenbergOperatorLaws
import Definitions.hex_bd.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_WeilActionLevelSupNormUniformInLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField GlobalTheory.SW Filter Topology
open ReciprocityTheory.ChartRestriction.G.FD (cc herm)
open scoped ComplexConjugate ComplexOrder Real
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.WeilLevel
noncomputable section

theorem GlobalTheory.SW.WeilLevel.relIndex_nsmul {K : Type} [Field K] [NumberField K] {κ ι : Type} [Fintype κ] [Fintype ι]
    (L : AddSubgroup (Matrix κ ι K)) {j : ℕ} (hj : 0 < j) (hL : ∀ x ∈ L, IntM ((j : K) • x))
    {m : ℕ} (hm : 0 < m) :
    (L.map (nsmulAddMonoidHom m)).relIndex L ≠ 0 ∧ (L.map (nsmulAddMonoidHom m)).relIndex L ≤
      m ^ (Module.finrank ℚ K * (Fintype.card κ * Fintype.card ι)) := by sorry
