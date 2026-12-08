-- Prove2me | Theorems.hex_19.hex_06.Thm_GlobalTheory_CovolGL_pFin_splitCentre
-- name    : GlobalTheory.CovolGL.pFin_splitCentre
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T22:18:07.809098+00:00
-- url     : https://prove2.me/theorems/19067e30-5372-5ff6-a7f8-169f3791a618
-- title:
--   Covol GL: p Fin split Centre
-- statement:
--   The Covol GL construction uses the p Fin split Centre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsFiniteMeasureQuotMeasure.lean#L43-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsFiniteMeasureQuotMeasure.lean#L43-L44

import Mathlib
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_8d.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteVolumeAdelicUnitaryQuotient
import Definitions.hex_cd.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsMulRightInvariantOfFundamentalDomain
import Definitions.hex_84.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_DefClassNum
import Definitions.hex_c0.hex_0b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdeleClassFiniteness_BorelGL
import Definitions.hex_73.hex_a3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdeleClassFiniteness_LatticeIdealNonzero
import Definitions.hex_1b.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAdelicGLHomeomorphInfiniteFiniteStatement
import Definitions.hex_3c.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IwasawaDecompositionFiniteAdelesGLStatement
import Definitions.hex_36.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StrongApproximationUpperUnitriangularFiniteAdeleStatement
import Definitions.hex_da.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCompactIntegralGLFiniteAdelesStatement
import Definitions.hex_b4.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLatticeStabilizerConjFiniteAdeleGLIntegralStatement
import Definitions.hex_e5.hex_58.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteMeasureReductionDomainInfinityStatement
import Definitions.hex_12.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFiniteMeasureQuotMeasure
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory Topology
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.UnitaryBC GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL
noncomputable section
open GlobalTheory GlobalTheory.CovolGL
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
variable [IsTotallyComplex E]

theorem GlobalTheory.CovolGL.pFin_splitCentre (t : ℝ) : GeneralLinearGroup.map (pFin E) (splitCentre E a t) = 1 := by sorry
