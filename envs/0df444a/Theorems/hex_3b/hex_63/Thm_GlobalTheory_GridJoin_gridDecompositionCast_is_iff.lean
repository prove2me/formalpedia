-- Prove2me | Theorems.hex_3b.hex_63.Thm_GlobalTheory_GridJoin_gridDecompositionCast_is_iff
-- name    : GlobalTheory.GridJoin.gridDecompositionCast_is_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T20:24:51.52796+00:00
-- url     : https://prove2.me/theorems/3b63efac-743e-57da-8043-722f42441767
-- title:
--   Grid Join: grid Decomposition Cast is iff
-- statement:
--   The Grid Join construction uses the grid Decomposition Cast is iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsTestGridFromLevelChoiceGrid.lean#L37-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsTestGridFromLevelChoiceGrid.lean#L37-L39

import Mathlib
import Definitions.hex_d5.hex_09.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NodeAgree
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_0a.hex_e4.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksLemmas
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_9d.hex_eb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DiscreteSeriesUpqExistsIffDsExists_9f0bd1a8d54ec461
import Definitions.hex_11.hex_27.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridMinimalGapEqChiGridGapGammaOneStatement
import Definitions.hex_6f.hex_13.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TestGridPlaceDataOfLevelChoiceGridStatement
import Definitions.hex_dc.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeCharacterGridIsAuxiliaryCharacterTestGridStatement
import Definitions.hex_d7.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsSelfDualFrameOfStandardSelfDualLatticeStatement
import Definitions.hex_40.hex_03.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsDiscreteSeriesModelOfOrthonormalBasisCartaStatement
import Definitions.hex_d4.hex_de.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsHarishChandraParamGridVertexRealParameterStatement
import Definitions.hex_10.hex_31.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsHarishChandraParamGridColumnRealParameterStatement
import Definitions.hex_e6.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsHarishChandraParamGridRowRealParameterStatement
import Definitions.hex_66.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsOrthogonalSumTestGridOfLevelChoiceGridStatement
import Definitions.hex_73.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TestGridRowZeroVerticesAgreeWeilDataStatement
import Definitions.hex_bc.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsTestGridFromLevelChoiceGrid
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.Grid GlobalTheory.ChiGrid GlobalTheory.GridJoin
open scoped Pointwise TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GridJoin
variable {D : D7}

theorem GlobalTheory.GridJoin.gridDecompositionCast_is_iff {A A' B B' : GlobalTheory.Grid.Node D} {c : ℕ} (hA : A = A') (hB : B = B') (d : GlobalTheory.Grid.HermitianOrthogonalExtensionData A B c)
    (g : Fin c → Fin c → D.host.E) (𝔟 : Fin c → GlobalTheory.Grid.FrId D) : (hermitianOrthogonalExtensionDataCast hA hB d).Is g 𝔟 ↔ d.Is g 𝔟 := by sorry
