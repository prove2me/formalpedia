-- Prove2me | Theorems.hex_39.hex_ca.Thm_GlobalTheory_WeilAdjoint_unitOn_injective
-- name    : GlobalTheory.WeilAdjoint.unitOn_injective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:31:21.959127+00:00
-- url     : https://prove2.me/theorems/39cac3eb-9dff-5080-9219-dcc5f6ae7750
-- title:
--   Weil Adjoint: unit On injective
-- statement:
--   The Weil Adjoint construction uses the unit On injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilPairingAdjointEndomorphism.lean#L50-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilPairingAdjointEndomorphism.lean#L50-L51

import Mathlib
import Definitions.hex_b4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasLatticesComplete
import Definitions.hex_08.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGenMovePow
import Definitions.hex_90.hex_42.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsAlternatingSkewNatural
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_30.hex_c8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbelianSchemeGerms
import Definitions.hex_69.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilPairingAdjointEndomorphism
import Theorems.hex_1f.hex_94.Thm_GlobalTheory_FibreUnif_unitOn_injective
import Theorems.hex_c6.hex_9f.Thm_GlobalTheory_FullSiegel_unitOn_injective
import Theorems.hex_da.hex_eb.Thm_GlobalTheory_HermAdjoint_unitOn_injective
import Theorems.hex_b1.hex_94.Thm_GlobalTheory_LevelFibre_unitOn_injective
import Theorems.hex_98.hex_b3.Thm_GlobalTheory_TorsionGenus_unitOn_injective
import Theorems.hex_f6.hex_66.Thm_GlobalTheory_ZH_TorusPerp_unitOn_injective
import Theorems.hex_1f.hex_63.Thm_ReciprocityTheory_ChartRestriction_G_H1_unitOn_injective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.CurveRootGeometry GlobalTheory.TwoSeq GlobalTheory.AbDatum GlobalTheory.DeRham GlobalTheory.AbDual GlobalTheory.ConjSeq GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.BadPt
open GlobalTheory.Cris (dp0)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.WeilAdjoint

theorem GlobalTheory.WeilAdjoint.unitOn_injective {K : Type} [CommRing K] : Function.Injective (unitOn (R := K)) := by sorry
