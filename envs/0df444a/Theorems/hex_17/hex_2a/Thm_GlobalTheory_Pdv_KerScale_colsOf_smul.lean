-- Prove2me | Theorems.hex_17.hex_2a.Thm_GlobalTheory_Pdv_KerScale_colsOf_smul
-- name    : GlobalTheory.Pdv.KerScale.colsOf_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T00:35:28.003481+00:00
-- url     : https://prove2.me/theorems/172ad791-25de-5b6f-959a-ced926a0c5af
-- title:
--   Ker Scale: cols Of smul
-- statement:
--   The Ker Scale construction uses the cols Of smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TrueColumnChoicesKernelDatumAdaptedBases.lean#L20-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TrueColumnChoicesKernelDatumAdaptedBases.lean#L20-L24

import Mathlib
import Definitions.hex_81.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsEntC
import Definitions.hex_22.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ColNorm
import Definitions.hex_a6.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JetsInIffStepField
import Definitions.hex_93.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedVectorEqOfStandardData
import Definitions.hex_42.hex_1c.Def_Formalism_LocalToGlobal_KernelLattices_TopPin
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_KernelLattices_InterlaceAll
import Definitions.hex_f5.hex_74.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_DiagramFitsSourceRank
import Definitions.hex_6d.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormNatCastEqOne
import Definitions.hex_51.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KernelEntryHypOfTrueColumnChoicesStatement
import Definitions.hex_e0.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DominantWeightPolynomialFunctionalMinorsStatement
import Definitions.hex_d9.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdaptedThKerEntC
import Definitions.hex_eb.hex_69.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TrueColumnChoicesKernelDatumAdaptedBases
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Pdv GlobalTheory.Pdv.KerScale
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.G Formalism.L2.Ker Classical

theorem GlobalTheory.Pdv.KerScale.colsOf_smul {k : Type} [CommRing k] {N : ℕ} (t : k) (Y : Matrix (Fin N) (Fin N) k) :
    GL3Columns.colsOf (t • Y) = fun a j => t * GL3Columns.colsOf Y a j := by sorry
