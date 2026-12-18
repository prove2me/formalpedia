-- Prove2me | Theorems.hex_34.hex_14.Thm_P2M_GlobalTheory_TwV_FrameLat_colSpan_mul__39193b49f162
-- name    : P2M_GlobalTheory_TwV_FrameLat_colSpan_mul__39193b49f162
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-17T22:37:48.556297+00:00
-- url     : https://prove2.me/theorems/3414e451-cbb0-5d47-b5d8-6a7af13df2c4
-- title:
--   P2 M Global Theory Tw V Frame Lat col Span mul  39193b49f162: P2 M Global Theory Tw V Frame Lat col Span mul  39193b49f162
-- statement:
--   The P2 M Global Theory Tw V Frame Lat col Span mul  39193b49f162 construction uses the P2 M Global Theory Tw V Frame Lat col Span mul  39193b49f162 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/OrthonormalLocalBasesCarryWittLattices.lean#L21-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/OrthonormalLocalBasesCarryWittLattices.lean#L21-L25

import Mathlib
import Definitions.hex_3e.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_LocSpBot
import Definitions.hex_9a.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaSeriesDataHypothesesBelowMaximalLevel
import Definitions.hex_31.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsMidLevIff
import Definitions.hex_46.hex_a6.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_FrecAt
import Definitions.hex_52.hex_8b.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_MovDXiAtRecStep
import Definitions.hex_a5.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_LocalClassDataOfTrivialStabilizers
import Definitions.hex_4e.hex_6b.Def_Formalism_LocalToGlobal_GlobalTheory_BaseLatticeSelfDual
import Definitions.hex_5a.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocBasisMaps
import Definitions.hex_2a.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StdHNatsmulRight
import Definitions.hex_4b.hex_df.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemLocSpOfNatCastSmulMem
import Definitions.hex_59.hex_de.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsUnitNatCastOfCoprimeLocal
import Definitions.hex_d9.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OrthonormalLocalBasesCarryWittLattices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.MainNotions Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F Formalism.L2.KerInert Formalism.UG Formalism.MainNotions.G.KAat Formalism.MainNotions.G.CmpJ Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.L2.KerInert.SecondKernelInstances GlobalTheory.TwU GlobalTheory.TwV
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.FrameLat

theorem P2M_GlobalTheory_TwV_FrameLat_colSpan_mul__39193b49f162 (R : Type) {K : Type} [CommRing R] [Field K] [Algebra R K] {k : ℕ} (M g : Matrix (Fin k) (Fin k) K) :
    Formalism.MainNotions.G.colSpan R (M * g) = (Formalism.MainNotions.G.colSpan R g).map ((M.mulVecLin).restrictScalars R) := by sorry

alias «GlobalTheory».«TwV».«FrameLat».«colSpan_mul'» := P2M_GlobalTheory_TwV_FrameLat_colSpan_mul__39193b49f162
