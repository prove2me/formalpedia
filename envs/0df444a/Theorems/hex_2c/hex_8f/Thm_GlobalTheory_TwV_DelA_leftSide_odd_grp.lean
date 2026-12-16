-- Prove2me | Theorems.hex_2c.hex_8f.Thm_GlobalTheory_TwV_DelA_leftSide_odd_grp
-- name    : GlobalTheory.TwV.DelA.leftSide_odd_grp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T18:42:26.069554+00:00
-- url     : https://prove2.me/theorems/2c8f9a74-0bc0-5456-b73e-6e3078f8816f
-- title:
--   Del A: left Side odd grp
-- statement:
--   The Del A construction uses the left Side odd grp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/OperatorIdentityLeftSideComplexPoint.lean#L15-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/OperatorIdentityLeftSideComplexPoint.lean#L15-L22

import Mathlib
import Definitions.hex_d7.hex_05.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RkLe
import Definitions.hex_9b.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EvalStdFramesEqDetPowerMulBlockValue
import Definitions.hex_58.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RealPlaceBlockWeightLastEntryConsecutiveLevelsStatement
import Definitions.hex_6a.hex_12.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ModelPartitionSizeExtensionFirstLastRowsStatement
import Definitions.hex_20.hex_de.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ModelPolynomialOddDegreeOfRealisesFramePolyStatement
import Definitions.hex_51.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SubstitutedValueAtComplexPointOddBlocksStatement
import Definitions.hex_54.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NumeratorDivDenominatorAtComplexPointStatement
import Definitions.hex_81.hex_53.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OperatorIdentityLeftSideComplexPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.MainNotions Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F Formalism.L2.KerInert Formalism.UG Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.L2.KerInert.SecondKernelProjection Formalism.L2.KerInert.QuadraticBaseChangeGL3 Formalism.L2.KerInert.SecondKernelDifference Formalism.L2.KerInert.SecondKernelHermitian GlobalTheory.TwV.DelA
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.DelA

theorem GlobalTheory.TwV.DelA.leftSide_odd_grp {M : Type} [CommGroup M] (u e d d' e' : M) (n : ℕ) (c s w : ℤ) (hu : u = e' * d'⁻¹) (he : e * e = 1) :
    (u ^ ((n : ℤ) - 1) * e * d) ^ ((n : ℤ) * c - s) * (u ^ (c - s) * (u ^ n * e * d) ^ (c - (n : ℤ) * c + s)) * u ^ (w - c) * d ^ (-w)
      = (e * e') ^ w * d' ^ (-w) * (e * d⁻¹) ^ (w - c) := by sorry
