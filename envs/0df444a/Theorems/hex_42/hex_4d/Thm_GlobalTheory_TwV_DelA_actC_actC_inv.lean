-- Prove2me | Theorems.hex_42.hex_4d.Thm_GlobalTheory_TwV_DelA_actC_actC_inv
-- name    : GlobalTheory.TwV.DelA.actC_actC_inv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T10:49:45.776303+00:00
-- url     : https://prove2.me/theorems/424d8ce6-6fc2-5bfc-b189-38eb17698768
-- title:
--   Del A: act C act C inv
-- statement:
--   The Del A construction uses the act C act C inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TransportedFramePolynomialComplexValuesAtPoint.lean#L22-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TransportedFramePolynomialComplexValuesAtPoint.lean#L22-L30

import Mathlib
import Definitions.hex_92.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RealAt
import Definitions.hex_d7.hex_05.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RkLe
import Definitions.hex_49.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EquivFrameBTheta
import Definitions.hex_ed.hex_db.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_SecondKernelProjection
import Definitions.hex_be.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelSiteValuesAtPointIffRealisesInStdCoordsStatement
import Definitions.hex_15.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EvalBasisCoordsAgainstBlockAction
import Definitions.hex_9a.hex_43.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FramePolynomialsWeightRealisedNextLevelStatement
import Definitions.hex_fc.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TargetFrameMapEqComplexBlockActionScalarStatement
import Definitions.hex_dd.hex_62.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TargetStepScalarEqStatement
import Definitions.hex_a5.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ModelPartitionSizeExtensionFirstLastRows
import Definitions.hex_ae.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PosTieAt
import Definitions.hex_d4.hex_80.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChangedFrameRationalUnitaryStatement
import Definitions.hex_d0.hex_27.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelSiteModelStageWeightsEqChainWeightsStatement
import Definitions.hex_10.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TransportedFramePolynomialComplexValuesAtPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.MainNotions Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F Formalism.L2.KerInert Formalism.UG Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.L2.KerInert.SecondKernelProjection Formalism.L2.KerInert.QuadraticBaseChangeGL3 Formalism.L2.KerInert.SecondKernelDifference Formalism.L2.KerInert.SecondKernelHermitian Formalism.MainNotions.G.KAat Formalism.MainNotions.G.CmpJ Formalism.L2.KerInert.SecondKernelInstances Formalism.L2.KerInert.SecondKernelSeries GlobalTheory.TwV GlobalTheory.TwV.DelB GlobalTheory.TwV.DelA
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.DelA

theorem GlobalTheory.TwV.DelA.actC_actC_inv {p : ℕ} [Fact p.Prime] (X : Sys p) (D : D7) (pos : (Σ v : X.Pl, Fin (X.G.P.n' v)) ≃ D.what₂.Tau) (i : ℕ) {n : ℕ}
    (h : (X.Pj i).m + 1 = n) (M : GL (Fin n) D.host.E) (V : XR (X.Pj i) ℂ) :
    actC X D pos i h M (actC X D pos i h M⁻¹ V) = V := by sorry
