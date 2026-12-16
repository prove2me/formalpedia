-- Prove2me | Theorems.hex_23.hex_1f.Thm_GlobalTheory_TwV_DelA_polDY_smul
-- name    : GlobalTheory.TwV.DelA.polDY_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T18:42:05.000896+00:00
-- url     : https://prove2.me/theorems/231f2d33-4bb3-5cc2-9c8f-c91f680fa251
-- title:
--   Del A: pol DY smul
-- statement:
--   The Del A construction uses the pol DY smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/OperatorPolynomialOfRealisingValue.lean#L22-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/OperatorPolynomialOfRealisingValue.lean#L22-L25

import Mathlib
import Definitions.hex_d7.hex_05.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RkLe
import Definitions.hex_20.hex_de.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ModelPolynomialOddDegreeOfRealisesFramePolyStatement
import Definitions.hex_1b.hex_21.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DetTwistedFrameOperatorIdentityDenominatorStatement
import Definitions.hex_02.hex_81.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OperatorPolynomialOfRealisingValue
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
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.DelA

theorem GlobalTheory.TwV.DelA.polDY_smul (D : D7) {N N' : ℕ} (s : D.what₂.Tau → ℂ) (Q : MvPolynomial (GL3Theta.FrV D N) ℂ) (r : ℂ) :
    polDY D s (r • Q) (N' := N') = r • polDY D s Q (N' := N') := by sorry
