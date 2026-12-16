-- Prove2me | Theorems.hex_05.hex_4e.Thm_GlobalTheory_TwV_DelA_ActInv_det_inv_gl
-- name    : GlobalTheory.TwV.DelA.ActInv.det_inv_gl
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T08:54:39.913487+00:00
-- url     : https://prove2.me/theorems/054efa96-6b3c-5c41-a73f-7ba54f737c87
-- title:
--   Act Inv: det inv gl
-- statement:
--   The Act Inv construction uses the det inv gl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ComplexBlockActionInvReadAsSubstitution.lean#L10-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ComplexBlockActionInvReadAsSubstitution.lean#L10-L13

import Mathlib
import Definitions.hex_0f.hex_33.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitaryBlockMatricesReadInPlaceField
import Definitions.hex_a2.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RealPlaceBlockWeightLastEntryConsecutiveLevels
import Definitions.hex_49.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EquivFrameBTheta
import Definitions.hex_d7.hex_05.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RkLe
import Definitions.hex_8e.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ComplexBlockActionInvReadAsSubstitution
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
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.DelA GlobalTheory.TwV.DelA.ActInv

theorem GlobalTheory.TwV.DelA.ActInv.det_inv_gl {n : ℕ} {F : Type} [Field F] (A : GL (Fin n) F) :
    ((A⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F).det = (A : Matrix (Fin n) (Fin n) F).det⁻¹ := by sorry
