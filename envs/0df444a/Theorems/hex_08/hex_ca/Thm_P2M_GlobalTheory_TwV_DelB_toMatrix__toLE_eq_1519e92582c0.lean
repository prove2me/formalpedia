-- Prove2me | Theorems.hex_08.hex_ca.Thm_P2M_GlobalTheory_TwV_DelB_toMatrix__toLE_eq_1519e92582c0
-- name    : P2M_GlobalTheory_TwV_DelB_toMatrix__toLE_eq_1519e92582c0
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-17T23:41:21.671425+00:00
-- url     : https://prove2.me/theorems/08caa44c-efbb-57ae-ae8a-dd47540e5f38
-- title:
--   P2 M Global Theory Tw V Del B to Matrix  to LE eq 1519e92582c0: P2 M Global Theory Tw V Del B to Matrix  to LE eq 1519e92582c0
-- statement:
--   The P2 M Global Theory Tw V Del B to Matrix  to LE eq 1519e92582c0 construction uses the P2 M Global Theory Tw V Del B to Matrix  to LE eq 1519e92582c0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ChangedFrameEqCoordMulInvMulBasis.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ChangedFrameEqCoordMulInvMulBasis.lean#L24-L26

import Mathlib
import Definitions.hex_b3.hex_55.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Reframe
import Definitions.hex_73.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DecompositionUnitaryMulStarEqOneStatement
import Definitions.hex_57.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChangedFrameEqCoordMulInvMulBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.MainNotions Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F Formalism.L2.KerInert Formalism.UG Formalism.MainNotions.G.KAat Formalism.MainNotions.G.CmpJ Formalism.L2.Forms Formalism.L2.KerInert.SecondKernelInstances Formalism.L2.KerInert.SecondKernelSeries Formalism.L2.KerInert.QuadraticBaseChangeGL3 Formalism.L2.KerInert.SecondKernelDifference Formalism.L2.KerInert.SecondKernelHermitian GlobalTheory.TwU GlobalTheory.TwV GlobalTheory.TwV.DelB TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.DelB
variable {E : Type} [Field E]

theorem P2M_GlobalTheory_TwV_DelB_toMatrix__toLE_eq_1519e92582c0 {n : ℕ} (g : GL (Fin n) E) : LinearMap.toMatrix' (toLE g).toLinearMap = (g : Matrix (Fin n) (Fin n) E) := by sorry

alias «GlobalTheory».«TwV».«DelB».«toMatrix'_toLE_eq» := P2M_GlobalTheory_TwV_DelB_toMatrix__toLE_eq_1519e92582c0
