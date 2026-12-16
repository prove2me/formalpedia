-- Prove2me | Theorems.hex_39.hex_94.Thm_GlobalTheory_DiagWeil_diag_psum
-- name    : GlobalTheory.DiagWeil.diag_psum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T22:33:45.718283+00:00
-- url     : https://prove2.me/theorems/39947e47-c66b-5502-904f-e3ddace44dcc
-- title:
--   Diag Weil: diag psum
-- statement:
--   The Diag Weil construction uses the diag psum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CommutatorPairingDiagonalMumfordBundle.lean#L24-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CommutatorPairingDiagonalMumfordBundle.lean#L24-L28

import Mathlib
import Definitions.hex_73.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Uniformised
import Definitions.hex_5f.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAHOfIsFactorAH
import Definitions.hex_c6.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsFactorAHLamDiag
import Definitions.hex_e7.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppellHumbertFactorOfHermitian
import Definitions.hex_67.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilPairingRiemannForm
import Definitions.hex_d8.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelAmpleSpreadSubring
import Definitions.hex_de.hex_59.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsPELTripleOfDenseFibres
import Definitions.hex_6a.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPrimitiveNormalisation
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_ef.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommutatorPairingDiagonalMumfordBundle
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PELU
open scoped Matrix
open GlobalTheory.UPel.HT
set_option autoImplicit false
noncomputable section
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.DiagWeil

theorem GlobalTheory.DiagWeil.diag_psum (A : Over (Sp ℂ)) [GrpObj A] [IsCommMonObj A] (I : Finset (Fin 2)) :
    lift (𝟙 A) (𝟙 A) ≫ psum A (x2 A) I = psum A ![𝟙 A, 𝟙 A] I := by sorry
