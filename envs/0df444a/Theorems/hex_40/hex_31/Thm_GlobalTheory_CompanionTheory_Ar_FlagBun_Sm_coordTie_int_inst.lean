-- Prove2me | Theorems.hex_40.hex_31.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_Sm_coordTie_int_inst
-- name    : GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.coordTie_int_inst
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:55:24.115187+00:00
-- url     : https://prove2.me/theorems/4031fd05-6631-477b-af02-968ed6eda660
-- title:
--   Sm: coord Tie int inst
-- statement:
--   The Sm construction uses the coord Tie int inst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FlagFramesGenericModelRight.lean#L25-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FlagFramesGenericModelRight.lean#L25-L27

import Mathlib
import Definitions.hex_0a.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProdUpdateDiv
import Definitions.hex_9a.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkMap
import Definitions.hex_b8.hex_76.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIsLocalRingIsFractionRingStalk
import Definitions.hex_6d.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DominatingPiecesSmoothStatement
import Definitions.hex_71.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PieceLocalizationAtElementStatement
import Definitions.hex_d6.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TwistedFrameInChartStatement
import Definitions.hex_07.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ChartFrameMatrixRegularStatement
import Definitions.hex_3f.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrameMatricesRegularGenericStatement
import Definitions.hex_3b.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagFramesGenericModelRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.FlagBun.Sm
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.FlagBun.Sm

theorem GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.coordTie_int_inst {X : Scheme.{0}} {F : Type} [Field F] {ξ : Spec (CommRingCat.of F) ⟶ X} {κ : Type} {x : κ → F}
    (inst : Algebra ℤ F) (h : @CoordTie X F _ ℤ _ inst ξ κ x) : @CoordTie X F _ ℤ _ (Ring.toIntAlgebra F) ξ κ x := by sorry
