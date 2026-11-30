-- Prove2me | Theorems.hex_06.hex_6c.Thm_PositivityTheory_HtPt_Rc_colen_trivial
-- name    : PositivityTheory.HtPt.Rc.colen_trivial
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T23:39:21.43685+00:00
-- url     : https://prove2.me/theorems/066c96ff-3ec6-4509-bbfe-4068e0d8fa76
-- title:
--   Rc: colen trivial
-- statement:
--   The Rc construction uses the colen trivial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/RcFlag.lean#L50-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/RcFlag.lean#L50-L87

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_b8.hex_50.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RangeSubtypeEq
import Definitions.hex_dc.hex_bf.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_Invres
import Definitions.hex_bb.hex_08.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HasLenOfEquiv
import Definitions.hex_f0.hex_cf.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RcFlag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Rc
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C] {F : Type} [Field F]
variable {N Q : Type} [AddCommGroup N] [AddCommGroup Q] [Module F N] [Module F Q]
variable {v : Valuation C NNReal}

theorem PositivityTheory.HtPt.Rc.colen_trivial [IsAlgClosed C] [CharZero C] (hv : v.Integers R) {T : Type} [AddCommGroup T]
    [Fintype T] [DecidableEq T] [Subsingleton T] (A : HopfOrder (C := C) R T) (c : NNReal)
    (hc : HasColen R v A.carrier c) : c = 1 := by sorry
