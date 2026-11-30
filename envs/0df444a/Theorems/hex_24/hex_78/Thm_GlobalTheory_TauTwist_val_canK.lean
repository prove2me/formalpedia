-- Prove2me | Theorems.hex_24.hex_78.Thm_GlobalTheory_TauTwist_val_canK
-- name    : GlobalTheory.TauTwist.val_canK
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:44:40.471131+00:00
-- url     : https://prove2.me/theorems/2478a0a9-2e95-5500-9012-8810c8380e93
-- title:
--   Tau Twist: val can K
-- statement:
--   The Tau Twist construction uses the val can K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/NonemptyFiniteNormalising.lean#L93-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/NonemptyFiniteNormalising.lean#L93-L97

import Mathlib
import Definitions.hex_c6.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsScalarFormTraceForm
import Definitions.hex_34.hex_62.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_NonemptyFiniteNormalising
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TauTwist
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.TorusExt
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R}
variable {n : ℕ} (hc : ∀ y, D.c y ^ n = 1)
include hc

theorem GlobalTheory.TauTwist.val_canK (y y' : D.X) {T : Over (Sp R)} (κ : T ⟶ TK R) {z : T.left} {J} (hJ : Good D.P.L z J) :
    val (canK hc y y') κ.left z J = cubN (th D z J) n 1 (cP D T y) (cP D T y') ^ n := by sorry
