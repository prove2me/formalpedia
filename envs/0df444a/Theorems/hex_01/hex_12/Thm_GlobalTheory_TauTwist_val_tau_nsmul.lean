-- Prove2me | Theorems.hex_01.hex_12.Thm_GlobalTheory_TauTwist_val_tau_nsmul
-- name    : GlobalTheory.TauTwist.val_tau_nsmul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:44:54.14632+00:00
-- url     : https://prove2.me/theorems/011230ae-fa66-5931-ba01-7ba5b56ffa36
-- title:
--   Tau Twist: val tau nsmul
-- statement:
--   The Tau Twist construction uses the val tau nsmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/NonemptyFiniteNormalising.lean#L44-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/NonemptyFiniteNormalising.lean#L44-L57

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
variable {T : Over (Sp R)} (κ : T ⟶ TK R) {z : T.left} {J : (T.left ⟶ D.P.A.left) → D.P.L.ι} (hJ : Good D.P.L z J)
include hJ
variable (hB : D.TauBimult)
include hB

theorem GlobalTheory.TauTwist.val_tau_nsmul (k : ℕ) (a b : D.X) :
    val (D.tau (k • a) b) κ.left z J * cubN (th D z J) k 1 (cP D T a) (cP D T b) = val (D.tau a b) κ.left z J ^ k := by sorry
