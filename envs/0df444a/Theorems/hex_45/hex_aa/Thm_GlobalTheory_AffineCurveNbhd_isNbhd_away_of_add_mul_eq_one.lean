-- Prove2me | Theorems.hex_45.hex_aa.Thm_GlobalTheory_AffineCurveNbhd_isNbhd_away_of_add_mul_eq_one
-- name    : GlobalTheory.AffineCurveNbhd.isNbhd_away_of_add_mul_eq_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:18:03.013433+00:00
-- url     : https://prove2.me/theorems/45aa3cd2-98f0-5ca6-9124-eb0560af45b2
-- title:
--   Affine Curve Nbhd: is Nbhd away of add mul eq one
-- statement:
--   The Affine Curve Nbhd construction uses the is Nbhd away of add mul eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsNbhdAwayOfAddMulEqOne.lean#L7-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsNbhdAwayOfAddMulEqOne.lean#L7-L68

import Mathlib
import Definitions.hex_89.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AwayHomCompAlgebraMap
import Definitions.hex_16.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNbhdAwayOfAddMulEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AffineCurveNbhd
open GlobalTheory GlobalTheory.AffineCurveNbhd

theorem GlobalTheory.AffineCurveNbhd.isNbhd_away_of_add_mul_eq_one (B A' : Type) [CommRing B] [CommRing A'] [Algebra B A'] (f : B) (h c : A')
    (hN : IsNbhd B A' f) (hh : h + algebraMap B A' f * c = 1) : IsNbhd B (Localization.Away h) f := by sorry
