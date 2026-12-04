-- Prove2me | Theorems.hex_2b.hex_a8.Thm_P2M_GlobalTheory_Katz_CoefChange_map_subst__146c380697b2
-- name    : P2M_GlobalTheory_Katz_CoefChange_map_subst__146c380697b2
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:10:55.270217+00:00
-- url     : https://prove2.me/theorems/2ba863f9-d726-53b8-81d7-4f4310d76bec
-- title:
--   P2 M Global Theory Katz Coef Change map subst  146c380697b2: P2 M Global Theory Katz Coef Change map subst  146c380697b2
-- statement:
--   The P2 M Global Theory Katz Coef Change map subst  146c380697b2 construction uses the P2 M Global Theory Katz Coef Change map subst  146c380697b2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapCoboundarySwapPullbackCommute.lean#L30-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapCoboundarySwapPullbackCommute.lean#L30-L33

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_3b.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapCoboundarySwapPullbackCommute
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup
open GlobalTheory
open GlobalTheory.Katz
open GlobalTheory.Katz.CoefChange
variable {R S : Type} [CommRing R] [CommRing S] {d : ℕ} {τ : Type}

theorem P2M_GlobalTheory_Katz_CoefChange_map_subst__146c380697b2 (r : R →+* S) {σ : Type} [Finite σ] (a : σ → MvPowerSeries τ R)
    (ha : ∀ i, constantCoeff (a i) = 0) (f : MvPowerSeries σ R) :
    map r (subst a f) = subst (fun i => map r (a i)) (map r f) := by sorry

alias «GlobalTheory».«Katz».«CoefChange».«map_subst'» := P2M_GlobalTheory_Katz_CoefChange_map_subst__146c380697b2
