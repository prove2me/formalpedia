-- Prove2me | Theorems.hex_3b.hex_91.Thm_GlobalTheory_SmallSecondRoot_coeff_smul_pow_char
-- name    : GlobalTheory.SmallSecondRoot.coeff_smul_pow_char
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T09:44:36.660365+00:00
-- url     : https://prove2.me/theorems/3b91edd2-4196-589e-a9c2-f01011f0a37e
-- title:
--   Small Second Root: coeff smul pow char
-- statement:
--   The Small Second Root construction uses the coeff smul pow char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegralCoboundaryOneCongrFrobenius.lean#L42-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegralCoboundaryOneCongrFrobenius.lean#L42-L53

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_b8.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapComb
import Definitions.hex_09.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralCoboundaryOneCongrFrobenius
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open GlobalTheory GlobalTheory.SmallSecondRoot

theorem GlobalTheory.SmallSecondRoot.coeff_smul_pow_char {σ k : Type} [DecidableEq σ] [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (f : MvPowerSeries σ k) (β : σ →₀ ℕ) : coeff (p • β) (f ^ p) = coeff β f ^ p := by sorry
