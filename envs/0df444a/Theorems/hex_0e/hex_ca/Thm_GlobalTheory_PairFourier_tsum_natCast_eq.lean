-- Prove2me | Theorems.hex_0e.hex_ca.Thm_GlobalTheory_PairFourier_tsum_natCast_eq
-- name    : GlobalTheory.PairFourier.tsum_natCast_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T07:43:15.161001+00:00
-- url     : https://prove2.me/theorems/0eca7e11-521a-5a53-a34b-d19777510108
-- title:
--   Pair Fourier: tsum nat Cast eq
-- statement:
--   The Pair Fourier construction uses the tsum nat Cast eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TsumNatCastEq.lean#L16-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TsumNatCastEq.lean#L16-L35

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_5b.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TsumNatCastEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField
open scoped nonZeroDivisors
open GlobalTheory.LatVal GlobalTheory.LatJet
open GlobalTheory GlobalTheory.PairFourier
open GlobalTheory.IndefiniteRowSideFullHecke.OmegaFactorization

theorem GlobalTheory.PairFourier.tsum_natCast_eq {ι : Type} (n : ι → ℕ) (h : Summable (fun i ↦ (n i : ℂ))) :
    ∃ m : ℕ, ∑' i, (n i : ℂ) = m := by sorry
