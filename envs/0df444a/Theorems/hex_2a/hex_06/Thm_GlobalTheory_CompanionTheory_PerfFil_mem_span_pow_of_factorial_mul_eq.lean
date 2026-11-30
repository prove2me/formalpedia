-- Prove2me | Theorems.hex_2a.hex_06.Thm_GlobalTheory_CompanionTheory_PerfFil_mem_span_pow_of_factorial_mul_eq
-- name    : GlobalTheory.CompanionTheory.PerfFil.mem_span_pow_of_factorial_mul_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T21:32:27.284024+00:00
-- url     : https://prove2.me/theorems/2a06c7c2-d424-5a70-b7fc-1de4633e3ea0
-- title:
--   Perf Fil: mem span pow of factorial mul eq
-- statement:
--   The Perf Fil construction uses the mem span pow of factorial mul eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsDividedPowersOnReductions.lean#L14-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsDividedPowersOnReductions.lean#L14-L55

import Mathlib
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_b3.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DividedPowerQuotientExists
import Definitions.hex_b5.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CrystallineFiltrationMultiplicativeStatement
import Definitions.hex_fb.hex_73.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiltrationDividedPowerStructuresStatement
import Definitions.hex_43.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsDividedPowersOnReductions
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.PAlg
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PerfFil

theorem GlobalTheory.CompanionTheory.PerfFil.mem_span_pow_of_factorial_mul_eq {S : Type} [CommRing S] (hS : R.TF S) {l : ℕ}
    (hl : l.Prime) (n : ℕ) {x : S} (hx : x ∈ Ideal.span {(l : S) ^ n}) {k : ℕ} (hk : k ≠ 0)
    {y : S} (e : (k.factorial : S) * y = x ^ k) : y ∈ Ideal.span {(l : S) ^ n} := by sorry
