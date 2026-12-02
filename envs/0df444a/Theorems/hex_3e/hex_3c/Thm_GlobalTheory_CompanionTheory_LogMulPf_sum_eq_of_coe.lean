-- Prove2me | Theorems.hex_3e.hex_3c.Thm_GlobalTheory_CompanionTheory_LogMulPf_sum_eq_of_coe
-- name    : GlobalTheory.CompanionTheory.LogMulPf.sum_eq_of_coe
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T10:44:45.611641+00:00
-- url     : https://prove2.me/theorems/3e3c51ac-cb51-5d60-93c3-0557f37551be
-- title:
--   Log Mul Pf: sum eq of coe
-- statement:
--   The Log Mul Pf construction uses the sum eq of coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FactorialAcr.lean#L44-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FactorialAcr.lean#L44-L54

import Mathlib
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Definitions.hex_44.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FactorialAcr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry Opposite GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LogMulPf

theorem GlobalTheory.CompanionTheory.LogMulPf.sum_eq_of_coe {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (T : Subalgebra R S) (f f' f'' : ℕ → T)
    (N : ℕ) (c : T)
    (e : ∑ k ∈ Finset.range N, (-1) ^ k * (k.factorial : S) * (f'' (k + 1) : S) =
      ∑ k ∈ Finset.range N, (-1) ^ k * (k.factorial : S) * (f (k + 1) : S) +
      ∑ k ∈ Finset.range N, (-1) ^ k * (k.factorial : S) * (f' (k + 1) : S) + (N.factorial : S) * (c : S)) :
    ∑ k ∈ Finset.range N, (-1) ^ k * (k.factorial : T) * f'' (k + 1) =
      ∑ k ∈ Finset.range N, (-1) ^ k * (k.factorial : T) * f (k + 1) +
      ∑ k ∈ Finset.range N, (-1) ^ k * (k.factorial : T) * f' (k + 1) + (N.factorial : T) * c := by sorry
