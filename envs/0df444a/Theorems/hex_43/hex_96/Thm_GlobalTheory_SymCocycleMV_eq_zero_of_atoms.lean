-- Prove2me | Theorems.hex_43.hex_96.Thm_GlobalTheory_SymCocycleMV_eq_zero_of_atoms
-- name    : GlobalTheory.SymCocycleMV.eq_zero_of_atoms
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:40:52.711955+00:00
-- url     : https://prove2.me/theorems/43969d49-a709-591e-ba8a-adfef9f37015
-- title:
--   Sym Cocycle MV: eq zero of atoms
-- statement:
--   The Sym Cocycle MV construction uses the eq zero of atoms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEqSmulProdChoose.lean#L82-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEqSmulProdChoose.lean#L82-L98

import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_38.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEqSmulProdChoose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option autoImplicit false
open GlobalTheory GlobalTheory.SymCocycleMV
variable {p : ℕ} [hp : Fact p.Prime] {M : Type} [AddCommGroup M] {d : ℕ}

theorem GlobalTheory.SymCocycleMV.eq_zero_of_atoms (n : Fin d →₀ ℕ) (c : (Fin d →₀ ℕ) → M)
    (hu : ∀ k : ℕ, Nat.Coprime k p → Function.Bijective fun m : M => k • m) (hrel : IsRel n c)
    (hat : ∀ i j, p ^ j ≤ n i → Finsupp.single i (p ^ j) ≠ n → c (Finsupp.single i (p ^ j)) = 0) :
    ∀ a, a ≤ n → a ≠ 0 → a ≠ n → c a = 0 := by sorry
