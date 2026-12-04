-- Prove2me | Theorems.hex_16.hex_7a.Thm_GlobalTheory_SymCocycleMV_atom_line
-- name    : GlobalTheory.SymCocycleMV.atom_line
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T09:41:33.284289+00:00
-- url     : https://prove2.me/theorems/167a58b4-5ea0-500c-ae55-972bffcbe813
-- title:
--   Sym Cocycle MV: atom line
-- statement:
--   The Sym Cocycle MV construction uses the atom line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEqSmulProdChoose.lean#L123-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEqSmulProdChoose.lean#L123-L168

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

theorem GlobalTheory.SymCocycleMV.atom_line (n : Fin d →₀ ℕ) (c : (Fin d →₀ ℕ) → M)
    (hu : ∀ k : ℕ, Nat.Coprime k p → Function.Bijective fun m : M => k • m) (hrel : IsRel n c)
    (hsym : IsSym n c) (i0 : Fin d) (s K : ℕ) (hN : n i0 = p ^ s * K) (hK : 2 ≤ K)
    (hK' : ∀ j, s < j → p ^ j < n i0 → ¬ p ∣ (n i0 - p ^ j) / p ^ s)
    (h0 : c (Finsupp.single i0 (p ^ s)) = 0) :
    ∀ j, p ^ j < n i0 → c (Finsupp.single i0 (p ^ j)) = 0 := by sorry
