-- Prove2me | Theorems.hex_23.hex_34.Thm_OptHT_small_x_spec
-- name    : OptHT.small_x_spec
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-11T12:30:58.292915+00:00
-- url     : https://prove2.me/theorems/23342fc4-ad2e-5f26-ac99-e093fc8966ea
-- title:
--   SmallHT bin-table machine meeting the white-box BinSpec interface
-- statement:
--   (P2). For `⌈log₂ n⌉ ≥ 1089`, `(⌈log₂ n⌉+1)^4 ≤ w`, `32n ≤ 2^w` there is a
--   960-register SmallX bin-table machine meeting `BinSpec` (layout and stash placement depending only on
--   the hash vector, uniformly random and independent of the trace, `L = 3·2^j` slots, stash
--   `min(2(s+1), n)`), all spec traces of length `≤ 2^1090·n` (lookups exactly 24) touching addresses
--   `< 2^1090·n`, with the same cuckoo failure bound.
-- source:
--   Asharov, Komargodski, Lin, Nayak, Peserico, Shi, OptORAMa: Optimal Oblivious RAM, eprint 2018/892, https://eprint.iacr.org/2018/892, Section 8 (Theorem 8.8, CombHT); intermediate lemma of the comb_ht_x proof

import Mathlib
import Definitions.hex_4f.hex_5a.Def_OblivHTSpec

-- Rationale: the SmallX table (CombHT bins when log log lambda >= 121) as a white-box sub-table; its proof is the SmallX machine library (~1.4 MB, needs the same pruning as small_ht_x), so it must live in its own file(s).

set_option autoImplicit false

namespace OptHT

open OblivRAM OblivHT OblivHT2 OblivHTSpec

/-- **White-box bin table (SmallX, large regime).** For `⌈log₂ n⌉ ≥ 1089`,
`(⌈log₂ n⌉ + 1)^4 ≤ w` and `32n ≤ 2^w`, with `j = ⌈log₂ n⌉ + 4`, `L = 3·2^j` table slots and
`m = min (2(s+1)) n` exported stash slots, there is a `960`-register machine meeting `BinSpec`
(hash `hsh j`, good event `GoodC j s`), all of whose spec traces (build traces in the support of
`ν`, extract trace `te`, lookup traces `LT b`) have length `≤ 2^1090·n` (lookup traces exactly
`24`) and touch addresses `< 2^1090·n`, and `Pr_O[¬GoodC j s O I] ≤ 4(s+1)!/(32n)^(s+1)`. -/
theorem small_x_spec (w n s : ℕ) (hw : (Nat.clog 2 n + 1) ^ 4 ≤ w) (hnw : 32 * n ≤ 2 ^ w)
    (hc : 1089 ≤ Nat.clog 2 n) :
    ∃ (M : Machine w 960) (fuel : ℕ) (Λ : Type) (iF : Fintype Λ) (iN : Nonempty Λ)
      (act : Equiv.Perm (Fin n) → Equiv.Perm Λ)
      (lay : (Fin n → Option (Bins (Nat.clog 2 n + 4))) → Λ →
        Fin (3 * 2 ^ (Nat.clog 2 n + 4)) → Option (Fin n))
      (stp : (Fin n → Option (Bins (Nat.clog 2 n + 4))) → Λ →
        Fin (min (2 * (s + 1)) n) → Option (Fin n))
      (ν : PMF Trace) (Z : Type) (κE : (Fin (3 * 2 ^ (Nat.clog 2 n + 4)) → Bool) → PMF Z)
      (θ' : (Fin (3 * 2 ^ (Nat.clog 2 n + 4)) → Bool) → Z → Fin n →
        Option (Fin (3 * 2 ^ (Nat.clog 2 n + 4))))
      (Rep : Oracle w → (Fin (3 * 2 ^ (Nat.clog 2 n + 4)) → Option (Fin n)) → (Fin n → Elem w) →
        Regs w 960 → Mem w → Prop)
      (te : Trace) (LT : Bins (Nat.clog 2 n + 4) → Trace),
      BinSpec M id fuel (Nat.clog 2 n + 4) (min (2 * (s + 1)) n) s (3 * 2 ^ (Nat.clog 2 n + 4))
        Λ act lay stp ν Z κE θ' Rep te LT ∧
      (∀ t ∈ ν.support, t.length ≤ 2 ^ 1090 * n ∧ ∀ e ∈ t, e.2 < 2 ^ 1090 * n) ∧
      te.length ≤ 2 ^ 1090 * n ∧ (∀ e ∈ te, e.2 < 2 ^ 1090 * n) ∧
      (∀ b, (LT b).length = 24 ∧ ∀ e ∈ LT b, e.2 < 2 ^ 1090 * n) ∧
      ∀ I : Fin n → Elem w, DistinctKeys I →
        ((PMF.uniformOfFintype (Oracle w)).toOuterMeasure
          {O | ¬ GoodC (Nat.clog 2 n + 4) s O I}).toReal ≤
          4 * ((s + 1).factorial : ℝ) / (32 * (n : ℝ)) ^ (s + 1) := by
  sorry

end OptHT
