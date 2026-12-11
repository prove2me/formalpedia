-- Prove2me | Theorems.hex_46.hex_7a.Thm_OptHT_comb_ht_x
-- name    : OptHT.comb_ht_x
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-10T17:31:18.767485+00:00
-- url     : https://prove2.me/theorems/467ad1fc-4361-5eed-ba10-f39c97ff9e76
-- title:
--   Theorem 8.8 (CombHT), composable variant: constant Lookup, exported stashes
-- statement:
--   Let $\ell=\lfloor\log_2\lambda\rfloor$ and $L=\lceil\log_2n\rceil$. For all $w,n,\lambda\in\mathbb N$ with $\lambda\ge2^{16}$, $n\ge\ell^{11}$, $32n\le2^w$ and $w\ge(10(\lfloor\log_2\ell\rfloor+1))^4$, there is a family $(M_\tau)$ of hash-table machines with $993$ word registers and one fuel bound such that for all $\tau<2^w$:
--
--   1. $M_\tau$ queries the random oracle only at points $x$ with $x_2=\tau$;
--   2. with two exported stashes (overflow-pile stash and merged stash) of $4(\ell+1)$ slots each, in every completed run Build and Extract each make at most
--   $$2^{1140}\,n\Bigl(1+\frac{L}{\ell^2}\Bigr)$$
--   memory accesses, each Lookup at most $2^{1140}$, and every address is $<2^{1140}n$;
--   3. the table is $n^2\ell^{-\ell/2}$-statistically secure in the sense of `HTSecureX`.
-- source:
--   Asharov, Komargodski, Lin, Nayak, Peserico, Shi, OptORAMa: Optimal Oblivious RAM, eprint 2018/892 (Nov 2020 version), https://eprint.iacr.org/2018/892, Theorem 8.8, Construction 8.7, Remark 8.10, Construction 9.1 step 6(e)ii-iii

import Mathlib
import Definitions.hex_fb.hex_11.Def_OblivHT2

namespace OptHT

open OblivRAM OblivHT OblivHT2

/-- **CombHT (Theorem 8.8) as used by OptORAMa (Remark 8.10, Construction 9.1): instance tag,
exported stashes, `O(1)` Lookup, linear space.** Let `ℓ = ⌊log₂ λ⌋` with `λ ≥ 2^16`,
`n ≥ ℓ^11`, `32 n ≤ 2^w`, `w ≥ (10 (⌊log₂ ℓ⌋ + 1))^4`. There is a family of hash-table machines
with `993` registers (`K = 990`) indexed by a tag `τ` (queries only at `x 2 = τ`) whose `Build`
and `Extract` cost at most `2^1140 · n · (1 + ⌈log₂ n⌉ / ℓ²)`, each `Lookup` at most `2^1140`
(constant: the overflow-pile stash and the merged stash are exported to the caller), all
addresses `< 2^1140 · n`, and which, exporting the overflow-pile stash and the merged stash
(`4 (ℓ + 1)` slots each), is
`n² · ℓ^(-ℓ/2)`-secure. `comb_ht` follows by a wrapper that keeps and scans the stash. -/
theorem comb_ht_x (w n lam : ℕ) (hlam : 2 ^ 16 ≤ lam) (hn : (Nat.log 2 lam) ^ 11 ≤ n)
    (hnw : 32 * n ≤ 2 ^ w) (hw : (10 * (Nat.log 2 (Nat.log 2 lam) + 1)) ^ 4 ≤ w) :
    ∃ (M : ℕ → Machine w 990) (fuel : ℕ), ∀ τ : ℕ, τ < 2 ^ w →
      QueriesWithin (M τ) τ 0 (2 ^ w) ∧
      HTCostX n (4 * (Nat.log 2 lam + 1)) (4 * (Nat.log 2 lam + 1)) (M τ) fuel
        (2 ^ 1140 * n * (1 + (Nat.clog 2 n : ℝ) / (Nat.log 2 lam : ℝ) ^ 2))
        (2 ^ 1140)
        (2 ^ 1140 * n * (1 + (Nat.clog 2 n : ℝ) / (Nat.log 2 lam : ℝ) ^ 2))
        (2 ^ 1140 * n) ∧
      HTSecureX n (4 * (Nat.log 2 lam + 1)) (4 * (Nat.log 2 lam + 1)) (M τ) fuel
        ((n : ℝ) ^ 2 * ((Nat.log 2 lam : ℝ) ^ ((Nat.log 2 lam : ℝ) / 2))⁻¹) := by
  sorry

end OptHT
