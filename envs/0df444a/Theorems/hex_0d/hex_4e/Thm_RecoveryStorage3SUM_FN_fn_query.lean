-- Prove2me | Theorems.hex_0d.hex_4e.Thm_RecoveryStorage3SUM_FN_fn_query
-- name    : RecoveryStorage3SUM.FN.fn_query
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T04:38:52.432653+00:00
-- url     : https://prove2.me/theorems/0d4e834f-2eb7-4975-ade9-e92eda551b89
-- title:
--   Query of the rainbow-table inverter on the oracle word RAM
-- statement:
--   Fix $D\ge1$. There are $b_0$, constants $C,e$, and a coin-free query program $Q$ for the oracle word RAM with the following property.
--
--   Let $b\ge b_0$, let $1\le T\le N$, let $f:[N]\to[N]$, and let $dr$ be coin values in $[P]$. Suppose a memory stores the words of the layout `RecoveryStorage3SUM_FNLayout` for $dr$. Then for every $y<N$, the program $Q$, started on the query memory holding that string and $y$:
--
--   1. halts within $\lceil C\log^e(N+2)\,T\rceil$ steps;
--   2. answers exactly as the inverter `RecoveryStorage3SUM_FN` answers $y$ with coin values $dr$.
--
--   This is the query half of the machine part of Lemma 2.3.
-- source:
--   Carmel, Kosoburd, Krauthgamer, STOC 2027 submission #561, Lemma 2.3 (Fiat–Naor), p.6, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/561.pdf

import Mathlib
import Definitions.hex_e6.hex_93.Def_MatroidSensOracle_WordRAM
import Definitions.hex_f6.hex_e2.Def_RecoveryStorage3SUM_Adaptive_Protocol
import Definitions.hex_b6.hex_51.Def_RecoveryStorage3SUM_Adaptive_OracleMachine
import Definitions.hex_07.hex_36.Def_RecoveryStorage3SUM_FNLayout

set_option autoImplicit false

namespace RecoveryStorage3SUM.FN

open MatroidSensOracle RecoveryStorage3SUM.Adaptive in
theorem fn_query (D : ℕ) (hD : 1 ≤ D) :
    ∃ (b₀ e : ℕ) (C : ℝ) (Q : List OInstr), 0 < C ∧ OCoinFree Q ∧
      ∀ b, b₀ ≤ b → ∀ (N T : ℕ) (f : ℕ → ℕ), 1 ≤ N → 1 ≤ T → T ≤ N → IsSelfMap N f →
        ∀ (dr : ℕ → ℕ), (∀ i, dr i < (params N T D f).P) →
        ∀ mP : ℤ → BitVec (wordWidth b N), StoredAs (storedList N T D f dr) mP →
        ∀ y < N, ∀ ω' : Coins, ∃ m,
          oexec N f Q ω' ⌈C * Real.log ((N : ℝ) + 2) ^ e * (T : ℝ)⌉₊ 0 0
              (queryMemory (wordWidth b N) mP [(y : ℤ)]) = some m ∧
            decodeAnswer m = fnQuery N T D f dr y := by sorry

end RecoveryStorage3SUM.FN
