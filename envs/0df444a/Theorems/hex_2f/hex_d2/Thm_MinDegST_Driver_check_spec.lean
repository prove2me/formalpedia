-- Prove2me | Theorems.hex_2f.hex_d2.Thm_MinDegST_Driver_check_spec
-- name    : MinDegST.Driver.check_spec
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-04T00:13:12.257383+00:00
-- url     : https://prove2.me/theorems/2fd2039a-9ae1-55ef-a794-0ac296752160
-- title:
--   Verification of a returned forest
-- statement:
--   Given the memory left by a subroutine run, the verification code either accepts a forest of the graph with degree at most $k+1$ and the required progress, replacing the current forest and setting status 1, or sets status 0, leaves the forest unchanged, and no such forest is shown by that memory; it runs in $O(n\log n)$ steps.
-- source:
--   Helper for the formalization of Faster Algorithms for Minimum Degree Spanning Tree, STOC 2027 submission 959, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/959.pdf (no DOI), helper for Theorem 1.1

import Definitions.hex_fb.hex_77.Def_MinDegST_DriverProgram

set_option autoImplicit false

namespace MinDegST.Driver

open MinDegST.RAM MinDegST.Sim Function

theorem check_spec {Vo k b : ℕ} {q : Par} {σ : Regs} {F : List (ℕ × ℕ)} {s : ℕ → ℤ}
    {Q : ℕ → Regs → Prop}
    (hq : Static q σ) (hB : 128 ≤ q.B) (hVin : 4 + 2 * q.m + 2 * q.n ≤ q.V)
    (hb : q.BL ≤ b) (hVo : b + q.V + 4 ≤ Vo) (hbig : q.C * q.n * q.n + q.n * q.n + 100 ≤ Vo)
    (h20 : σ 20 = k) (h21 : σ 21 = F.length) (h22 : σ 22 = 1) (h23 : σ 23 = b)
    (h24 : σ 24 = (q.n - F.length : ℕ)) (hF : F.length + 2 ≤ q.n)
    (hs : ∀ j ≤ q.V, σ (b + j) = s j) (hsV : ∀ j, (s j).natAbs ≤ q.V)
    (hQ : ∀ t σ', t ≤ vcost q → Verified q k F s σ σ' →
      (∀ a, a ≠ 21 → a ≠ 22 → (a < 30 ∨ 100 ≤ a) → (a < q.PA ∨ q.BS ≤ a) → σ' a = σ a) →
      Q t σ') :
    Runs Vo check σ Q := by
  sorry

end MinDegST.Driver
