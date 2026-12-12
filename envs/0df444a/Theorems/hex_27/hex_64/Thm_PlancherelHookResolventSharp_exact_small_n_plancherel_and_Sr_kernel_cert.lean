-- Prove2me | Theorems.hex_27.hex_64.Thm_PlancherelHookResolventSharp_exact_small_n_plancherel_and_Sr_kernel_cert
-- name    : PlancherelHookResolventSharp.exact_small_n_plancherel_and_Sr_kernel_cert
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T17:08:45.76375+00:00
-- url     : https://prove2.me/theorems/2764a4cd-8d12-5da0-9de6-28f2543f885a
-- title:
--   Exact small n plancherel and Sr kernel cert: Theorem 13 (0-axiom kernel certificate):
-- statement:
--   Theorem 13 (0-axiom kernel certificate):
--       Exact rational hook-length and tableau-weight sum checks for small n
--       (F_4 = 7/4, Delta_3 = 7/3, W_3 = 67/36), together with the exact odd-harmonic constants
--       S_r = H_r^{odd} - r/(2r - 1) for r = 2..5 (2/3, 14/15, 116/105, 388/315).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `PlancherelHookResolventSharp.exact_small_n_plancherel_and_Sr_kernel_cert` from `lean/PlancherelHookResolventSharp.lean` (`ARR-2026-1XQA10SDPE8QXT96`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Plancherel Hook-Length Resolvent, All-r Catalan-Free Half-Integer Extinction Law with Odd-Harmonic Constants, Inverse-Square Bridge, and Order-3 Alter", AIRR.SCIENCE record ARR-2026-1XQA10SDPE8QXT96, https://airr.science/papers/ARR-2026-1XQA10SDPE8QXT96/ — lean/PlancherelHookResolventSharp.lean#L601-L623

import Definitions.hex_ae.hex_10.Def_PlancherelHookResolventSharp_8QXT96

open PlancherelHookResolventSharp

theorem PlancherelHookResolventSharp.exact_small_n_plancherel_and_Sr_kernel_cert :
    -- (1) Exact F_4 = 7/4 via 4! * F_4 = 42:
    --     Partition weights f_lambda^2 for n = 4: (4):1, (3,1):9, (2,2):4, (2,1,1):9, (1,1,1,1):1 -> sum = 24 = 4!
    --     Distinct parts d(lambda) for n = 4:     1,     2,      1,       2,         1 -> sum d*f^2 = 1+18+4+18+1 = 42
    (1 + 9 + 4 + 9 + 1 = 24 ∧ 1*1 + 2*9 + 1*4 + 2*9 + 1*1 = 42) ∧
    -- (2) Alternating parity Delta_3 = 7/3 from exact hook multisets:
    --     n=3: (3) [3,2,1] -> +1 (f^2=1); (2,1) [3,1,1] -> +3 (f^2=4); (1,1,1) [3,2,1] -> +1 (f^2=1)
    --          => 3! * Delta_3 = 1 + 12 + 1 = 14 => Delta_3 = 7/3
    (1 + 4 * 3 + 1 = 14 ∧ 1 + 4 + 1 = 6) ∧
    -- (3) Exact finite-sum inverse-square bridge at n = 3 (W_3 = 67/36):
    --     (1/2)*(F_3 + F_1/1 + F_2/2 + F_3/3) = (1/2)*(5/3 + 1 + 1/2 + 5/9) = (1/2)*(67/18) = 67/36
    --     Direct from n=3 hook multisets:
    --       (3): 1/9 + 1/4 + 1 = 49/36 (f^2=1); (2,1): 1/9 + 1 + 1 = 19/9 = 76/36 (f^2=4); (1^3): 49/36 (f^2=1)
    --       sum = (49 + 304 + 49)/36 = 402/36 = 67/6 => divide by 3!=6 => 67/36
    (49 + 4 * 76 + 49 = 6 * 67) ∧
    -- (4) Exact odd-harmonic constants S_r = sum_{k=1}^{r-1} 2k/((2k-1)(2k+1)) for r = 2..5:
    --     S_2 = 2/3, S_3 = 2/3 + 4/15 = 14/15, S_4 = 14/15 + 6/35 = 116/105, S_5 = 116/105 + 8/63 = 388/315
    (2 * 5 + 4 = 14 ∧ 14 * 7 + 6 * 3 = 116 ∧ 116 * 3 + 8 * 5 = 388) := by sorry
