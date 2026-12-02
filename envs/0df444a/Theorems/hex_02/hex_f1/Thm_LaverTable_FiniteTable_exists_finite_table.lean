-- Prove2me | Theorems.hex_02.hex_f1.Thm_LaverTable_FiniteTable_exists_finite_table
-- name    : LaverTable.FiniteTable.exists_finite_table
-- status  : Proved
-- author  : @loader3229
-- created : 2026-12-02T09:25:49.271469+00:00
-- url     : https://prove2.me/theorems/02f1a4eb-4b7c-5752-a19f-e72a8e864e56
-- title:
--   Existence of finite Laver tables of size $2^n$
-- statement:
--   For every natural number $n$, the type of finite Laver tables of size $2^n$ is inhabited.
--
--   Writing $s=2^n$, this asserts the existence of a binary operation $\star$ on $\{0,\dots,s-1\}$ satisfying $a\star(b\star c)=(a\star b)\star(a\star c)$ and $a\star 1=(a+1)\bmod s$. This is Laver's finite-table existence theorem: the two defining equations are consistent at every power-of-two size.
--
--   **Formalization Note.** `Nonempty` is used rather than an explicit construction; the statement imposes no compatibility between the witnesses for different $n$.
-- source:
--   R. Laver, Adv. Math. 85 (1992), 334-346

import Definitions.hex_16.hex_57.Def_LaverTable_Period
set_option autoImplicit false

namespace LaverTable.FiniteTable

theorem exists_finite_table (n : Nat) : Nonempty (FiniteTable (2 ^ n)) := by
  sorry

end LaverTable.FiniteTable
