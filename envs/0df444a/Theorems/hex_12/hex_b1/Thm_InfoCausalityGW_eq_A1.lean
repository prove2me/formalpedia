-- Prove2me | Theorems.hex_12.hex_b1.Thm_InfoCausalityGW_eq_A1
-- name    : InfoCausalityGW.eq_A1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:38:54.32612+00:00
-- url     : https://prove2.me/theorems/12b110d5-bd47-5037-bb89-9c0985fca491
-- title:
--   Eq. (A1) — the ghostworld hierarchy L ⊆ GW_{n+1} ⊆ GW_n ⊆ ⋯ ⊆ GW_0 = NS
-- statement:
--   In every Bell scenario, $L\subseteq GW_{n+1}\subseteq GW_n\subseteq\cdots\subseteq GW_0=NS$: every local behaviour lies in every $GW_n$, $GW_{n+1}\subseteq GW_n$ for every $n$, and $GW_0$ is the set of normalized non-signalling behaviours.
--
--   Differences from the source:
--   - generalization: the (m, m, d, d) Bell scenario (p. 2; restricted "for ease of presentation", p. 3) → any finite scenario (IA, IB, OA, OB), allowing mA ≠ mB and dA ≠ dB; reason: specializes to the source with IA = IB = Fin m, OA = OB = Fin d; the paper notes the results should hold in every (mA, mB, dA, dB) scenario (p. 3)
--   - encoding: a Bell scenario with inputs [m] and outputs [d] → arbitrary finite types IA, IB, OA, OB, each nonempty (Nonempty instances); reason: [m], [d] with m, d ≥ 1; a scenario without inputs or outputs has no measurements; only these empty degenerate scenarios are excluded
-- source:
--   arXiv:2610.06604v1, Eq. (A1), p. 13

import Mathlib
import Definitions.hex_cb.hex_da.Def_InfoCausalityGW_Ghostworld

namespace InfoCausalityGW

open scoped BigOperators
open Classical

/-- **Eq. (A1)** (arXiv:2610.06604v1, p. 13): `L ⊆ GW_{n+1} ⊆ GW_n ⊆ ⋯ ⊆ GW_0 = NS`, in every
Bell scenario: every local behaviour lies in every `GW n`, `GW (n+1) ⊆ GW n`, and `GW 0` is the
set of normalized non-signalling behaviours. -/
theorem eq_A1 {IA IB OA OB : Type} [Fintype IA] [Fintype IB] [Fintype OA] [Fintype OB]
    [Nonempty IA] [Nonempty IB] [Nonempty OA] [Nonempty OB] :
    (∀ n : ℕ, (LocalSet : Set (Behavior IA IB OA OB)) ⊆ GW n) ∧
    (∀ n : ℕ, (GW (n + 1) : Set (Behavior IA IB OA OB)) ⊆ GW n) ∧
    (GW 0 : Set (Behavior IA IB OA OB)) = {P | IsNonSignaling P} := by sorry

end InfoCausalityGW
