-- Prove2me | Theorems.hex_11.hex_f9.Thm_NoisyStorageOT_theorem_2
-- name    : NoisyStorageOT.theorem_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:37:37.867015+00:00
-- url     : https://prove2.me/theorems/11f90402-6e46-5e02-84b6-4a3f25dc368c
-- title:
--   Theorem 2: for depolarizing storage $\max_{S_i}\Delta(S_i)=\tfrac{1+r}2$ if $r\ge1/\sqrt2$ and $\tfrac12+\tfrac1{2\sqrt2}$ if $r<1/\sqrt2$
-- statement:
--   Let $r\in[0,1]$ and $\mathcal N(\rho)=r\rho+(1-r)I/2$. Over all depolarizing storage attacks $S=\mathcal N\circ P$, where $P$ is any qubit-to-qubit instrument with finitely many outcomes (Bob keeps the classical outcome and the stored qubit), the maximum of $\Delta(S)$ exists and
--   $$\max_S\Delta(S)=\begin{cases}\dfrac{1+r}2,&r\ge\dfrac1{\sqrt2},\\[2mm]\dfrac12+\dfrac1{2\sqrt2},&r<\dfrac1{\sqrt2}.\end{cases}$$
--
--   Differences from the source:
--   - reading: $\Delta$ is introduced only through the inequality (4) → $\Delta(S)=\sqrt{P_g(X|S(\sigma_+))P_g(X|S(\sigma_\times))}$, the tight value; reason: the paper's maximization of $\Delta$ (Theorem 2), Lemma 3 and the values on pp. 3, 5 and 7 are about the tight value
--   - reading: depolarizing parameter $r$, range not restated → $0\le r\le1$; reason: standing assumption of the depolarizing example (p. 4): $\mathcal N(\rho)=r\rho+(1-r)I/2$ with $r\in[0,1]$
--   - encoding: "$P_i$ is any noiseless quantum operation … from one qubit to one qubit that generates some classical output" → an instrument with finitely many outcomes in Kraus form, $\{A_{k,j}\}$ with $\sum A_{k,j}^\dagger A_{k,j}=I$; $(\mathcal N\circ P)(\rho)=\sum_k|k\rangle\langle k|\otimes\mathcal N(\Phi_k(\rho))$; reason: finite-dimensional quantum operations with classical output are exactly these instruments
--   - reading: $\max_{S_i}\Delta(S_i)$ → `IsGreatest`: the value is attained and bounds every $\Delta(\mathcal N\circ P)$; reason: the paper exhibits the maximizers (storing for $r\ge1/\sqrt2$, Breidbart measurement for $r<1/\sqrt2$)
-- source:
--   Wehner, Schaffner, Terhal, Cryptography from Noisy Storage, arXiv:0711.2895v3, Theorem 2

import Mathlib
import Definitions.hex_40.hex_39.Def_NoisyStorageOT_BB84
import Definitions.hex_9e.hex_4c.Def_NoisyStorageOT_Depolarizing

/-!
# NoisyStorageOT.theorem_2

Wehner, Schaffner, Terhal, *Cryptography from Noisy Storage*, arXiv:0711.2895v3.

Theorem 2 (p. 4).

"Theorem 2. Let `N` be the depolarizing channel and let `max_{S_i} Δ(S_i)` be defined as above.
Then `max_{S_i} Δ(S_i) = (1+r)/2` for `r ≥ 1/√2`, and `= 1/2 + 1/(2√2)` for `r < 1/√2`."

The maximum is over all depolarizing storage attacks `S_i = N ∘ P_i`, `P_i` any qubit-to-qubit
instrument with finitely many outcomes (`depolDeltaValues`); `IsGreatest` asserts that the value
is attained and is an upper bound.
-/

open Matrix
open scoped Kronecker ComplexOrder

namespace NoisyStorageOT

theorem theorem_2 (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    IsGreatest (depolDeltaValues r)
      (if 1 / Real.sqrt 2 ≤ r then (1 + r) / 2 else 1 / 2 + 1 / (2 * Real.sqrt 2)) := by sorry

end NoisyStorageOT
