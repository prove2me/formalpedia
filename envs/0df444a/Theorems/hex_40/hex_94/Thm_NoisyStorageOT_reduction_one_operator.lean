-- Prove2me | Theorems.hex_40.hex_94.Thm_NoisyStorageOT_reduction_one_operator
-- name    : NoisyStorageOT.reduction_one_operator
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:38:17.666401+00:00
-- url     : https://prove2.me/theorems/40945381-442d-5600-bed1-35ab09369368
-- title:
--   Appendix B, reduction to one operator (corrected: Helstrom $\tfrac12$ in (B1)), stated as the equality $\max_MB(M)=1+\max_FC(F)$
-- statement:
--   Let $r\in[0,1]$. Both maxima below exist, and
--   $$\max_MB(M)=1+\max_FC(F),$$
--   where $M$ ranges over all qubit measurements with finitely many outcomes, and $F$ over $F\succeq0$ with $\mathrm{Tr}F^2=\tfrac12$. Here $C(F)=\sum_b\|rF(\sigma_{0,b}-\sigma_{1,b})F+(1-r)\mathrm{Tr}(F(\sigma_{0,b}-\sigma_{1,b})F)I/2\|_{tr}$.
--
--   Differences from the source:
--   - correction: Eq. (B1): $p_b=\sum_kp_{k|b}(\tfrac12+\tfrac14\|p_{0|kb}\mathcal N(\tilde\sigma^k_{0,b})-p_{1|kb}\mathcal N(\tilde\sigma^k_{1,b})\|_{tr})$ → $p^M_b$ = Bob's optimal success probability $=\sum_kp_{k|b}(\tfrac12+\tfrac12\|\cdots\|_{tr})$ (definition `succProb`); reason: Helstrom's formula has $\tfrac12$; with the printed $\tfrac14$ storing the qubit gives $(2+r)/4\neq(1+r)/2$, contradicting Theorem 2 (counterexample: $r=1$, $M=\{I\}$, printed value $3/4$, true value $1$)
--   - reading: depolarizing parameter $r$, range not restated → $0\le r\le1$; reason: standing assumption of the depolarizing example (p. 4): $\mathcal N(\rho)=r\rho+(1-r)I/2$ with $r\in[0,1]$
--   - generalization: $\max_MB(M)\le\max_F1+\sum_{b,k}p_{k|b}\|\cdots\|_{tr}=1+2\sum_b\|rF(\sigma_{0,b}-\sigma_{1,b})F+(1-r)\mathrm{Tr}(\cdots)I/2\|_{tr}$ → $\max_MB(M)=1+\max_{F\succeq0,\mathrm{Tr}F^2=1/2}C(F)$, both maxima attained; reason: the printed display is a true but loose upper bound (its middle term equals $1+2C(F)$ for the four operators $gFg^\dagger$ with $\mathrm{Tr}F^2=\tfrac12$, while $B(M_F)=1+C(F)$ with the Helstrom constant); the equality implies it because $C\ge0$ and the maximum over $F\succeq0$ is at most the maximum over Hermitian $F$; the equality with constant $1$ is the form Theorem 2's values need (storing: $B=1+r$, $C(I/2)=r$)
-- source:
--   Wehner, Schaffner, Terhal, Cryptography from Noisy Storage, arXiv:0711.2895v3, Appendix B, reduction to one operator (display after Claim 4, p. 11)

import Mathlib
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Definitions.hex_40.hex_39.Def_NoisyStorageOT_BB84
import Definitions.hex_9e.hex_4c.Def_NoisyStorageOT_Depolarizing
import Definitions.hex_d7.hex_03.Def_NoisyStorageOT_AppendixB

/-!
# NoisyStorageOT.reduction_one_operator

Wehner, Schaffner, Terhal, *Cryptography from Noisy Storage*, arXiv:0711.2895v3.

Appendix B, reduction to one operator (display after Claim 4, p. 11).

"To summarize, our optimization problem can now be simplified to
`max_M B(M) = max_M p^M_+ + p^M_× ≤ max_F 1 + ∑_{b,k} p_{k|b} ‖p_{0|b} N(σ̃_{0,b}) − p_{1|b} N(σ̃_{1,b})‖_tr
= 1 + 2 ∑_b ‖r(F(σ_{0,b} − σ_{1,b})F) + (1 − r) Tr(F(σ_{0,b} − σ_{1,b})F) I/2‖_tr` where the maximization
is now taken over a single operator `F`."

Stated as the equality `max_M B(M) = 1 + max_F C(F)` over `F ⪰ 0` with `Tr F² = 1/2`, both maxima
attained (corrected constant; see the item's differences).
-/

open Matrix
open scoped Kronecker ComplexOrder

namespace NoisyStorageOT

theorem reduction_one_operator (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ∃ v c : ℝ,
      IsGreatest {B : ℝ | ∃ (K : Type) (_ : Fintype K) (_ : DecidableEq K)
          (M : K → Matrix (Fin 2) (Fin 2) ℂ), IsMeas M ∧ B = Bval r M} v ∧
      IsGreatest {C : ℝ | ∃ F : Matrix (Fin 2) (Fin 2) ℂ, IsFeasibleF F ∧ C = Cval r F} c ∧
      v = 1 + c := by sorry

end NoisyStorageOT
