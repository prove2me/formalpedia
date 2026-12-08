-- Prove2me | Theorems.hex_2f.hex_fb.Thm_BNSNoisyChannel_unitary_encodings
-- name    : BNSNoisyChannel.unitary_encodings
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T04:50:17.360586+00:00
-- url     : https://prove2.me/theorems/2ffb7a8e-443c-52f8-a849-215589d73c9a
-- title:
--   Theorem (unitary encodings, Sec. IX A) — $S(\Sigma)\le C(\mathcal N)=\lim_n\frac1n\max_\rho I(\rho,\mathcal N^{\otimes n})$
-- statement:
--   Let $H=\mathbb C^c$ be finite-dimensional and $\mathcal N$ a trace-preserving channel from $H$ to $\mathbb C^o$. Then the limit
--   $$C(\mathcal N)=\lim_{n\to\infty}\frac{C_n}n,\qquad C_n=\sup_\rho I(\rho,\mathcal N^{\otimes n})\quad(9.1)\text{–}(9.2),$$
--   exists ($\rho$ ranging over density operators on $H^{\otimes n}$). Moreover, for every source $\Sigma=(H,\{\rho_s^n\})$, unitaries $U_n$ on $H^{\otimes n}$ (acting as $X\mapsto U_nXU_n^\dagger$) and trace-preserving decodings $\mathcal D_n$ from $(\mathbb C^o)^{\otimes n}$ to $H^{\otimes n}$ with $\lim_nF_e(\rho_s^n,\mathcal D_n\circ\mathcal N^{\otimes n}\circ U_n)=1$ (9.3), the entropy rate satisfies $S(\Sigma)=\limsup_nS(\rho_s^n)/n\le C(\mathcal N)$ (9.4).
--
--   Differences from the source:
--   - generalization: channel N on H_c with equal input and output spaces → N from C^c to an arbitrary finite output space C^o; reason: the paper states (p. 14) that all its results go through for different input and output spaces; o = c is the paper's case
--   - encoding: max over the inputs (and encodings) → sSup of the set of attained values; reason: the set is nonempty and bounded above by n log2 dim, and the paper's max is attained (compact set, p. 24), so sSup is the same number
--   - encoding: C = lim_n C_n/n → the bound is the limsup of C_n/n and the statement concludes that C_n/n converges to it; reason: a convergent sequence has its limsup as limit; no default value of a divergent limit enters the statement
--   - encoding: sequences of codes indexed by n = 1, 2, ... → hypotheses on encodings and decodings for n >= 1; the state at n = 0 is unused; reason: the paper's sequences start at n = 1
--   - encoding: Hilbert space H (standing assumption: nonzero) → a finite type c with [Nonempty c]; reason: the paper's discrete channels have nonzero finite dimension (p. 3)
-- source:
--   Barnum, Nielsen, Schumacher, Information transmission through a noisy quantum channel, arXiv:quant-ph/9702049v1, Theorem (unitary encodings, Sec. IX A), p. 15

import Mathlib
import Definitions.hex_59.hex_b0.Def_BNSNoisyChannel_Operations
import Definitions.hex_66.hex_8c.Def_BNSNoisyChannel_Capacity

open Matrix Filter Topology
open scoped ComplexOrder

namespace BNSNoisyChannel

/-- Sec. IX A, Theorem (unitary encodings), Eqs. (9.1)–(9.7), p. 15: for a finite-dimensional
`H = ℂ^c` and a trace-preserving channel `N` from `H` to `ℂ^o`, the limit `C(N) = lim_n C_n / n` with
`C_n = sup_ρ I(ρ, N^{⊗n})` (over density operators `ρ` on `H^{⊗n}`) exists, and for every source
`Σ = (H, {ρ_s^n})`, unitaries `U_n` on `H^{⊗n}` (acting as `X ↦ U_n X U_n†`) and trace-preserving
decodings `D_n` with `F_e(ρ_s^n, D_n ∘ N^{⊗n} ∘ U_n) → 1`: `S(Σ) = limsup_n S(ρ_s^n)/n ≤ C(N)`. -/
theorem unitary_encodings {c o : Type} [Fintype c] [DecidableEq c] [Fintype o] [DecidableEq o]
    [Nonempty c] (N : Op c o) (hN : IsChannel N) :
    Tendsto (fun n : ℕ => capUnitaryN N n / n) atTop (𝓝 (capUnitary N)) ∧
    ∀ (src : QuantumSource c) (U : ∀ n : ℕ, Matrix (Fin n → c) (Fin n → c) ℂ)
      (D : ∀ n : ℕ, Op (Fin n → o) (Fin n → c)),
      (∀ n, 1 ≤ n → U n ∈ Matrix.unitaryGroup (Fin n → c) ℂ) →
      (∀ n, 1 ≤ n → IsChannel (D n)) →
      Tendsto (fun n : ℕ => entFidelity (src.state n) (D n ∘ tensorPow n N ∘ conjOp (U n)))
        atTop (𝓝 1) →
      src.entropyRate ≤ capUnitary N := by sorry

end BNSNoisyChannel
