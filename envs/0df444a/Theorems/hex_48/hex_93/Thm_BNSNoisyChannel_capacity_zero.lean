-- Prove2me | Theorems.hex_48.hex_93.Thm_BNSNoisyChannel_capacity_zero
-- name    : BNSNoisyChannel.capacity_zero
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T04:46:50.406887+00:00
-- url     : https://prove2.me/theorems/4893f823-675c-5a95-a645-696f2675b016
-- title:
--   Eqs. (9.19)–(9.20) and p. 17 — $C(\mathcal N)=0$ for constant, completely decohering, rank-one-Kraus and classical channels
-- statement:
--   For every finite-dimensional source space $\mathbb C^s$, the general-encoding bound has $C_n=0$ for every $n$, the limit exists and $C(\mathcal N)=0$, when
--   (a) $\mathcal N(X)=\operatorname{tr}(X)\,\sigma$ for a density operator $\sigma$ (constant on density operators, (9.19));
--   (b) $\mathcal N(X)=\sum_iP_iXP_i$ is the completely decohering channel of a complete orthonormal family of one-dimensional projectors $P_i=|v_i\rangle\langle v_i|$ ($v_i$ the columns of a unitary) (9.20);
--   (c) $\mathcal N(X)=\sum_iA_iXA_i^\dagger$ is trace-preserving and every $A_i=\lambda_i|a_i\rangle\langle b_i|$ has rank at most one;
--   (d) in particular $\mathcal N$ is a classical channel (5.6), $\mathcal N(X)=\sum_{x,y}p_{y|x}|y\rangle\langle x|X|x\rangle\langle y|$ with $p_{y|x}\ge0$, $\sum_yp_{y|x}=1$.
--
--   Differences from the source:
--   - reading: (9.19) 'N(rho) = sigma for all channel inputs rho' → the trace-preserving map N(X) = tr(X) sigma, sigma a density operator; reason: the only linear map equal to sigma on every density operator
--   - reading: (9.20) 'P_i = |i><i| a complete orthonormal set' → P_i = V |i><i| V† for a unitary V (an arbitrary orthonormal basis); reason: 'a complete orthonormal set' is any orthonormal basis; V = I gives the standard basis
--   - reading: (c) 'N(rho) = sum_i A_i rho A_i† with A_i = lambda_i |a_i><b_i|' → a trace-preserving operator-sum form with rank(A_i) <= 1; reason: the channel of Sec. IX is trace-preserving (p. 14); rank <= 1 is exactly the form lambda_i |a_i><b_i|
--   - generalization: C(N) = 0 → C_n = 0 for every n, the limit exists, and C(N) = 0; reason: the paper's argument ((7.24) with pure inputs) gives C_n = 0 for each n; C(N) = 0 follows
--   - generalization: (a), (c) channels on H_c → output space C^o arbitrary in (a) and (c); reason: the paper states its results for different input and output spaces (p. 14); o = c is the paper's case
--   - reading: C_n maximizes over 'all inputs rho to the encoding operation' (9.11) → rho ranges over density operators on the source space H_s^{tensor n}, H_s arbitrary; reason: the encodings of an n-code map H_s^{tensor n} to H_c^{tensor n} (Sec. VIII A, p. 14); the paper usually takes H_s = H_c, which is a special case
--   - encoding: max over the inputs (and encodings) → sSup of the set of attained values; reason: the set is nonempty and bounded above by n log2 dim, and the paper's max is attained (compact set, p. 24), so sSup is the same number
--   - encoding: C = lim_n C_n/n → the bound is the limsup of C_n/n and the statement concludes that C_n/n converges to it; reason: a convergent sequence has its limsup as limit; no default value of a divergent limit enters the statement
--   - encoding: Hilbert spaces (standing assumption: finite-dimensional, nonzero) → finite types s, c with [Nonempty s] [Nonempty c]; reason: the paper's discrete channels have nonzero finite dimension (p. 3)
-- source:
--   Barnum, Nielsen, Schumacher, Information transmission through a noisy quantum channel, arXiv:quant-ph/9702049v1, Eqs. (9.19)-(9.20) and p. 17: C(N) = 0 for constant, completely decohering and rank-one-Kraus channels (Sec. IX B), p. 16

import Mathlib
import Definitions.hex_59.hex_b0.Def_BNSNoisyChannel_Operations
import Definitions.hex_66.hex_8c.Def_BNSNoisyChannel_Capacity

open Matrix Filter Topology
open scoped ComplexOrder

namespace BNSNoisyChannel

/-- Sec. IX B, Eqs. (9.19)–(9.20) and p. 17: for every finite-dimensional source space `ℂ^s`, the
general-encoding bound has `C_n = 0` for every `n` and `C(N) = lim C_n / n = 0` when
(a) `N(X) = tr(X) σ` is constant on density operators (`σ` a density operator) (9.19);
(b) `N(X) = Σᵢ Pᵢ X Pᵢ` is the completely decohering channel of a complete orthonormal family
`Pᵢ = |vᵢ⟩⟨vᵢ|` (`vᵢ` the columns of a unitary `V`) (9.20);
(c) `N(X) = Σᵢ Aᵢ X Aᵢ†` is trace-preserving with every `Aᵢ = λᵢ |aᵢ⟩⟨bᵢ|` of rank at most one;
(d) in particular `N` is a classical channel (5.6), `N(X) = Σ_{x,y} p(y|x) |y⟩⟨x| X |x⟩⟨y|`. -/
theorem capacity_zero {s c : Type} [Fintype s] [DecidableEq s] [Fintype c] [DecidableEq c]
    [Nonempty s] [Nonempty c] :
    (∀ {o : Type} [Fintype o] [DecidableEq o] (σ : Matrix o o ℂ), IsDensity σ →
      (∀ n : ℕ, capGeneralN s (fun X : Matrix c c ℂ => X.trace • σ) n = 0) ∧
      Tendsto (fun n : ℕ => capGeneralN s (fun X : Matrix c c ℂ => X.trace • σ) n / n) atTop
        (𝓝 (capGeneral s (fun X : Matrix c c ℂ => X.trace • σ))) ∧
      capGeneral s (fun X : Matrix c c ℂ => X.trace • σ) = 0) ∧
    (∀ V : Matrix c c ℂ, V ∈ Matrix.unitaryGroup c ℂ →
      (∀ n : ℕ, capGeneralN s (fun X : Matrix c c ℂ => ∑ i, (V * Matrix.single i i 1 * Vᴴ) * X *
        (V * Matrix.single i i 1 * Vᴴ)) n = 0) ∧
      Tendsto (fun n : ℕ => capGeneralN s (fun X : Matrix c c ℂ => ∑ i, (V * Matrix.single i i 1 * Vᴴ) *
        X * (V * Matrix.single i i 1 * Vᴴ)) n / n) atTop
        (𝓝 (capGeneral s (fun X : Matrix c c ℂ => ∑ i, (V * Matrix.single i i 1 * Vᴴ) * X *
          (V * Matrix.single i i 1 * Vᴴ)))) ∧
      capGeneral s (fun X : Matrix c c ℂ => ∑ i, (V * Matrix.single i i 1 * Vᴴ) * X *
        (V * Matrix.single i i 1 * Vᴴ)) = 0) ∧
    (∀ {o ι : Type} [Fintype o] [DecidableEq o] [Fintype ι] (A : ι → Matrix o c ℂ),
      (∀ i, (A i).rank ≤ 1) → ∑ i, (A i)ᴴ * A i = 1 →
      (∀ n : ℕ, capGeneralN s (fun X : Matrix c c ℂ => ∑ i, A i * X * (A i)ᴴ) n = 0) ∧
      Tendsto (fun n : ℕ => capGeneralN s (fun X : Matrix c c ℂ => ∑ i, A i * X * (A i)ᴴ) n / n)
        atTop (𝓝 (capGeneral s (fun X : Matrix c c ℂ => ∑ i, A i * X * (A i)ᴴ))) ∧
      capGeneral s (fun X : Matrix c c ℂ => ∑ i, A i * X * (A i)ᴴ) = 0) ∧
    (∀ p : c → c → ℝ, (∀ x y, 0 ≤ p x y) → (∀ x, ∑ y, p x y = 1) →
      (∀ n : ℕ, capGeneralN s (fun X : Matrix c c ℂ => ∑ x, ∑ y, (p x y : ℂ) •
        (Matrix.single y x 1 * X * Matrix.single x y 1)) n = 0) ∧
      Tendsto (fun n : ℕ => capGeneralN s (fun X : Matrix c c ℂ => ∑ x, ∑ y, (p x y : ℂ) •
        (Matrix.single y x 1 * X * Matrix.single x y 1)) n / n) atTop
        (𝓝 (capGeneral s (fun X : Matrix c c ℂ => ∑ x, ∑ y, (p x y : ℂ) •
          (Matrix.single y x 1 * X * Matrix.single x y 1)))) ∧
      capGeneral s (fun X : Matrix c c ℂ => ∑ x, ∑ y, (p x y : ℂ) •
        (Matrix.single y x 1 * X * Matrix.single x y 1)) = 0) := by sorry

end BNSNoisyChannel
