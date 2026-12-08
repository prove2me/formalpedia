-- Prove2me | Theorems.hex_37.hex_e6.Thm_UnifiedStrongConverse_erasure_strong_converse
-- name    : UnifiedStrongConverse.erasure_strong_converse
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:34:12.755571+00:00
-- url     : https://prove2.me/theorems/37e69efd-6889-5a3f-82f8-fac35949b4e6
-- title:
--   Erasure-channel strong converse, Eqs. (109)-(112) (corrected: $h'(1)<0$ needs $d_A\ge2$) — Rényi bounds on $K^{(q)}$ and $F$, limits of $h$, exponential decay of $F$ above $Q(N_p)$
-- statement:
--   Let $d=d_A\ge1$, $p\in[0,1]$, $N_p$ the erasure channel on $\mathbb C^d$, $h(x)=\log[pd^{1-x}+(1-p)d^{x-1}]$ (111) and $Q(N_p)=(1-2p)_+\log d$. Consider $n$-use codes ($n\ge1$) with $|S|=|A|=d^n$, so $R=\log d$, whose channel input is maximally entangled with Schmidt rank $d^n$, and any fidelity $F$ such a code achieves. Then:
--   (a) $K^{(q)}(A;B^n)_\rho\le\frac n{\lambda-1}h(\lambda)$ for the Rényi divergence of every order $\lambda\in(1,2]$ (109);
--   (b) $F\le\exp\big(-\frac{\lambda-1}\lambda n\big[R-\frac{h(\lambda)}{\lambda-1}\big]\big)$ for every $\lambda\in(1,2]$ (110);
--   (c) $h(1)=0$; for $p\in[0,1/2]$, $\lim_{\lambda\downarrow1}h(\lambda)/(\lambda-1)=Q(N_p)$ (112); for $p>1/2$ and $d\ge2$, $h'(1)<0$;
--   (d) if $R>Q(N_p)$, there is $\lambda\in(1,2]$ with $R-h(\lambda)/(\lambda-1)>0$, and the strong converse holds: there is $c>0$ with $F\le e^{-cn}$ for every $n\ge1$ and every such code.
--
--   Differences from the source:
--   - reading: $R$ with maximally entangled inputs of Schmidt rank $|A|=d_A^n$ → $|S|=|A|=d^n$, $R=\log d$; "for all $R>Q(N)$" becomes $\log d>Q(N_p)$, i.e. $p>0$; reason: $|A|=d_A^n$ (p. 14) and $|A|=|S|=e^{nR}$ (Sec. IV A) force $R=\log d_A$
--   - correction: "for $p>1/2$, $h'(1)<0$" for every input dimension $d_A$ → that clause for $d\ge2$ only; reason: for $d_A=1$, $h\equiv0$ and $h'(1)=0$, so the printed claim fails; excluded case: only this clause at $d_A=1$ (every other clause is stated for all $d\ge1$)
--   - encoding: input dimension $d_A$ → $d\ge1$; reason: a quantum system has positive dimension
--   - reading: $Q(N)=(1-2p)_+\log d_A$ "is known" [45] → the closed form `erasureQ`; reason: quoted capacity formula used as the definition of $Q(N_p)$, not a theorem of this paper
--   - reading: "the strong converse holds" (also for $p>1/2$ "using similar arguments") → $\exists c>0\ \forall n\ge1$, every such code: $F\le e^{-cn}$, under $R>Q(N_p)$; reason: exponential decay of the fidelity in $n$, the paper's conclusion from (110)
--   - generalization: (110) derived from (81) and (73), which assume $F\ge e^{-nR}$ → every $F$ up to the fidelity; reason: for $F<e^{-nR}$ the bound holds since $h(\lambda)\ge-(\lambda-1)\log d$ makes the right side $\ge d^{-n}$; it specializes to the derived case
--   - reading: maximally entangled channel input with Schmidt rank $|A|$ → `IsMaxEntangled`: $|A|^{-1/2}\sum_ke_k\otimes f_k$, $(e_k)$ an orthonormal basis of $A$, $(f_k)$ orthonormal in $A'^n$; reason: standard meaning of Schmidt rank $|A|$ with equal coefficients
--   - encoding: erasure channel $N_p^{A'\to B}$, $|B|=|A'|+1$ → Kraus map from $\mathbb C^{\mathrm{Fin}\,d}$ to $\mathbb C^{\mathrm{Option}(\mathrm{Fin}\,d)}$, flag $|e\rangle=|\mathrm{none}\rangle$; reason: same channel
--   - encoding: real-valued divergence $D$ and infima $K$ → values in `EReal` ($[-\infty,+\infty]$); reason: Rényi divergences and the infima can be $\pm\infty$; Lean convention, same instances
-- source:
--   N. Sharma and N. A. Warsi, On the strong converses for the quantum channel capacity theorems, arXiv:1205.1712v3, Sec. IV D, Eqs. (100)-(112), pp. 14-15

import Mathlib
import Definitions.hex_47.hex_49.Def_RegChannelRenyi_Quantum
import Definitions.hex_ef.hex_79.Def_UnifiedStrongConverse_Basic
import Definitions.hex_93.hex_cf.Def_UnifiedStrongConverse_GenDiv
import Definitions.hex_23.hex_a8.Def_UnifiedStrongConverse_Codes

set_option autoImplicit false

open Matrix MatrixMap RegChannelRenyi Filter
open scoped ComplexOrder Kronecker Topology

namespace UnifiedStrongConverse

/-- **Strong converse for the quantum erasure channel** (arXiv:1205.1712v3, Sec. IV D,
Eqs. (109)-(112), p. 15). Let `d = d_A ≥ 1`, `p ∈ [0,1]`, `N_p` the erasure channel on `ℂ^d`,
`h(x) = log[p d^{1−x} + (1−p) d^{x−1}]` and `Q(N_p) = (1−2p)_+ log d`. Consider `n`-use codes with
`|S| = |A| = d^n` (so `R = log d`) whose channel input `ρ^{AA'^n}` is maximally entangled with
Schmidt rank `d^n`. Then
(a) `K^(q)_λ(A;B^n)_ρ ≤ n h(λ)/(λ−1)` for the Rényi divergence of every order `λ ∈ (1,2]` (109);
(b) `F ≤ exp(−((λ−1)/λ) n [R − h(λ)/(λ−1)])` for every `λ ∈ (1,2]` (110);
(c) `h(1) = 0`; `h(λ)/(λ−1) → Q(N_p)` as `λ ↓ 1` for `p ≤ 1/2` (112); `h'(1) < 0` for `p > 1/2` when `d ≥ 2` (corrected: at `d = 1`, `h ≡ 0`);
(d) if `R > Q(N_p)`, some `λ ∈ (1,2]` has `R − h(λ)/(λ−1) > 0`, and the fidelity decays
exponentially: `F ≤ e^{−cn}` for one `c > 0`, every `n ≥ 1` and every such code. -/
theorem erasure_strong_converse (d : ℕ) (hd : 1 ≤ d) (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (∀ n : ℕ, 1 ≤ n → ∀ C : QCode (d ^ n) (Fin n → Fin d) (Fin n → Option (Fin d)),
      IsMaxEntangled C.input → ∀ l ∈ Set.Ioc (1 : ℝ) 2,
        Kq (renyiDiv l) (C.output (tensorPow (erasureChannel d p) n)) ≤
          ((n * erasureH d p l / (l - 1) : ℝ) : EReal)) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ C : QCode (d ^ n) (Fin n → Fin d) (Fin n → Option (Fin d)),
      IsMaxEntangled C.input → ∀ F : ℝ, F ≤ C.fidelity (tensorPow (erasureChannel d p) n) →
        ∀ l ∈ Set.Ioc (1 : ℝ) 2,
          F ≤ Real.exp (-((l - 1) / l * n * (Real.log d - erasureH d p l / (l - 1))))) ∧
    (erasureH d p 1 = 0 ∧
      (p ≤ 1 / 2 → Tendsto (fun l => erasureH d p l / (l - 1)) (𝓝[>] 1) (𝓝 (erasureQ d p))) ∧
      (1 / 2 < p → 2 ≤ d → deriv (erasureH d p) 1 < 0)) ∧
    (erasureQ d p < Real.log d →
      (∃ l ∈ Set.Ioc (1 : ℝ) 2, erasureH d p l / (l - 1) < Real.log d) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
        ∀ C : QCode (d ^ n) (Fin n → Fin d) (Fin n → Option (Fin d)), IsMaxEntangled C.input →
          ∀ F : ℝ, F ≤ C.fidelity (tensorPow (erasureChannel d p) n) →
            F ≤ Real.exp (-(c * n))) := by sorry

end UnifiedStrongConverse
