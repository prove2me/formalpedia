-- Prove2me | Theorems.hex_19.hex_1f.Thm_DupuisDecoupling_Locking_theorem_6_7
-- name    : DupuisDecoupling.Locking.theorem_6_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-09T12:52:42.918633+00:00
-- url     : https://prove2.me/theorems/191f88ae-be50-535f-95d3-548dfa6133c4
-- title:
--   Theorem 6.7 (corrected: $\varepsilon$-locking hypothesis replaces the key length) — locked QKD: Eve's measurements are $2\varepsilon$-close to independent of the key; bound on $I_{\rm acc}(S;CE)$
-- statement:
--   Let $P$ be a QKD protocol whose final state $\sigma^{SE}$ of the $n$-bit string $s$ and Eve's register $E$ is truly secure with parameter $\varepsilon$: $\|\sigma^{SE}-\pi^S\otimes\sigma^E\|_1\le\varepsilon$. Let $P'$ split $s$ as $e(s)=(s_c,s_k)\in C\times K$ ($e$ a bijection) and send Eve the register $C$ holding $\lambda_s=\operatorname{Tr}_K[U\cdot|e(s)\rangle\langle e(s)|]$, the locked version of $s_c$ under the key $s_k$. Here $U^{CK}$ is a unitary for which every measurement $\mathcal N^{C\to X}$ satisfies $\|\mathcal N(\operatorname{Tr}_K[U\cdot\rho^{SCK}])-\mathcal N(\pi^C)\otimes\pi^S\|_1\le\varepsilon$, with $\rho^{SCK}=2^{-n}\sum_s|s\rangle\langle s|\otimes|e(s)\rangle\langle e(s)|$ (the $\varepsilon$-locking property (6.4) of the scheme of Theorem 6.6). Let $\rho^{CES}=\sum_s\lambda_s\otimes\langle s|\sigma^{SE}|s\rangle\otimes|s\rangle\langle s|$ be the state at the end of $P'$. Then:
--
--   1. for every measurement $\mathcal M^{CE\to X}$ (a POVM on $CE$ with finitely many outcomes) there is a state $\xi^X$ with $\|\mathcal M(\rho^{CES})-\xi^X\otimes\pi^S\|_1\le2\varepsilon$;
--   2. if $0\le\varepsilon\le1/2$, then $I_{\rm acc}(S;CE)\le2\varepsilon n+2\eta(1-2\varepsilon)+2\eta(2\varepsilon)$: every measurement $\{A_x\}$ on $S$ and $\{B_y\}$ on $CE$ gives outcomes with $I(X;Y)$ at most this bound.
--
--   Differences from the source:
--   - correction: C contains "the locked version of s_c" made with the key s_k of size log((32/ε)√(log(4·2^{2n}/ε) ln(1/ε))) (p. 99) → a unitary U on CK such that every POVM on C has locking deviation ⩽ ε for the basis states |e(s)⟩ (hypothesis hlock); reason: the proof (p. 100) uses only this property ("by the definition of an ε-locking scheme", (6.4)); Theorem 6.6 at the printed key size gives 7ε (and needs its corrections), so the key size cannot be what delivers (6.4) with parameter ε. The printed statement is false: n = 80, ε = 10⁻⁸, |K| = 2³⁸ (the printed key length rounded up), |C| = 2⁴², E trivial, σ^{SE} = π^S; for every U some basis measurement M of C has ‖M(ρ^{CS}) − ξ ⊗ π^S‖₁ ⩾ 3.1·10⁻⁷ > 2ε for every state ξ (DISPROOF.md §6, from §1(b))
--   - generalization: s_k of the printed size, s_c the rest of s → any split e : {0,1}^n ≃ C × K; reason: the printed split is one such bijection; the conclusion does not depend on the key length once (6.4) holds
--   - generalization: σ^{SE} with S a classical register holding s → any density operator σ^{SE} on S ⊗ E; reason: 𝒞^{S→CS} reads S in the computational basis, so ρ^{CES} uses only the blocks ⟨s|σ|s⟩; classical-quantum σ is the special case
--   - generalization: measurement superoperators M^{CE→X}, and the measurements in I_acc(S; CE) (no quantum residue: rank-one POVM elements) → every POVM with finitely many outcomes (X any finite type); reason: the thesis's measurements are such POVMs; a general POVM is a coarse-graining of a rank-one POVM
--   - encoding: I_acc(S; CE) ⩽ b, a supremum over measurements (Definition 6.1) → for all measurements {A_x} on S and {B_y} on CE: I(X;Y) ⩽ b; reason: a supremum is ⩽ b iff every term is; avoids the junk value of a real sSup
--   - reading: ε with no stated range in the second clause → 0 ⩽ ε ⩽ 1/2; reason: η(1 − 2ε) is defined only for 2ε ⩽ 1, and ε ⩾ 0 for η(2ε)
--   - encoding: the n-bit strings s → BitString n = Fin n → Bool; reason: same set, 2ⁿ elements
-- source:
--   Dupuis, The decoupling approach to quantum information theory, arXiv:1004.1641v1, Theorem 6.7, p. 99

import Mathlib
import Definitions.hex_c0.hex_4a.Def_DupuisDecoupling_Locking_Basic
import Definitions.hex_da.hex_e9.Def_DupuisDecoupling_Locking_QKD

open Matrix
open scoped ComplexOrder Kronecker

set_option autoImplicit false

namespace DupuisDecoupling.Locking

/-- **Theorem 6.7** (p. 99). Let `P` be truly secure with parameter `ε` (`σ^{SE}` the final state
of the `n`-bit string `s` and Eve's register `E`, `‖σ^{SE} − π^S ⊗ σ^E‖₁ ⩽ ε`), and let `P′` send
Eve the register `C` holding `s_c` locked with key `s_k`, `e(s) = (s_c, s_k)`, by a unitary `U^{CK}`
that makes `{U|e(s)⟩}` an `ε`-locking scheme in the sense of Theorem 6.6: every measurement
`N^{C→X}` has `‖N(Tr_K[U · ρ^{SCK}]) − N(π^C) ⊗ π^S‖₁ ⩽ ε` (the property (6.4) used in the
proof). Let `ρ^{CES}` be the state at the end of `P′`. Then
(1) for every measurement superoperator `M^{CE→X}` there is a state `ξ^X` with
`‖M(ρ^{CES}) − ξ^X ⊗ π^S‖₁ ⩽ 2ε`; and
(2) if `0 ⩽ ε ⩽ 1/2`, `I_acc(S; CE) ⩽ 2εn + 2η(1 − 2ε) + 2η(2ε)`, i.e. every measurement
`{A_x}` on `S` and `{B_y}` on `CE` has outcome mutual information at most this bound. -/
theorem theorem_6_7 {n : ℕ} {C K E : Type} [Fintype C] [DecidableEq C] [Fintype K]
    [DecidableEq K] [Fintype E] [DecidableEq E]
    (e : BitString n ≃ C × K) (U : Matrix (C × K) (C × K) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (C × K) ℂ) (ε : ℝ)
    (hlock : ∀ (X : Type) [Fintype X] [DecidableEq X] (F : X → Matrix C C ℂ), IsPOVM F →
      lockingDeviation (fun s => basisVec (e s)) U F ≤ ε)
    (σ : Matrix (BitString n × E) (BitString n × E) ℂ) (hσ : IsTrulySecure ε σ) :
    (∀ (X : Type) [Fintype X] [DecidableEq X] (M : X → Matrix (C × E) (C × E) ℂ), IsPOVM M →
      ∃ ξ : Matrix X X ℂ, IsDensity ξ ∧
        WildeQIT.traceNorm (QFairEx.kronMap (cqMap M) id (endStateP' U e σ) -
          ξ ⊗ₖ DupuisDecoupling.Decoupling.maxMixed (BitString n)) ≤ 2 * ε) ∧
    (0 ≤ ε → ε ≤ 1 / 2 →
      ∀ (X Y : Type) [Fintype X] [Fintype Y] (A : X → Matrix (BitString n) (BitString n) ℂ)
        (B : Y → Matrix (C × E) (C × E) ℂ), IsPOVM A → IsPOVM B →
          mutualInfo (measJoint B A (endStateP' U e σ)) ≤
            2 * ε * n + 2 * eta (1 - 2 * ε) + 2 * eta (2 * ε)) := by sorry

end DupuisDecoupling.Locking
