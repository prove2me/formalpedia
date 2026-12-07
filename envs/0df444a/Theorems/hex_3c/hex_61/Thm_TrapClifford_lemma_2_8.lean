-- Prove2me | Theorems.hex_3c.hex_61.Thm_TrapClifford_lemma_2_8
-- name    : TrapClifford.lemma_2_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:26:58.562233+00:00
-- url     : https://prove2.me/theorems/3c61fc0e-6713-591f-ad60-6d4da6ec1d3a
-- title:
--   Lemma 2.8 — Algorithm 1's matrix is indistinguishable from $\mathrm{Unif}(U^\circ_n)$
-- statement:
--   Let $n$ range over powers of two. Algorithm 1 is run with initial dimension $n$, an integer $c>2$, and base dimension $b$.
--
--   1. Under the standard (dual) ring-LPN assumption, take $b=\lceil n^\delta\rceil$ for a fixed $0<\delta<1$.
--   2. Under the strong (dual) ring-LPN assumption with constant $\alpha$, take $b=\lceil 8\log^c n\rceil$ with $c\alpha>1$.
--
--   In either case, the matrix $U$ described by Algorithm 1's output is computationally indistinguishable from $\mathrm{Unif}(U^\circ_n)$. For every quantum algorithm $A$ and every exponent $k$, the advantage of $A$ run within $(n+2)^k$ steps is negligible along powers of two:
--   $$\Bigl|\Pr[A(U)=1]-\Pr_{V\leftarrow\mathrm{Unif}(U^\circ_n)}[A(V)=1]\Bigr|\le\mathrm{negl}(n).$$
--
--   This is the pseudorandomness half of Theorem 2.7 for the concrete recursive sampler.
--
--   Differences from the source:
--   - reading: 'we assume that the initial dimension n is a sufficiently large power of 2' (p. 9) → the statement is over powers of two n; asymptotic and w.o.p. bounds are required along powers of two; reason: the standing assumption of Section 2.3 (and of Section 2.4, which reuses it)
--   - reading: the standard (dual) ring-LPN assumption (Conjecture 2.4, 'for a suitable noise rate') → StdLPN: Conjecture 2.4 for every noise rate with 0 < ε(n) < 1/4 for all n and nε(n)/log² n → ∞; reason: the proofs (Lemma 2.8) apply the conjecture to every rate in this range
--   - reading: the constant α of the strong assumption → any α ∈ (0,1) with StrongLPNAt α, and c with cα > 1; reason: the lemma uses the α of Conjecture 2.5
--   - encoding: Algorithm 1 and its output (U, C_mult,U) → the law alg1 n c b n of the recursion tree (uniform U°_d leaves for d ≤ b, nodes carrying the circulant coefficients c and E ← Ber(2 log₂^c n/d)^{2⌈d/2⌉×⌊d/2⌋}); C_mult,U is built from the tree with the dense leaf circuit, the sparse E circuit and a circulant-multiplication builder; reason: the paper leaves the leaf circuit and the circulant circuit unspecified ('a O(d²)-circuit', [CK91]); a block of dimension ≤ 1 is always a leaf, which only matters for b = 0
--   - reading: QPT distinguisher → a quantum algorithm (QAlg: a word-RAM computation outputs a circuit over X, H, P, T, CX, run on |0…0⟩ and fully measured, then word-RAM post-processing) whose total step count plus gate count is at most (n+2)^k; reason: the standard uniform model of quantum polynomial time with a finite universal gate set; the paper fixes none
--   - encoding: the distinguisher receives the explicit matrix M → the input word list [n] followed by the entries of M row by row, each field element coded through the fixed bijection F_q ≃ Fin q; reason: Remark 2.3; the paper fixes no encoding
-- source:
--   Hhan, Lee, Trapdoored Clifford Operators and Applications, arXiv:2610.01848v1, pp. 9–10, Lemma 2.8

import Mathlib
import Definitions.hex_6a.hex_0c.Def_PPADSIS_SubexpSIS_Negligible
import Definitions.hex_cc.hex_37.Def_TrapClifford_Model_RAM
import Definitions.hex_c6.hex_5e.Def_TrapClifford_Model_Quantum
import Definitions.hex_9a.hex_c5.Def_TrapClifford_Model_LinCircuit
import Definitions.hex_c4.hex_aa.Def_TrapClifford_Model_LPN
import Definitions.hex_ad.hex_fe.Def_TrapClifford_Matrix_Trapdoored
import Definitions.hex_20.hex_33.Def_TrapClifford_Matrix_Constructions

set_option autoImplicit false

open scoped ENNReal
open Matrix

namespace TrapClifford

/-- **Lemma 2.8** (Hhan–Lee, arXiv:2610.01848v1, p. 9). The matrix distribution induced by
Algorithm 1 (initial dimension `n`, a sufficiently large power of 2) is computationally
indistinguishable from `Unif(U°_n)` under either parameter choice: under the standard (dual)
ring-LPN assumption with `b = ⌈n^δ⌉` for a fixed `0 < δ < 1` and an integer `c > 2`; under the
strong (dual) ring-LPN assumption (constant `α`) with `b = ⌈8 log^c n⌉`, `c > 2` an integer with
`cα > 1`. Indistinguishability is along powers of two: for every quantum algorithm `A` and
exponent `k`, the advantage of `A` run within `(n+2)^k` steps is negligible on powers of two. -/
theorem lemma_2_8 (F : Type) [Field F] [Fintype F] [DecidableEq F] :
    (StdLPN F → ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ c : ℕ, 2 < c →
      ∀ (A : QAlg) (k : ℕ), NegligibleOnPow2 fun n =>
        advantage A ((n + 2) ^ k)
          (pmfLaw (X := fun n => Matrix (Fin n) (Fin n) F)
            (fun n => (alg1 n c ⌈(n : ℝ) ^ δ⌉₊ n).map fun t => t.mat n)
            (fun n M => n :: encMat M))
          (unifMatLaw id (strictUpper F)) n) ∧
    (∀ α : ℝ, 0 < α → α < 1 → StrongLPNAt F α → ∀ c : ℕ, 2 < c → 1 < (c : ℝ) * α →
      ∀ (A : QAlg) (k : ℕ), NegligibleOnPow2 fun n =>
        advantage A ((n + 2) ^ k)
          (pmfLaw (X := fun n => Matrix (Fin n) (Fin n) F)
            (fun n => (alg1 n c ⌈8 * Real.logb 2 n ^ c⌉₊ n).map fun t => t.mat n)
            (fun n M => n :: encMat M))
          (unifMatLaw id (strictUpper F)) n) := by sorry

end TrapClifford
