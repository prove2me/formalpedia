-- Prove2me | Theorems.hex_3e.hex_58.Thm_TrapClifford_corollary_2_22
-- name    : TrapClifford.corollary_2_22
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:27:51.595484+00:00
-- url     : https://prove2.me/theorems/3e58976a-e316-5342-8075-475f29fa1ab4
-- title:
--   Corollary 2.22 — pseudorandom conjugates $GBG^{-1}$ and $A^kv$ in $\tilde O(n)$
-- statement:
--   Fix a polynomial-time constructible block-diagonal matrix $B=\mathrm{diag}(B_1,\dots,B_m)\in\mathrm{Mat}_{n\times n}(\mathbb F_q)$ whose blocks have size at most $r=\mathrm{polylog}(n)$. Assume the strong (dual) ring-LPN assumption. There is a sampler with the guarantees of Theorem 2.17(ii) such that, with $G$ the sampled matrix and $A=GBG^{-1}$:
--
--   1. $A$ is computationally indistinguishable from a uniform element of $\mathrm{Cl}(B)=\{PBP^{-1}:P\in\mathrm{GL}(n,\mathbb F_q)\}$;
--   2. given the blocks of $B$ and the trapdoor of $G$, one machine computes $A^kv$ for every $v\in\mathbb F_q^n$ and every integer $1\le k\le n^{O(1)}$, including the computation of the block powers. For every exponent $a$, with overwhelming probability over the trapdoor, it does so within $\tilde O(n)$ steps for all $v$ and all $1\le k\le n^a$.
--
--   Powers of $A$ are cheap through the identity $A^kv=G\,\mathrm{diag}(B_1^k,\dots,B_m^k)\,G^{-1}v$.
--
--   Differences from the source:
--   - reading: the strong (dual) ring-LPN assumption (Conjecture 2.5) → StrongLPN: some α ∈ (0,1) such that every quantum algorithm run within ⌊2^{(nε(n))^α}⌋ steps has advantage ≤ 2^{−(nε(n))^α} for large n, for every admissible rate; reason: Conjecture 2.5 as printed; a time-T distinguisher is a QAlg with budget T
--   - reading: polynomial-time constructible B = diag(B₁, …, B_m) with blocks of size ≤ r = polylog(n) → a family of block lists with sizes summing to n, each ≤ log₂(n+2)^ρ, output by a machine within (n+2)^k steps; reason: 'polylog' and 'polynomial-time constructible' are existential constants
--   - reading: sample G with its trapdoor from Theorem 2.17 → some sampler with all guarantees of Theorem 2.17(ii); reason: Theorem 2.17 is an existence statement
--   - reading: every integer 1 ≤ k ≤ n^{O(1)}; time Õ(n) → one machine; for every a, constants C, K with time C n log₂(n+2)^K for all 1 ≤ k ≤ n^a and all v, w.o.p. over the trapdoor; k is given in binary; reason: the constants of n^{O(1)} and Õ are existential; correctness and time hold for every sample whose circuit sizes are within the Theorem 2.17 bounds
--   - reading: sampling time / running time of an algorithm (word RAM with Θ(log n)-bit words, footnote 2) → the number of steps of a word-RAM machine (`Machine`, word size κ(⌊log₂ n⌋+1) bits, uniformly random words) on input [n, m(n)] (samplers) or the encoded input; reason: footnote 2 fixes the model; one program for all n is the uniform reading of 'efficiently samplable'
--   - encoding: Õ(f) = O(f · polylog n) → C · f(n) · log₂(n+2)^K for constants C, K; reason: Section 1.3 definition of Õ; the shift by 2 changes finitely many n and keeps the factor ≥ 1
--   - encoding: with overwhelming probability → with probability ≥ 1 − μ(n) for a negligible μ (PPADSIS.SubexpSIS.Negligible); reason: footnote 1, p. 6
--   - reading: QPT distinguisher → a quantum algorithm (QAlg: a word-RAM computation outputs a circuit over X, H, P, T, CX, run on |0…0⟩ and fully measured, then word-RAM post-processing) whose total step count plus gate count is at most (n+2)^k; reason: the standard uniform model of quantum polynomial time with a finite universal gate set; the paper fixes none
--   - encoding: the distinguisher receives the explicit matrix M → the input word list [n] followed by the entries of M row by row, each field element coded through the fixed bijection F_q ≃ Fin q; reason: Remark 2.3; the paper fixes no encoding
--   - encoding: a sampled tuple (M, {C_{f_i,M}}) → the sampler output: the encoded linear circuits C_mult, C_{f_1}, … followed by auxiliary words; M is the matrix computed by C_mult; reason: Remark 2.3: the trapdoor is the succinct description of M and the distinguisher gets the explicit M; every distribution of the paper supports mult
--   - encoding: inv(H, x) = H⁻¹x, or ⊥ if H is singular (and invT likewise) → supporting inv (invT) requires the sampled matrix to be invertible and the circuit to compute M⁻¹x ((Mᵀ)⁻¹x); reason: inv, invT are only supported on U*_n and GL(n, F_q), whose matrices are all invertible
-- source:
--   Hhan, Lee, Trapdoored Clifford Operators and Applications, arXiv:2610.01848v1, p. 15, Corollary 2.22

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

/-- **Corollary 2.22 (Efficient powers of pseudorandom conjugates)** (Hhan–Lee,
arXiv:2610.01848v1, p. 15). Fix a polynomial-time constructible block-diagonal matrix
`B = diag(B₁, …, B_m) ∈ Mat_{n×n}(F_q)` whose blocks have size at most `r = polylog(n)`. Under the
strong (dual) ring-LPN assumption, sample `G` with its trapdoor from Theorem 2.17 and set
`A = GBG⁻¹`. Then `A` is computationally indistinguishable from a uniform element of
`Cl(B) = {PBP⁻¹ : P ∈ GL(n, F_q)}`. Given the blocks of `B` and the trapdoor for `G`, `A^k v` can
be computed in `Õ(n)` time for every `v ∈ F_q^n` and every integer `1 ≤ k ≤ n^{O(1)}`, including
the computation of the block powers. -/
theorem corollary_2_22 (F : Type) [Field F] [Fintype F] [DecidableEq F] (B : ℕ → Blocks F)
    (ρ : ℕ) (hsum : ∀ n, ((B n).map Sigma.fst).sum = n)
    (hsize : ∀ n, ∀ blk ∈ B n, (blk.1 : ℝ) ≤ polylog ρ n)
    (hconstr : ∃ (P : Machine) (k : ℕ), ∀ n,
      P.probWithin n [n] ((n + 2) ^ k) (· = encBlocks (B n)) = 1)
    (hLPN : StrongLPN F) :
    ∃ S : Machine,
      TrapMatGuarantee (glMat F) [MatMap.multT, MatMap.inv, MatMap.invT] (fun n => (n : ℝ)) S ∧
      CompIndist
        (fun n g => expect S.prog (wordSize S.κ n) [n, n] (fun o => g (n :: encMat
          (trapMatrix (F := F) n n o * blockDiag (B n) n * (trapMatrix (F := F) n n o)⁻¹))))
        (unifLaw (X := fun n => Matrix (Fin n) (Fin n) F) (fun n => conjClass (blockDiag (B n) n))
          (fun n M => n :: encMat M)) ∧
      ∃ P : Machine, ∀ a : ℕ, ∃ (C K : ℕ) (μ : ℕ → ℝ), PPADSIS.SubexpSIS.Negligible μ ∧ ∀ n : ℕ,
        1 - μ n ≤ (prob S.prog (wordSize S.κ n) [n, n] (fun o =>
          ∀ (v : Fin n → F) (k : ℕ), 1 ≤ k → k ≤ n ^ a →
            P.probWithin n ((n :: (natBits k).length :: natBits k) ++ encBlocks (B n) ++
                encVec v ++ o) ⌊(C : ℝ) * n * polylog K n⌋₊
              (· = encVec ((trapMatrix (F := F) n n o * blockDiag (B n) n *
                (trapMatrix (F := F) n n o)⁻¹) ^ k *ᵥ v)) = 1)).toReal := by sorry

end TrapClifford
