-- Prove2me | Theorems.hex_10.hex_9b.Thm_AntiSymCheap_corollary_13
-- name    : AntiSymCheap.corollary_13
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:21:49.52038+00:00
-- url     : https://prove2.me/theorems/109b1897-b0dc-5e60-a8a5-e19ee0eb430c
-- title:
--   Corollary 13: on a $\lambda$-isotypic input, Algorithm 3 returns an anti-symmetric state on $\lambda'_1$ qudits with probability $\ge1-\epsilon$
-- statement:
--   Let $d,n\ge1$, $\epsilon\in(0,1]$, $W$ admissible and $\lambda\vdash_d n$, and let $X$ be a density matrix on $(\mathbb C^d)^{\otimes n}$ supported on the $\lambda$-isotypic component ($\Pi_\lambda X=X$); in particular $X=|\psi\rangle\langle\psi|$ for a unit vector $\psi$ in that component. Let $O$ be the outcome-$\lambda'_1$ output of Algorithm 3 on $X$. Then $O$ is anti-symmetric ($\Pi O\Pi=O$, with $\Pi$ the anti-symmetric projector on its $\lambda'_1$ qudits) and $\operatorname{Tr}O\ge1-\epsilon$.
--
--   Differences from the source:
--   - encoding: registers as sets of qudits that move between registers → a classical-quantum state on the fixed n-qudit space indexed by the content S of the anti-symmetric register; the outcome-k output is the reduced state of the register qudits in increasing order; reason: the algorithms only relabel qudits; the returned state is anti-symmetric, so P_σ X P_σ† = X and the order of the register does not change it
--   - reading: Algorithm 1 step 1: "Let W be any unitary preparing the uniform superposition" → the algorithms take a family W of such unitaries (IsPrepFamily W) and the statement holds for every such family; reason: the paper leaves W free; the guarantee is claimed for every choice
--   - reading: log in ⌈nd log(d/ϵ)⌉ and 2n⌈nd log(2nd/δ)⌉ (base not stated) → natural logarithm; reason: the paper fixes no base; the bound changes with the base, so one base is fixed
--   - reading: d, n (not quantified) → d ≥ 1, n ≥ 1; reason: standing assumption: qudits ℂ^d with d ≥ 1, and at least one input qudit
--   - reading: "a confidence parameter ϵ" → ϵ ∈ (0, 1]; reason: the paper gives no range; the round count uses log(d/ϵ) ≥ 0
--   - encoding: "it returns an anti-symmetric state on k = λ′_1 qudits with probability at least 1 − ϵ" → the outcome-λ′_1 output O satisfies Π O Π = O and Tr O ≥ 1 − ϵ; reason: the trace of an outcome branch is its probability
--   - encoding: "a randomly selected qudit from the candidates register" → a uniformly random candidate; reason: uniform choice is what gives the success probability ⟨ψ|B_S|ψ⟩ of Eq. (70)
--   - generalization: "Let |ψ⟩ be a state in the λ-isotypic component" → every density matrix X with Π_λ X = X; reason: the paper's remark after the corollary (p. 20: "by convexity, if a mixed state ρ is supported on the λ-isotypic component, then the same conclusion holds"); the printed pure case is X = |ψ⟩⟨ψ| with Π_λψ = ψ
-- source:
--   arXiv:2610.06737v1, Corollary 13, p. 20

import Mathlib
import Definitions.hex_1b.hex_c4.Def_AntiSymCheap_Algorithms
import Definitions.hex_75.hex_6e.Def_AntiSymCheap_SchurWeyl

/-!
# Corollary 13

arXiv:2610.06737v1, Corollary 13, p. 20 (Algorithm 3, p. 14).
-/

noncomputable section

open scoped Matrix BigOperators

namespace AntiSymCheap

open QAlgorithms QAlgorithms.Schur

/-- Corollary 13 (p. 20): if `|ψ⟩` is a state in the `λ`-isotypic component of `(ℂ^d)^{⊗n}`,
Algorithm 3 (confidence `ϵ`, every admissible `W`) applied to `|ψ⟩` returns an anti-symmetric
state on `k = λ'_1` qudits with probability at least `1 − ϵ`; "by convexity, if a mixed state `ρ`
is supported on the `λ`-isotypic component, then the same conclusion holds" (p. 20). Stated for
every density matrix `X` supported on the `λ`-isotypic component (`Π_λ X = X`), which includes
the pure case `X = |ψ⟩⟨ψ|` with `Π_λ|ψ⟩ = |ψ⟩`: the outcome-`λ'_1` output `O` satisfies
`Π O Π = O` (`Π` the anti-symmetric projector on all `λ'_1` output qudits) and `Tr O ≥ 1 − ϵ`. -/
theorem corollary_13 (d n : ℕ) (hd : 1 ≤ d) (hn : 1 ≤ n) (ϵ : ℝ) (hϵ : 0 < ϵ) (hϵ1 : ϵ ≤ 1)
    (W : PrepFamily) (hW : IsPrepFamily W) (μ : Partition d n) (X : Op d n)
    (hX : IsDensityMatrix X) (hiso : isotypicProjector μ * X = X) :
    let O := alg3Out d W ϵ X (firstColLen μ.val)
    antiProjOn d Finset.univ * O * antiProjOn d Finset.univ = O ∧ 1 - ϵ ≤ O.trace.re := by sorry

end AntiSymCheap
