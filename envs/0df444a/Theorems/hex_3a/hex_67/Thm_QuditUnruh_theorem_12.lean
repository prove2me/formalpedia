-- Prove2me | Theorems.hex_3a.hex_67.Thm_QuditUnruh_theorem_12
-- name    : QuditUnruh.theorem_12
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:11:05.337782+00:00
-- url     : https://prove2.me/theorems/3a677dec-0be6-50dd-94a8-7b63bfeee300
-- title:
--   Theorem 12 — the ensembles (45) give all Pareto-optimal points of the CQE region of the $1\to k$ qudit cloner
-- statement:
--   For $d\ge2$ and $k\ge1$:
--
--   1. for all $\lambda,\mu\ge0$ there is $p\in\Delta_d$ such that the ensemble (45) with parameter $p$ maximizes $I(AX;B)+\lambda I(A\rangle BX)+\mu(I(X;B)+I(A\rangle BX))$ for $\mathrm{Cl}_{1\to k}$ over all pure-state ensembles (44), i.e. it attains $D_{\lambda,\mu}(\mathrm{Cl}_{1\to k})$;
--   2. $\mathcal C_{CQE}(\mathrm{Cl}_{1\to k})$ is the convex hull of the union over $p\in\Delta_d$ of the one-state regions (16)-(18) of the ensembles (45).
--
--   Differences from the source:
--   - reading: "sufficient to obtain all Pareto-optimal points of the CQE capacity region" → (i) for all λ, μ ≥ 0 an ensemble (45) attains the maximum of the D_{λ,μ} objective, and (ii) C_CQE(Cl_{1→k}) = conv ⋃_p C^(1)_{CQE,ens45 p}; reason: (i) is what the proof shows and what p. 10 announces ("maximizes (43) for all λ, μ ≥ 0"); (ii) is how the proof of Theorem 14 uses the theorem
--   - reading: the ensemble parameters μ_1, …, μ_{d−1} with 1 − Σ μ_i in (45), and μ_1, …, μ_d in (51), (68), (72) → one probability vector p ∈ Δ_d (stdSimplex ℝ (Fin d)), cyclic shifts by Fin d subtraction; reason: both parametrizations describe the same probability vector; the paper uses them interchangeably
--   - encoding: ρ_k: output of the 1 → k cloner for an input of the form (45) (any purifications ψ_i) → entropies of clonerV d k on ens45 d p, with the canonical purifications |ψ_j⟩ = Σ_i √p(i−j) |i⟩|i⟩; reason: the entropies H(B), H(B|X), H(E|X) depend only on the marginals Tr_A ψ_j
--   - encoding: states (11) with pure φ_x^{AA'} → PureEnsemble: finite alphabet Fin m, distribution p, unit vectors φ_x in ℂ^r ⊗ ℂ^{A'} for a reference of any finite dimension r; reason: this is the class of states (11); every finite alphabet is some Fin m
--   - encoding: I(X;B), I(A⟩BX), I(AX;B) (and I(YX;B), I(Y;B|X), I(Y;E|X)) of the classical-quantum state (11) / (24) → the same quantities expanded in conditional entropies, H(B|X) = Σ_x p_X(x) H(B)_{ρ_x}, I(A⟩BX) = H(B|X) − H(AB|X), I(AX;B) = H(A|X) + H(B) − H(AB|X); reason: standard identities for a classical register X (and Y); same values
--   - encoding: entropies of infinite-dimensional output states → matrices over a countable basis, von Neumann entropy in [0,∞] defined through spectral decompositions in an orthonormal basis of ℓ², and a state enters a region only when the entropies it uses are finite (FiniteEntropies); reason: Lean has no trace-class functional calculus; for every input of these channels the entropies are finite, so the finiteness clause excludes no state
--   - encoding: logarithm of unspecified base (base d in the figures) → natural logarithm (Real.log, Real.negMulLog with 0 log 0 = 0); reason: every region and point is linear in the entropies, so a change of base rescales both sides of each identity by the same factor
--   - encoding: closure of the union (bar over ⋃ in (10), (12), (15), (19)) → closure of the union over n ≥ 1 of (1/n)·C^(1)(N^{⊗n}), tensor powers via the product isometry tensorPow; reason: same definition; the overline is in the PDF but lost in the text layer
-- source:
--   Jochym-O'Connor, Brádler, Wilde, Trade-off coding for universal qudit cloners motivated by the Unruh effect, arXiv:1103.0286v2, Theorem 12, p. 10

import Mathlib
import Definitions.hex_e0.hex_00.Def_QuditUnruh_Channel
import Definitions.hex_cc.hex_fa.Def_QuditUnruh_UnruhCloner
import Definitions.hex_12.hex_9e.Def_QuditUnruh_Regions
import Definitions.hex_5a.hex_87.Def_QuditUnruh_Tradeoff

/-!
Jochym-O'Connor, Brádler, Wilde, arXiv:1103.0286v2, Theorem 12, p. 10:
"An ensemble of the following form is sufficient to obtain all Pareto-optimal points of the CQE
capacity region of a 1 → k universal qudit cloner:
`(1/d)(|1⟩⟨1|^X ⊗ ψ_1^{AA'} + ⋯ + |d⟩⟨d|^X ⊗ ψ_d^{AA'})` (45), where `Tr_A(ψ_j^{AA'})` are the
cyclic shifts of `diag(1 − μ_1 − ⋯ − μ_{d−1}, μ_1, …, μ_{d−1})` and the states `ψ_i` are pure."

p. 10: "We shall find a state of the form (44) that maximizes (43) for all `λ, μ ≥ 0` for the
1 → k universal qudit cloners … The states that lead to this maximization will also form the
Pareto-optimal points for the full triple trade-off capacity region."

Formalization: (i) for every `λ, μ ≥ 0` some ensemble (45) maximizes the objective of `D_{λ,μ}`
(43) over all states (44); (ii) the CQE capacity region (15) of the cloner is the convex hull of
the one-state regions (16)-(18) of the ensembles (45). The ensemble parameter is written `p`
(the paper's `μ_i`), to avoid the clash with the weight `μ` of `D_{λ,μ}`.
-/

namespace QuditUnruh

open PureEnsemble

/-- **Theorem 12.** For `d ≥ 2` and `k ≥ 1`: (i) for all `λ, μ ≥ 0` there is `p ∈ Δ_d` whose
ensemble (45) maximizes `I(AX;B) + λ I(A⟩BX) + μ(I(X;B) + I(A⟩BX))` for `Cl_{1→k}` over all
pure-state ensembles (44); (ii) `C_CQE(Cl_{1→k})` is the convex hull of the union over
`p ∈ Δ_d` of the one-state regions of the ensembles (45). -/
theorem theorem_12 (d : ℕ) (hd : 2 ≤ d) (k : ℕ) (hk : 1 ≤ k) :
    (∀ lam mu : ℝ, 0 ≤ lam → 0 ≤ mu → ∃ p ∈ stdSimplex ℝ (Fin d),
      ∀ S : PureEnsemble (Fin d), S.IsValid → FiniteEntropies (clonerV d k) S →
        dynObj (clonerV d k) lam mu S ≤ dynObj (clonerV d k) lam mu (ens45 d p)) ∧
    capCQE (clonerV d k) =
      convexHull ℝ (⋃ p ∈ stdSimplex ℝ (Fin d), stateRegionCQE (clonerV d k) (ens45 d p)) := by sorry

end QuditUnruh
