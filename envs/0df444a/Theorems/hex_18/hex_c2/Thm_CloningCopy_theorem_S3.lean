-- Prove2me | Theorems.hex_18.hex_c2.Thm_CloningCopy_theorem_S3
-- name    : CloningCopy.theorem_S3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:26:01.023992+00:00
-- url     : https://prove2.me/theorems/18c24abb-e8bd-59a6-8edc-6e52acea064d
-- title:
--   Theorem S3 — tomography to cloning with $c=2(c'+1)$
-- statement:
--   Fix $c'\ge0$. Let $d,N\ge0$, let $S$ be any set of density matrices on $\mathbb C^d$ and let $\varepsilon\ge0$. Suppose a tomography algorithm on $N$ copies — a POVM $\{E_x\}_{x\in X}$ on $(\mathbb C^d)^{\otimes N}$ with finitely many outcomes and an estimate $\hat\rho_x$ for every outcome — fails with probability
--
--   $$\Pr_{x}\big[F(\rho,\hat\rho_x)<1-\varepsilon\big]=\sum_{x:\,F(\rho,\hat\rho_x)<1-\varepsilon}\operatorname{Tr}(E_x\rho^{\otimes N})\ \le\ c'\varepsilon\qquad\text{for every }\rho\in S.$$
--
--   Then there is a CPTP map $\mathcal T:\mathrm{End}((\mathbb C^d)^{\otimes N})\to\mathrm{End}((\mathbb C^d)^{\otimes(N+1)})$ with
--
--   $$F\big(\rho^{\otimes(N+1)},\mathcal T(\rho^{\otimes N})\big)\ \ge\ 1-c\,\varepsilon\quad\text{for every }\rho\in S,\qquad c=2(c'+1).$$
--
--   $F$ is the squared Uhlmann fidelity throughout.
--
--   Differences from the source:
--   - encoding: "δ = O(ε) failure probability" and "fidelity at least 1 − cε for some constant c" → failure probability ≤ c′ε with c′ ≥ 0 fixed first, conclusion with c = 2(c′ + 1); reason: the proof's last line (after (S86), PDF 17): if δ ≤ c′ε then c = 2(c′ + 1); c depends on c′ only, not on S, d, N or ε
--   - reading: a tomography algorithm with Kraus operators {K_x} and estimates ρ̂_x (S75)-(S76) → a finite outcome type X, a POVM E_x ⪰ 0 with Σ_x E_x = I, and estimate states ρ̂_x; reason: (S75)-(S77) sum over x and use an orthonormal register |x⟩, i.e. a discrete outcome set; E_x = K_x†K_x, and every POVM has Kraus operators √E_x, so the POVM form changes no instance; countably infinite or continuous outcome sets, which the paper never treats, are not covered
--   - reading: "any class of quantum states" → any set S of density matrices on ℂ^d; reason: a class of states is a set of states
--   - encoding: ε (fidelity error, sign implicit) → hypothesis 0 ≤ ε; reason: for ε < 0 the hypothesis fails on every nonempty S (F ≤ 1 < 1 − ε puts every outcome in the failure event, so the failure probability is 1 > c′ε), so only a vacuous case is excluded
--   - encoding: Pr_{x∼p}[F(ρ, ρ̂_x) < 1 − ε] with p_x = Tr(K_x ρ^{⊗N} K_x†) → failureProb: Σ over {x | fidelity ρ (est x) < 1 − ε} of Re Tr(E_x ρ^{⊗N}); reason: the outcome probability of (S75); it is real
-- source:
--   Jeon, Sohn, Oh, Optimal copy complexity of quantum state cloning, arXiv:2608.24484v1, Supplemental Material, Theorem S3, p. 9

import Mathlib
import Definitions.hex_22.hex_e6.Def_CloningCopy_Cloning

noncomputable section

open MixedCloning.Optimal
open scoped Matrix ComplexOrder

namespace CloningCopy

attribute [local instance] Classical.propDecidable

/-- Theorem S3 (Supplemental Material, p. 9; PDF 15), tomography to cloning: fix `c' ≥ 0`. For any
class `S` of `d`-dimensional states, if a tomography algorithm on `N` copies (finite-outcome POVM
with estimates) has failure probability `Pr[F(ρ, ρ̂) < 1 − ε] ≤ c'ε` for every `ρ ∈ S`, then some
CPTP `N → N + 1` cloning map has `F(ρ^{⊗(N+1)}, T(ρ^{⊗N})) ≥ 1 − cε` on `S`, with `c = 2(c' + 1)`. -/
theorem theorem_S3 (c' : ℝ) (hc' : 0 ≤ c') (d N : ℕ) (S : Set (Op (Fin d)))
    (hS : ∀ ρ ∈ S, IsState ρ) (X : Type) [Fintype X]
    (E : X → Op (Word (Fin d) N)) (est : X → Op (Fin d)) (hA : IsTomographyAlgorithm E est)
    (ε : ℝ) (hε : 0 ≤ ε) (hfail : ∀ ρ ∈ S, failureProb E est ε ρ ≤ c' * ε) :
    ∃ T : Cloner d N (N + 1), QAlgorithms.IsChannel T ∧
      ∀ ρ ∈ S, 1 - 2 * (c' + 1) * ε ≤
        fidelity (tensorPower (N + 1) ρ) (T (tensorPower N ρ)) := by sorry

end CloningCopy
