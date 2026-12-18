-- Prove2me | Theorems.hex_32.hex_a0.Thm_NoLowDegTest_corollary_4_4
-- name    : NoLowDegTest.corollary_4_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T04:56:06.343826+00:00
-- url     : https://prove2.me/theorems/32a0fbc1-ee9f-57c9-afc3-e90255edad62
-- title:
--   Corollary 4.4 — learning codeword states: PGM success, minimax success $q^{H_{1/2}(Ge_t)-k}$ and the $1-\delta$ criterion
-- statement:
--   Let $q$ be prime, $n\ge1$, $C\subseteq\mathbb F_q^n$ a linear code of dimension $k$ with generator matrix $G$ (rows a basis of $C$), $t\in\mathbb N$, and let $M_{\mathrm{PGM}}$ be the pretty-good measurement for the uniform ensemble $\{|\psi_c\rangle^{\otimes t}:c\in C\}$.
--   (i) For every $c\in C$, $\Pr[M_{\mathrm{PGM}}\text{ outputs }c\mid|\psi_c\rangle^{\otimes t}]=q^{H_{1/2}(Ge_t)-k}$.
--   (ii) $\max_{\mathcal M}\min_{c\in C}\Pr[\mathcal M\text{ outputs }c\mid|\psi_c\rangle^{\otimes t}]=q^{H_{1/2}(Ge_t)-k}$, the maximum over all $C$-indexed POVMs being attained.
--   (iii) In particular, for every $\delta<1$, there exists a measurement that identifies every $c\in C$ with success probability at least $1-\delta$ if and only if $H_{1/2}(Ge_t)\ge k+\log_q(1-\delta)$.
--
--   Differences from the source:
--   - encoding: block length n → a nonempty finite index type ι; reason: n ≥ 1
--   - encoding: pretty-good measurement {ρ^{−1/2}|ϕ′_i⟩⟨ϕ′_i|ρ^{−1/2}} (sums to the support projector Π) → the same operators with I − Π added to one fixed outcome; reason: completion to a POVM; every ensemble vector lies in the support, so no success probability changes
--   - encoding: max_M min_c Pr[M outputs c] = v → (∀ POVM M, ∃ c, Pr[M outputs c] ≤ v) ∧ (∃ POVM M, ∀ c, v ≤ Pr[M outputs c]); reason: max–min with the maximum attained
--   - encoding: δ unrestricted in "success probability at least 1 − δ" → δ < 1; reason: log_q(1 − δ) is undefined for δ ≥ 1; for δ < 0 both sides are false
--   - encoding: "there exists a measurement" → there exists a C-indexed POVM on t copies; reason: the learner's measurement of Definition 2.1/Section 4.1
-- source:
--   Alrabiah, Arunachalam, Grewal and Wright, arXiv:2608.00265v1, Corollary 4.4, p. 24

import Mathlib
import Definitions.hex_97.hex_e8.Def_NoLowDegTest_Basic
import Definitions.hex_98.hex_b0.Def_NoLowDegTest_Learning

set_option autoImplicit false

open Matrix ComplexOrder

namespace NoLowDegTest

open Classical in
/-- Corollary 4.4, arXiv:2608.00265v1, p. 24 (Theorem 1.8 of the introduction): with `M_PGM` the
pretty-good measurement for the uniform ensemble `{|ψ_c⟩^{⊗t} : c ∈ C}`:
(i) for every `c ∈ C`, `Pr[M_PGM outputs c | |ψ_c⟩^{⊗t}] = q^{H_{1/2}(Ge_t) − k}`;
(ii) `max_M min_{c∈C} Pr[M outputs c | |ψ_c⟩^{⊗t}] = q^{H_{1/2}(Ge_t) − k}`;
(iii) for every `δ < 1` there is a measurement identifying every `c ∈ C` with success probability at
least `1 − δ` iff `H_{1/2}(Ge_t) ≥ k + log_q(1 − δ)`. -/
theorem corollary_4_4 {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {q : ℕ} [Fact q.Prime]
    (C : Submodule (ZMod q) (ι → ZMod q)) (k : ℕ) (G : Matrix (Fin k) ι (ZMod q))
    (hG : IsBasisRows G C) (t : ℕ) :
    let ψ : C → (Fin t → ι) → ℂ := fun c => tensorPow (phaseState (c : ι → ZMod q)) t
    let val : ℝ := (q : ℝ) ^ (renyiHalf q (synProb G t) - k)
    let PGM := pgm (fun c : C => ((Real.sqrt (Nat.card C : ℝ))⁻¹ : ℂ) • ψ c) 0
    -- (i)
    (IsPOVM PGM ∧ ∀ c : C, succProb PGM c (ψ c) = val) ∧
    -- (ii)
    ((∀ M : C → Matrix (Fin t → ι) (Fin t → ι) ℂ, IsPOVM M → ∃ c : C, succProb M c (ψ c) ≤ val) ∧
      ∃ M : C → Matrix (Fin t → ι) (Fin t → ι) ℂ, IsPOVM M ∧ ∀ c : C, val ≤ succProb M c (ψ c)) ∧
    -- (iii)
    ∀ δ : ℝ, δ < 1 →
      ((∃ M : C → Matrix (Fin t → ι) (Fin t → ι) ℂ, IsPOVM M ∧
          ∀ c : C, 1 - δ ≤ succProb M c (ψ c)) ↔
        (k : ℝ) + Real.logb q (1 - δ) ≤ renyiHalf q (synProb G t)) := by sorry

end NoLowDegTest
