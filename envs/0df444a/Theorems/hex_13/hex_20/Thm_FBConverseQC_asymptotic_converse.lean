-- Prove2me | Theorems.hex_13.hex_20.Thm_FBConverseQC_asymptotic_converse
-- name    : FBConverseQC.asymptotic_converse
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:27:08.73973+00:00
-- url     : https://prove2.me/theorems/1320431e-1a7f-5ab7-b9b3-1c5e8de3c150
-- title:
--   Asymptotic converse, Eqs. (136)-(139) (corrected: $M^E_\epsilon$ and $\limsup$ in (139)): $\limsup_n\frac1n\log M^E_\epsilon(\mathcal E^{\otimes n})\le\frac{1}{1-\epsilon}\max_\rho I(\mathcal E,\rho)$
-- statement:
--   Let $\mathcal E\in\mathrm{ops}(A\to B)$.
--   (a) (136) For $\epsilon<1$ (a code forces $\epsilon\ge0$), $n\ge1$ and every entanglement-assisted $(M,\epsilon,\rho_{A^n})$ code for $\mathcal E^{\otimes n}$: $\log M\le\big(\sup_{\rho'}I(\mathcal E^{\otimes n},\rho')+h(\epsilon)\big)/(1-\epsilon)$.
--   (b) (138) For every $n$: $\sup_{\rho_{A^n}}I(\mathcal E^{\otimes n},\rho_{A^n})\le n\sup_{\rho_A}I(\mathcal E,\rho_A)$.
--   (c) (139) For $\epsilon<1$ and every $\delta>0$ there is $N$ such that for all $n\ge N$ every entanglement-assisted $(M,\epsilon,\rho_{A^n})$ code for $\mathcal E^{\otimes n}$ has $\frac1n\log M\le\frac{1}{1-\epsilon}\sup_\rho I(\mathcal E,\rho)+\delta$; i.e. $\limsup_n\frac1n\log M^E_\epsilon(\mathcal E^{\otimes n})\le\frac{1}{1-\epsilon}\sup_\rho I(\mathcal E,\rho)$.
--   (d) ("taking the limit $\epsilon\to0$") For every $\delta>0$ there is $\epsilon_0>0$ such that for all $\epsilon\in(0,\epsilon_0)$, eventually in $n$ every such code has $\frac1n\log M\le\sup_\rho I(\mathcal E,\rho)+\delta$; i.e. $\lim_{\epsilon\to0}\limsup_n\frac1n\log M^E_\epsilon(\mathcal E^{\otimes n})\le\sup_\rho I(\mathcal E,\rho)$, the converse half of the BSST formula (127) recovered from Theorem 18.
--
--   Differences from the source:
--   - correction: M_ϵ((E^{⊗n})) in (139) → entanglement-assisted codes (M^E_ϵ); reason: (136), from which (139) is derived, bounds M^E_ϵ, and Section V D concerns entanglement-assisted coding (the BSST formula (127) for M^E_ϵ); the unassisted bound follows, since an unassisted code is an assisted one with trivial A_E, B_E (Definition 9); no case is excluded
--   - reading: lim_{n→∞} (1/n) log M_ϵ(E^{⊗n}) ≤ … (139) → ∀ δ > 0, eventually in n, (1/n) log M ≤ … + δ for every code, i.e. a limsup bound; reason: the paper does not show the limit exists; the limsup bound is what the derivation gives and implies the printed one whenever the limit exists
--   - encoding: log M^E_ϵ(E^{⊗n}, ρ_An) and M^E_ϵ(E^{⊗n}) ("the largest M") → bounds for every (M, ϵ, ρ) code; reason: equivalent, and avoids the junk value of sSup of an unbounded set of naturals
--   - reading: max over ρ_An and ρ_A in (136), (138), (139) → supremum / infimum (⨆ / ⨅); reason: attainment is not established at this point of the paper; the supremum is the value of the maximum whenever it is attained
--   - encoding: "Taking the limit ϵ → 0" → ∀ δ > 0, ∃ ϵ₀ > 0, ∀ ϵ ∈ (0, ϵ₀), eventually in n, (1/n) log M ≤ sup I + δ for every code; reason: the ε-δ form of lim_{ϵ→0+} limsup_n (1/n) log M^E_ϵ(E^{⊗n}) ≤ sup_ρ I(E, ρ)
--   - reading: ϵ (with division by 1 − ϵ) → ϵ < 1, and 0 < ϵ in the limit ϵ → 0; reason: the expressions are defined only for ϵ < 1; 0 ≤ ϵ follows from the code hypothesis in (a) and (c), so it is not repeated (trap 36)
--   - encoding: log with no printed base → base 2 for log M, I and h; reason: a common base; every inequality is base-invariant
--   - reading: the identity (137) of Adami and Cerf, quoted from [22] → not stated; (138) is clause (b); reason: (137) is a quoted result (as printed, an equality for arbitrary ρ_{A1A2}, of which only the subadditive direction holds in general and is what (138) needs); it is not a result of this paper
--   - encoding: finite-dimensional systems (each with a classical basis |i⟩, i = 1..dim) → nonempty finite index types ([Nonempty a], [Nonempty b] where a supremum or infimum over states occurs); reason: a system has dimension ≥ 1 in the paper; the instance only excludes the 0-dimensional case, which has no states
-- source:
--   Matthews, Wehner, Finite blocklength converse bounds for quantum channels, arXiv:1210.4722v2, Asymptotic converse, Eqs. (136)-(139) (Section V D), p. 11

import Mathlib
import Definitions.hex_12.hex_d4.Def_FBConverseQC_HypothesisTesting
import Definitions.hex_8d.hex_8a.Def_FBConverseQC_Codes

open Matrix
open scoped ComplexOrder Kronecker

namespace FBConverseQC

/-- arXiv:1210.4722v2, Section V D, Eqs. (136)-(139), p. 11 (the converse half of the abstract's
large-blocklength claim). For a channel `E` and `ϵ < 1` (a code forces `ϵ ≥ 0`):
(136) every entanglement-assisted `(M, ϵ, ρ_{A^n})` code for `E^{⊗n}` has
`log M ≤ (sup_{ρ_{A^n}} I(E^{⊗n}, ρ_{A^n}) + h(ϵ))/(1 − ϵ)`;
(138) `sup_{ρ_{A^n}} I(E^{⊗n}, ρ_{A^n}) ≤ n sup_{ρ_A} I(E, ρ_A)`;
(139) `limsup_n (1/n) log M^E_ϵ(E^{⊗n}) ≤ sup_ρ I(E, ρ)/(1 − ϵ)` (corrected from the printed `M_ϵ` and
`lim`), written as an eventual bound uniform over all codes;
and the limit `ϵ → 0`: `lim_{ϵ→0} limsup_n (1/n) log M^E_ϵ(E^{⊗n}) ≤ sup_ρ I(E, ρ)`. -/
theorem asymptotic_converse {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Nonempty a] [Nonempty b] (E : QMap a b) (hE : IsCPTP E) :
    (∀ ϵ : ℝ, ϵ < 1 → ∀ n : ℕ, 1 ≤ n → ∀ (M : ℕ) (ae be : Type) [Fintype ae] [DecidableEq ae]
        [Fintype be] [DecidableEq be] (C : EACode (Fin n → a) (Fin n → b) ae be M)
        (ρ : Matrix (Fin n → a) (Fin n → a) ℂ), C.IsCodeFor (tensorPow E n) ϵ ρ →
        Real.logb 2 M ≤ ((⨆ ρ' : {ρ' : Matrix (Fin n → a) (Fin n → a) ℂ // IsState ρ'},
          chanMutualInfo (tensorPow E n) ρ'.1) + binEnt ϵ) / (1 - ϵ)) ∧
    (∀ n : ℕ, (⨆ ρ' : {ρ' : Matrix (Fin n → a) (Fin n → a) ℂ // IsState ρ'},
        chanMutualInfo (tensorPow E n) ρ'.1) ≤
        n * ⨆ ρ : {ρ : Matrix a a ℂ // IsState ρ}, chanMutualInfo E ρ.1) ∧
    (∀ ϵ : ℝ, ϵ < 1 → ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (M : ℕ) (ae be : Type)
        [Fintype ae] [DecidableEq ae] [Fintype be] [DecidableEq be]
        (C : EACode (Fin n → a) (Fin n → b) ae be M) (ρ : Matrix (Fin n → a) (Fin n → a) ℂ),
        C.IsCodeFor (tensorPow E n) ϵ ρ →
        Real.logb 2 M / n ≤ (⨆ ρ : {ρ : Matrix a a ℂ // IsState ρ}, chanMutualInfo E ρ.1) / (1 - ϵ) + δ) ∧
    (∀ δ : ℝ, 0 < δ → ∃ ϵ₀ : ℝ, 0 < ϵ₀ ∧ ∀ ϵ : ℝ, 0 < ϵ → ϵ < ϵ₀ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        ∀ (M : ℕ) (ae be : Type) [Fintype ae] [DecidableEq ae] [Fintype be] [DecidableEq be]
        (C : EACode (Fin n → a) (Fin n → b) ae be M) (ρ : Matrix (Fin n → a) (Fin n → a) ℂ),
        C.IsCodeFor (tensorPow E n) ϵ ρ →
        Real.logb 2 M / n ≤ (⨆ ρ : {ρ : Matrix a a ℂ // IsState ρ}, chanMutualInfo E ρ.1) + δ) := by sorry

end FBConverseQC
