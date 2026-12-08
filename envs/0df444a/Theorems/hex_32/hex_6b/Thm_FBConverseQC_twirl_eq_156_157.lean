-- Prove2me | Theorems.hex_32.hex_6b.Thm_FBConverseQC_twirl_eq_156_157
-- name    : FBConverseQC.twirl_eq_156_157
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:27:30.579344+00:00
-- url     : https://prove2.me/theorems/326be291-53c2-5fce-9b2c-3ca2dce3950b
-- title:
--   Twirling, Eqs. (156)-(157) (corrected: $\Omega$ as in Corollary 23 and Proposition 31): the optimisation over $\rho_A$ can be restricted to $G$-invariant states
-- statement:
--   Let $G$ be a group with a $G$-invariant probability measure $\mu$ (normalised Haar measure), $U,V$ unitary representations of $G$ on $A,B$ ($U$ measurable), and $\mathcal E$ a $G$-covariant channel. For a state $\rho_A$ let $\bar\rho_A=\int_Gd\mu(g)\,U(g)\rho_AU(g)^\dagger$. Then:
--   (a) $U(h)\bar\rho_AU(h)^\dagger=\bar\rho_A$ for every $h\in G$;
--   (b) for every class $\Omega$ that contains $\mathbf{LC1}$, is instrument-closed (Theorem 22) and closed under composition, and every $\epsilon\in[0,1]$: $\beta^\Omega_\epsilon(\mathcal E,\bar\rho_A)\le\beta^\Omega_\epsilon(\mathcal E,\rho_A)$ ((156)-(157));
--   (c) hence $\inf_{\rho_A}\beta^\Omega_\epsilon(\mathcal E,\rho_A)=\inf$ over $G$-invariant states, i.e. the optimisation over $\rho_A$ can be restricted to invariant density operators.
--
--   Differences from the source:
--   - correction: Ω as in Corollary 23 and Proposition 31 (contains LC1; contains L) → Ω contains LC1, InstrumentClosed Ω and ClosedUnderComp Ω; reason: (156)-(157) use Corollary 23 and Proposition 31, whose corrected hypotheses are carried (L ⊆ LC1, so containing LC1 gives containing L); excluded: classes failing instrument closure or closure under composition
--   - reading: "a Haar (G-invariant) measure µ on G" → a left-invariant probability measure μ on a measurable group G, with the matrix entries of U measurable; reason: ρ̄_A must be a state, so µ is normalised; measurability of U makes the integral defined (its integrand is bounded); no topology is needed for the statement
--   - encoding: the matrix-valued integral ∫ dµ(g) g_A ρ_A → the entrywise integral; reason: the same matrix
--   - reading: "the optimisation over ρ_A can be restricted to those density operators invariant under the action of g_A" → clause (c): inf over all states = inf over G-invariant states; reason: the conclusion drawn in the text
--   - reading: the chain (156)-(157) β^Ω_ϵ(E, ρ̄_A) ≤ ∫ dµ(g) β^Ω_ϵ(E, g_A ρ_A) = β^Ω_ϵ(E, ρ_A) → its end-to-end inequality β^Ω_ϵ(E, ρ̄_A) ≤ β^Ω_ϵ(E, ρ_A) (clause (b)); the middle integral is not written; reason: by Proposition 31 the integrand is the constant β^Ω_ϵ(E, ρ_A), so (157) is the integral of a constant and the chain says exactly clause (b); writing it would need an integral of an EReal-valued function
--   - reading: ϵ an error probability → ϵ ∈ [0,1] as a hypothesis; reason: the paper’s range of ϵ (Theorem 22’s proof: ϵ_j ∈ [0,1]); outside it Definitions 1-3 are degenerate
--   - encoding: β^Ω_ϵ (Definition 3), an infimum that is +∞ when no measurement operation of Ω exists → an EReal-valued infimum; reason: Lean convention; a real infimum would give the junk value 0 on an empty set; same values on every instance of the paper
--   - encoding: finite-dimensional systems (each with a classical basis |i⟩, i = 1..dim) → nonempty finite index types ([Nonempty a], [Nonempty b] where a supremum or infimum over states occurs); reason: a system has dimension ≥ 1 in the paper; the instance only excludes the 0-dimensional case, which has no states
-- source:
--   Matthews, Wehner, Finite blocklength converse bounds for quantum channels, arXiv:1210.4722v2, Twirling, Eqs. (156)-(157) (Section V E), p. 12

import Mathlib
import Definitions.hex_12.hex_d4.Def_FBConverseQC_HypothesisTesting
import Definitions.hex_2e.hex_99.Def_FBConverseQC_Examples

open Matrix
open scoped ComplexOrder Kronecker

namespace FBConverseQC

/-- arXiv:1210.4722v2, Section V E, Eqs. (156)-(157), p. 12: for a group `G` with a Haar
(`G`-invariant, normalised) measure `µ`, (measurable) unitary representations `U`, `V` and a
`G`-covariant channel `E`, the twirl `ρ̄_A = ∫ g_A ρ_A dµ(g)` is invariant under every `g_A`, and,
for a class `Ω` satisfying the hypotheses of Corollary 23 and Proposition 31,
`β^Ω_ϵ(E, ρ̄_A) ≤ ∫ β^Ω_ϵ(E, g_A ρ_A) dµ(g) = β^Ω_ϵ(E, ρ_A)`; therefore the optimisation over `ρ_A`
can be restricted to invariant density operators. -/
theorem twirl_eq_156_157 {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Nonempty a] [Nonempty b] {G : Type} [Group G]
    [MeasurableSpace G] (μ : MeasureTheory.Measure G) [MeasureTheory.IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] (U : G →* Matrix.unitaryGroup a ℂ) (V : G →* Matrix.unitaryGroup b ℂ)
    (hU : ∀ i j : a, Measurable fun g => (U g : Matrix a a ℂ) i j)
    (E : QMap a b) (hE : IsCPTP E) (hcov : IsCovariant U V E) :
    (∀ ρ : Matrix a a ℂ, IsState ρ → ∀ h : G,
        (U h : Matrix a a ℂ) * twirlAvg μ U ρ * star (U h : Matrix a a ℂ) = twirlAvg μ U ρ) ∧
    (∀ Ω : OpClass, ClassContains Ω classLC1 → InstrumentClosed Ω → ClosedUnderComp Ω →
      ∀ ϵ : ℝ, 0 ≤ ϵ → ϵ ≤ 1 →
        (∀ ρ : Matrix a a ℂ, IsState ρ → betaChan Ω ϵ E (twirlAvg μ U ρ) ≤ betaChan Ω ϵ E ρ) ∧
        (⨅ ρ : {ρ : Matrix a a ℂ // IsState ρ}, betaChan Ω ϵ E ρ.1) =
          ⨅ ρ : {ρ : Matrix a a ℂ // IsState ρ ∧ ∀ g : G,
            (U g : Matrix a a ℂ) * ρ * star (U g : Matrix a a ℂ) = ρ}, betaChan Ω ϵ E ρ.1) := by sorry

end FBConverseQC
