-- Prove2me | Theorems.hex_20.hex_b3.Thm_HarrowThesis_Tradeoffs_theorem_4_8
-- name    : HarrowThesis.Tradeoffs.theorem_4_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T15:34:54.080853+00:00
-- url     : https://prove2.me/theorems/20b34750-c6e8-50d2-8317-b82d005837e1
-- title:
--   Theorem 4.8 — the noisy teleportation region C_NTP(ρ) is the regularized closure of Q ≤ max{I(A′⟩BX) : I(A′;B|X) + I(X;BE) ≤ R}
-- statement:
--   Let $\rho^{AB}$ be a state on finite systems $A,B$. The noisy teleportation capacity region $C_{\rm NTP}(\rho^{AB})$ — the pairs $(R,Q)$ with $R\ge0$, $Q\ge0$ and $\langle\rho^{AB}\rangle+R\,[c\to c]\ge Q\,[q\to q]$ (4.12) — equals
--   $$\widetilde C_{\rm NTP}(\rho^{AB}):=\overline{\bigcup_{l=1}^\infty\tfrac1l\,\widetilde C^{(1)}_{\rm NTP}((\rho^{AB})^{\otimes l})},$$
--   where $\widetilde C^{(1)}_{\rm NTP}(\rho^{AB})$ is the set of all $R\ge0$, $Q\ge0$ with $Q\le\max_\sigma\{I(A'\rangle BX)_\sigma:I(A';B|X)_\sigma+I(X;BE)_\sigma\le R\}$ (4.13), and $\sigma^{XA'BE}=\mathbb T(\psi^{ABE})$ (4.14) for an instrument $\mathbb T:A\to A'X$ and a purification $|\psi\rangle\langle\psi|^{ABE}\supseteq\rho^{AB}$ (the maximum taken over all of them, of every finite size and dimension).
--
--   Differences from the source:
--   - reading: max_σ over ensembles with finite but unbounded label sets and dimensions → a supremum in EReal over label sets Fin m and systems A′ = Fin k, E′ = Fin k′, E = Fin e of every size; reason: attainment of the maximum is not proved in the thesis (pitfall of the brief); EReal has no junk value, and the families are nonempty (trivial ensemble), so the supremum is a real number ≥ 0 whenever the bound Q or R is ≥ 0
--   - encoding: systems X, A′, E′, E of arbitrary finite dimension in the one-shot formulas → Fin m, Fin k, Fin k′, Fin e; reason: every finite system is isomorphic to some Fin d, and the entropic quantities are invariant under relabelling of bases; same values
--   - encoding: (ρ^{AB})^{⊗l} on A^n B^n (Alice holds A^l, Bob B^l) → bipPow ρ l on (Fin l → A) × (Fin l → B); reason: the same state with the tensor factors regrouped into Alice's and Bob's halves; same instances
--   - encoding: closure(⋃_{l=1}^∞ (1/l) C̃^{(1)}((ρ^{AB})^{⊗l})) and (Q, R) pairs → closure (⋃ l ≥ 1, (l : ℝ)⁻¹ • C l) in ℝ × ℝ with the product topology; the first coordinate is the first-named rate of the region; reason: the plane ℝ² with its usual topology; pointwise scaling of sets is the book's (1/l)C
--   - encoding: a rate z ≥ 0 in z[q → q], z[c → c], z[q q] (Definition 1.20 defines zα for z > 0; the regions contain rate 0) → rate z α = z • α if 0 < z, and the null resource otherwise; reason: a rate-0 term means the resource is absent; every rate used is ≥ 0 (region coordinates by definition, entropic coefficients by strong subadditivity), so no instance changes
--   - encoding: finite quantum systems A, B, … with density operators and quantum operations (QQ formalism, all spaces finite, p. 21) → finite types; states = PSD trace-one matrices; joint system AB = product type; operations = completely positive trace-preserving MatrixMap (Schrödinger picture); reason: every finite-dimensional Hilbert space with a basis is ℂ^X for a finite set X; same instances
--   - encoding: depth-ℓ resource = unordered collection; a protocol selects a permutation π (Definition 1.7); sequences (α_n)_{n≥1}; floors ⌊·⌋ → a list of finite resources; a protocol is built for the list order and Achieves allows any rearrangement L′ ~ L; sequences indexed from n = 0 (α_0 is data, referred to by (1.10) at n = 1 and by zα for zn < 1); Nat.floor and natural-number division; reason: choosing π is choosing the order of use, so the class of protocols is the same; same instances
--   - reading: "there exists an integer k" in Definition 1.16 → k ≥ 1; reason: ⌊n/k⌋ and "k sequential uses" are meaningless for k ≤ 0
--   - reading: (1.6) "for every ζ1 ⊃ ω1, ζ2 := (E_A ⊗ E_B)ζ1 ⊃ ω2" → every state on A′₂B′₂ extending ω2 is mapped by E_A ⊗ E_B to an extension of ω1; reason: E_A ⊗ E_B : A′₂B′₂ → A′₁B′₁ can only act on states of A′₂B′₂; the printed direction does not type-check, and "valid simulation" means valid inputs of N2 are encoded into valid inputs of N1
--   - reading: η-validity ‖P̂_i(Ω) − ω_π(i)‖₁ ≤ η (Definition 1.7), with Ω the test state on A^rel B^rel only → the bound holds for every input state of A′B′ whose restriction to A^rel B^rel is Ω; reason: P_i also acts on the absolute inputs, so P̂_i(Ω) is determined only after fixing an extension of Ω; the book quantifies over extensions in (1.6) and Definition 1.12
-- source:
--   Harrow, Applications of coherent classical communication and the Schur transform to quantum information theory, arXiv:quant-ph/0512255v1, Theorem 4.8, p. 107

import Mathlib
import Definitions.hex_37.hex_0c.Def_HarrowThesis_Tradeoffs_Regions

open scoped Matrix ComplexOrder MatrixMap Pointwise

namespace HarrowThesis.Tradeoffs

/-- **Theorem 4.8.** Harrow, arXiv:quant-ph/0512255v1, pp. 107–108. The noisy teleportation capacity region `C_NTP(ρ^{AB})` (pairs `(R, Q)`, `R, Q ≥ 0`, with `⟨ρ^{AB}⟩ + R [c → c] ≥ Q [q → q]`, (4.12)) equals `C̃_NTP(ρ^{AB}) := closure(⋃_{l ≥ 1} (1/l) C̃^{(1)}_NTP((ρ^{AB})^{⊗l}))`, where `C̃^{(1)}_NTP(ρ^{AB})` is the set of `R ≥ 0`, `Q ≥ 0` with `Q ≤ max_σ {I(A′⟩BX)_σ : I(A′;B|X)_σ + I(X;BE)_σ ≤ R}` (4.13), `σ^{XA′BE} = T(ψ^{ABE})` (4.14) for an instrument `T : A → A′X` and a purification `|ψ⟩⟨ψ|^{ABE} ⊇ ρ^{AB}`. The `max` is a supremum over ensembles of every finite size and dimension. -/
theorem theorem_4_8 {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) (hρ : HarrowThesis.Resources.IsDensity ρ) :
    capNTP ρ = ntpRegion ρ := by sorry

end HarrowThesis.Tradeoffs
