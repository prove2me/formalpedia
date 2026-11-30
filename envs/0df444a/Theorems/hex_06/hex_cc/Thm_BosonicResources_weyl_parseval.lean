-- Prove2me | Theorems.hex_06.hex_cc.Thm_BosonicResources_weyl_parseval
-- name    : BosonicResources.weyl_parseval
-- status  : Proved
-- author  : @Senrui Chen
-- created : 2026-11-27T08:03:13.887545+00:00
-- url     : https://prove2.me/theorems/06ccd1f5-4017-4406-8c0f-93d3d0ee79ec
-- title:
--   Parseval identity for the Weyl characteristic function: $\int\chi_A\overline{\chi_B}\,d\xi=(2\pi)^n\operatorname{Tr}(AB^\dagger)$ for trace-class $A,B$
-- statement:
--   Let $A$ and $B$ be trace-class operators on the Fock space of $n$ bosonic modes, given by their matrix elements $A_{uv}=\langle u|A|v\rangle$ in the Fock basis ($u,v\in\mathbb N^n$), and let
--
--   $$
--   \chi_A(\xi)=\operatorname{Tr}\big(A\,e^{i\xi\cdot\hat r}\big)=\sum_{u}\sum_{v}A_{uv}\,\langle v|e^{i\xi\cdot\hat r}|u\rangle,\qquad \xi\in\mathbb R^{2n},
--   $$
--
--   be the Weyl characteristic function of $A$, and similarly $\chi_B$. Then
--
--   1. the iterated series defining $\chi_A(\xi)$ and $\chi_B(\xi)$ converge for every $\xi$;
--   2. the Hilbert–Schmidt pairing $\operatorname{Tr}(AB^\dagger)=\sum_u\sum_vA_{uv}\overline{B_{uv}}$ converges as an iterated series;
--   3. $\chi_A\,\overline{\chi_B}$ is integrable on $\mathbb R^{2n}$ and
--
--   $$
--   \int_{\mathbb R^{2n}}\chi_A(\xi)\,\overline{\chi_B(\xi)}\,d\xi\;=\;(2\pi)^{n}\,\operatorname{Tr}\big(AB^{\dagger}\big).
--   $$
--
--   For two density operators $\operatorname{Tr}(AB^\dagger)=\operatorname{Tr}(AB)$, so the identity computes overlaps of states from their characteristic functions; this is the Fourier-dual form of the phase-space trace formula $\operatorname{Tr}(\rho\hat O)=(2\pi)^n\int W_\rho W_{\hat O}$ of the source. For $B=|u\rangle\langle v|$ it is the inversion formula $A_{uv}=(2\pi)^{-n}\int\chi_A(\xi)\,\overline{\langle v|e^{i\xi\cdot\hat r}|u\rangle}\,d\xi$, which recovers the matrix elements of an operator from its characteristic function.
--
--   **Formalization Note** Operators are coefficient arrays indexed by occupation vectors; trace class is the published `Dependency50.P33.IsTraceClass` (existence of a nuclear expansion $A=\sum_k|L_k\rangle\langle R_k|$ with $\sum_k\|L_k\|\|R_k\|<\infty$). $\chi$ is the published `Support50.P14.oscillatorCharacteristic` and clause 1 is `OscillatorCharacteristicSummable`; coordinates are interleaved, `(j, 0)` $=q_j$, `(j, 1)` $=p_j$, and $d\xi$ is Lebesgue measure on $\mathbb R^{n\times2}$.
-- source:
--   Chen, Mele, Fanizza, Li, Mann, Huang, Chen, Preskill, What resources are needed for optimal learning of bosonic Gaussian states?, https://arxiv.org/abs/2603.18136, Sec. 2: "Any observable expectation value can be computed using Wigner functions according to Tr(ρÔ) = (2π)^n ∫ d^{2n}r W_ρ(r) W_Ô(r)" (the same identity in Fourier form, for characteristic functions); see also Wigner quasiprobability distribution, Wikipedia, https://en.wikipedia.org/wiki/Wigner_quasiprobability_distribution#Mathematical_properties, property 6 (state overlap) and property 7 (Tr(ρ̂Ĝ) = ∫dx∫dp W(x,p) g(x,p))

import Mathlib
import Definitions.hex_04.hex_a3.Def_QAlgorithms_Papers_Independent_Support50_P14

open QAlgorithms.Papers.Independent.Dependency50.P33 (IsTraceClass)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Support50.P14 (oscillatorCharacteristic OscillatorCharacteristicSummable)

open MeasureTheory

namespace BosonicResources

/-- **Parseval identity for the Weyl characteristic function of trace-class operators.**
Chen, Mele, Fanizza, Li, Mann, Huang, Chen, Preskill, *What resources are needed for optimal learning of bosonic
Gaussian states?*, arXiv:2603.18136, §2: "Any observable expectation value can be computed using Wigner functions
according to Tr(ρÔ) = (2π)^n ∫ d^{2n}r W_ρ(r) W_Ô(r)" (the Fourier-dual form of the same identity).

For trace-class operators `A, B` on the `n`-mode Fock space, with characteristic functions
`χ_A(ξ) = Tr(A e^{iξ·r̂})`, `χ_B`:
1. the iterated series defining `χ_A(ξ)`, `χ_B(ξ)` converge for every `ξ ∈ ℝ²ⁿ`;
2. the Hilbert–Schmidt pairing `Tr(A B†) = ∑_u ∑_v A_{uv} conj(B_{uv})` converges as an iterated series;
3. `χ_A · conj(χ_B)` is integrable and `∫_{ℝ²ⁿ} χ_A(ξ) conj(χ_B(ξ)) dξ = (2π)ⁿ Tr(A B†)`.

**Formalization Note.** Operators are Fock coefficient arrays; trace class is the published
`Dependency50.P33.IsTraceClass` (existence of a nuclear expansion); `χ` is the published
`Support50.P14.oscillatorCharacteristic` (interleaved coordinates), `dξ` is Lebesgue measure on `ℝ^{n × 2}`. For two
density operators `Tr(A B†) = Tr(AB)`; for `B = |u⟩⟨v|` the identity is the inversion formula
`A_{uv} = (2π)^{-n} ∫ χ_A(ξ) conj(⟨v|e^{iξ·r̂}|u⟩) dξ`. -/
theorem weyl_parseval {n : ℕ} (A B : Matrix (Occupation (Fin n)) (Occupation (Fin n)) ℂ)
    (hA : IsTraceClass A) (hB : IsTraceClass B) :
    OscillatorCharacteristicSummable A ∧ OscillatorCharacteristicSummable B ∧
    (∀ u, Summable (fun v => A u v * star (B u v))) ∧
    Summable (fun u => ∑' v, A u v * star (B u v)) ∧
    Integrable (fun ξ : Fin n × Fin 2 → ℝ =>
      oscillatorCharacteristic A ξ * star (oscillatorCharacteristic B ξ)) ∧
    ∫ ξ : Fin n × Fin 2 → ℝ, oscillatorCharacteristic A ξ * star (oscillatorCharacteristic B ξ) =
      (((2 * Real.pi) ^ n : ℝ) : ℂ) * ∑' u, ∑' v, A u v * star (B u v) := by sorry

end BosonicResources
