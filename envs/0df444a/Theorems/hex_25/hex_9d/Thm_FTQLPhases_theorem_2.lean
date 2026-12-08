-- Prove2me | Theorems.hex_25.hex_9d.Thm_FTQLPhases_theorem_2
-- name    : FTQLPhases.theorem_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:30:47.210916+00:00
-- url     : https://prove2.me/theorems/259dc8a7-9db9-5056-945f-f36df90bc082
-- title:
--   Theorem 2 — stabilizer color codes on a $D$-simplex lattice and on a $(D-1)$-facet are in different LC phases
-- statement:
--   Let $\Gamma_D$ (a family over linear dimension $L$) tile a $D$-simplex, $D\ge3$, and let $\Gamma_{D-1}\subseteq\Gamma_D$ be a $(D-1)$-dimensional facet. Let $\Sigma^{(x,z)}_{\Gamma_D}$ and $\Sigma^{(x',z')}_{\Gamma_{D-1}}$ be stabilizer color codes ($x+z=D-2$, $x'+z'=D-3$) with isometric decoding maps $D_1,D_2$ and $D_1[\Sigma^{(x,z)}_{\Gamma_D}]=D_2[\Sigma^{(x',z')}_{\Gamma_{D-1}}]$. Then the two code spaces are in different LC phases: no pair of shallow locally reversible LC circuits ($r\ell=O(\mathrm{polylog}\,n)$) maps them into each other and satisfies Eq. (12).
--
--   Differences from the source:
--   - encoding: systems of growing size n; ≈ is ‖·‖₁ = 1/Ω(poly(n)) (Eq. (1)) → families indexed by k with n_k = |V_k| qudits; f(k) ≤ C (n_k + 1)^(−c) for constants C, c > 0 and all k; reason: for real-valued quantities a bound for all k with a larger C is the same as a bound for all large n
--   - reading: gates may add unentangled qudits or trace out qudits (p. 3) → one register of qudit slots per system; added or traced-out qudits are idle slots in a fixed state, reset by local channels; noise acts on every slot; reason: keeps all maps on one Hilbert space per system; adding or discarding a qudit is a local reset channel on an idle slot
--   - reading: range-r gate: supported in a ball of radius ≤ r of a lattice in ℝ^D; z nearest neighbours, balls of ≤ γ(rt)^D sites → region of diameter ≤ r in the site graph (extended graph distance); lattice family with ≤ z neighbours per site and ≤ γR^D sites per ball of radius R ≥ 1; reason: Appendix D (Eq. (D6)) lets one layer spread a support by r; graph and Euclidean distances on a regular lattice agree up to constants absorbed in γ
--   - reading: "Γ_D tiles a D-simplex and has linear dimension L", compatible color-code lattices (refs. [80, 81, 96-98]) → dual description: a (D+1)-coloured geometric triangulation of L·Δ^D with unsubdivided boundary; qubits are its D-simplices; the qubit graph is a D-dimensional lattice family and c L^D ≤ n ≤ c⁻¹ L^D; reason: the paper fixes the class only by reference; this is the standard description of simplex color codes and is not restricted to one explicit lattice family
--   - reading: Γ_{D−1} ⊆ Γ_D a (D−1)-dimensional facet; the code on Γ_{D−1} → the qubits containing one corner (the star of the corner), with the (x′, z′) code of its link, padded with |0⟩ on Γ_D ∖ Γ_{D−1}; reason: the proof pads the smaller code with a fixed state ρ_Q on Γ_D ∖ Γ_{D−1}; LC circuits may add or trace out qubits (p. 3)
--   - reading: "in different LC phases" (Section IV C, Definition 1) → ¬ LCEquiv for the code spaces with isometric decoding maps D₁, D₂ with equal images Ω; reason: the proof uses decoding/encoding maps with D_{D−1}[Σ] = D_D[Σ] = Ω (Eq. (54)); code spaces carry isometric decoding maps (Section IV A)
--   - encoding: D ≥ 3 (implicit: x′ + z′ = D − 3) → hypothesis 3 ≤ D; reason: avoids natural-number truncation of D − 3
-- source:
--   C. V. Coane, S. Gu, A. Kubica, Fault Tolerant Quantum Phases of Matter, arXiv:2609.39879v1, Theorem 2, p. 17 (proof on pp. 17-18)

import Mathlib
import Definitions.hex_10.hex_a3.Def_FTQLPhases_Basic
import Definitions.hex_4e.hex_74.Def_FTQLPhases_Lattice
import Definitions.hex_21.hex_28.Def_FTQLPhases_Circuits
import Definitions.hex_ff.hex_02.Def_FTQLPhases_Phases
import Definitions.hex_da.hex_39.Def_FTQLPhases_Stabilizer
import Definitions.hex_c2.hex_cb.Def_FTQLPhases_SingleShot
import Definitions.hex_31.hex_3a.Def_FTQLPhases_ColorCode

/-!
Coane, Gu, Kubica, arXiv:2609.39879v1, Theorem 2, p. 17.
The family is indexed by `k` with lattices `T k` of linear dimension `L_k` (`n ≍ L^D` qubits); the
qubit graph of `Γ_D` is a `D`-dimensional lattice family on which circuit ranges are measured;
`D ≥ 3` (implicit: `x' + z' = D − 3`). Both codes are stabilizer color codes
(`x + z = D − 2`, `x' + z' = D − 3`); `Γ_{D−1}` is the facet opposite corner `c k`. "Different LC
phases" is the negation of Section IV C's LC equivalence for the code spaces with isometric
decoding maps `D₁, D₂` with `D₁[Σ₁] = D₂[Σ₂] = Ω` (Eq. (54)).
-/

open Matrix

namespace FTQLPhases

/-- **Theorem 2.** Stabilizer color codes on a `D`-simplex lattice `Γ_D` and on a
`(D−1)`-dimensional facet `Γ_{D−1}` are in different LC phases. -/
theorem theorem_2 {D : ℕ} (hD : 3 ≤ D) (T : ℕ → SimplexColorLattice D)
    (hT : ∀ k, (T k).IsValid) (zq : ℕ) (γ : ℝ)
    (hlat : IsLatticeFamily (V := fun k => (T k).Qb) (fun k => (T k).qubitGraph) D zq γ)
    (hL : ∃ c : ℝ, 0 < c ∧ ∀ k, c * ((T k).L : ℝ) ^ D ≤ (famSize (fun k => (T k).Qb) k : ℝ) ∧
      (famSize (fun k => (T k).Qb) k : ℝ) ≤ c⁻¹ * ((T k).L : ℝ) ^ D)
    (x z x' z' : ℕ) (hxz : x + z = D - 2) (hxz' : x' + z' = D - 3) (c : ℕ → Fin (D + 1))
    {Lg : Type} [Fintype Lg] [DecidableEq Lg] (D₁ D₂ : ∀ k, SupOp (Cfg (T k).Qb 2) Lg) (hD₁ : IsDecoding D₁) (hD₂ : IsDecoding D₂)
    (hiso₁ : ∀ k, IsIsometricOn (D₁ k) ((T k).colorCode x z).codeStates)
    (hiso₂ : ∀ k, IsIsometricOn (D₂ k) ((T k).facetCode (c k) x' z').codeStates)
    (hΩ : ∀ k, D₁ k '' ((T k).colorCode x z).codeStates =
      D₂ k '' ((T k).facetCode (c k) x' z').codeStates) :
    ¬ LCEquiv (fun k => (T k).qubitGraph) (fun k => ((T k).colorCode x z).codeStates)
      (fun k => ((T k).facetCode (c k) x' z').codeStates) D₁ D₂ := by sorry

end FTQLPhases
