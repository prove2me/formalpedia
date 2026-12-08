-- Prove2me | Theorems.hex_17.hex_04.Thm_QCloneFan_eq_319
-- name    : QCloneFan.eq_319
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:18:19.807487+00:00
-- url     : https://prove2.me/theorems/1704aa47-ab86-526f-b2f9-4842c18413ec
-- title:
--   Eqs. (315)-(319) — DFT, gain-M/N amplifier, DFT: concentration (316)-(317) and requirements 1-3 with noise (M−N)/(MN)
-- statement:
--   For `1 ≤ N ≤ M`, modes `0, …, M−1` (`N` inputs then `M − N` blanks) and the ancilla `z` (`none`): (316)-(317) after the DFT (315) `a′_k = N^{-1/2}Σ_l e^{2πikl/N} a_l` on `|α⟩^{⊗N}` (where `⟨a_l†a_m⟩ = |α|²`), `⟨a′_k†a′_k⟩ = N|α|²` for `k = 0` and `0` otherwise; and the composition of the DFT (315), the amplifier (318) of gain `G = M/N` on modes `0, z` (`a′₀ = √G a₀ + √(G−1) a_z†`, `a′_z = √(G−1) a₀† + √G a_z`) and the DFT (319) on the `M` modes preserves the commutation relations (311), puts every output mean at the input coherent mean (308), and gives every rotated quadrature of every clone the variance `(1 + 2/N − 2/M)·½ = ½ + (M−N)/(MN)` (310).
--
--   Differences from the source:
--   - encoding: Heisenberg-picture transformations (315), (318), (319) → real quadrature matrices (ladderToQuad), composed; modes Option (Fin M), none = ancilla z; reason: as in eq_312
--   - reading: v = c x + d p with complex c, d → real c, d with c² + d² = 1; reason: as in eq_312
--   - encoding: (316)-(317) ⟨a′†_k a′_k⟩ with ⟨a†_l a_m⟩ = |α|² → Σ_{l,m} conj(F_{kl}) F_{km} α*α, F the DFT (315); reason: the computation of (316)-(317)
-- source:
--   H. Fan, Y.-N. Wang, L. Jing, J.-D. Yue, H.-D. Shi, Y.-L. Zhang, L.-Z. Mu, Quantum Cloning Machines and the Applications, arXiv:1301.2956v4, Sec. VIII.D, Eqs. (315)-(319), p. 70

import Mathlib
import Definitions.hex_fe.hex_26.Def_QCloneFan_Gaussian

noncomputable section

namespace QCloneFan

open Matrix MeasureTheory
open scoped ComplexConjugate Kronecker ComplexOrder

/-- **Sec. VIII.D, Eqs. (315)-(319)** (arXiv:1301.2956v4, p. 70; Braunstein et al.). For
`1 ≤ N ≤ M`, modes `0, …, M−1` (`N` inputs then `M − N` blanks) and the ancilla `z` (`none`):
(316)-(317) after the DFT (315) `a′_k = N^{-1/2}Σ_l e^{2πikl/N} a_l` on `|α⟩^{⊗N}` (where
`⟨a_l†a_m⟩ = |α|²`), `⟨a′_k†a′_k⟩ = N|α|²` for `k = 0` and `0` otherwise; and the composition of the
DFT (315), the amplifier (318) of gain `G = M/N` on modes `0, z`
(`a′₀ = √G a₀ + √(G−1) a_z†`, `a′_z = √(G−1) a₀† + √G a_z`) and the DFT (319) on the `M` modes
preserves the commutation relations (311), puts every output mean at the input coherent mean
(308), and gives every rotated quadrature of every clone the variance
`(1 + 2/N − 2/M)·½ = ½ + (M−N)/(MN)` (310). -/
theorem eq_319 (N M : ℕ) (hN : 1 ≤ N) (hNM : N ≤ M) :
    let z0 : Fin M := ⟨0, by omega⟩
    let G : ℝ := (M : ℝ) / N
    let dftN : Fin N → Fin N → ℂ := fun k l =>
      Complex.exp (2 * Real.pi * Complex.I * ((k : ℕ) * (l : ℕ) : ℕ) / N) / Real.sqrt N
    let u₁ : Matrix (Option (Fin M)) (Option (Fin M)) ℂ := fun p q =>
      match p, q with
      | some k, some l =>
        if h : (k : ℕ) < N ∧ (l : ℕ) < N then dftN ⟨k, h.1⟩ ⟨l, h.2⟩ else if k = l then 1 else 0
      | none, none => 1
      | _, _ => 0
    let u₂ : Matrix (Option (Fin M)) (Option (Fin M)) ℂ := fun p q =>
      if p = q then (if p = some z0 ∨ p = none then (Real.sqrt G : ℂ) else 1) else 0
    let v₂ : Matrix (Option (Fin M)) (Option (Fin M)) ℂ := fun p q =>
      if (p = some z0 ∧ q = none) ∨ (p = none ∧ q = some z0) then (Real.sqrt (G - 1) : ℂ) else 0
    let u₃ : Matrix (Option (Fin M)) (Option (Fin M)) ℂ := fun p q =>
      match p, q with
      | some k, some l =>
        Complex.exp (2 * Real.pi * Complex.I * ((k : ℕ) * (l : ℕ) : ℕ) / M) / Real.sqrt M
      | none, none => 1
      | _, _ => 0
    let S := ladderToQuad u₃ 0 * ladderToQuad u₂ v₂ * ladderToQuad u₁ 0
    (∀ (α : ℂ) (k : Fin N),
      ∑ l : Fin N, ∑ m : Fin N, conj (dftN k l) * dftN k m * (conj α * α) =
        if (k : ℕ) = 0 then ((N : ℂ) * ((‖α‖ ^ 2 : ℝ) : ℂ)) else 0) ∧
    PreservesCCR S ∧
    (∀ x p : ℝ,
      let μ : Option (Fin M) × Fin 2 → ℝ := fun q =>
        match q.1 with
        | some i => if (i : ℕ) < N then (if q.2 = 0 then x else p) else 0
        | none => 0
      ∀ k : Fin M, (S *ᵥ μ) (some k, 0) = x ∧ (S *ᵥ μ) (some k, 1) = p) ∧
    ∀ (k : Fin M) (c d : ℝ), c ^ 2 + d ^ 2 = 1 →
      quadVariance S (some k) c d = (1 + 2 / (N : ℝ) - 2 / (M : ℝ)) * (1 / 2) ∧
      quadVariance S (some k) c d = 1 / 2 + ((M : ℝ) - N) / ((M : ℝ) * N) := by sorry

end QCloneFan
