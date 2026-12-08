-- Prove2me | Theorems.hex_36.hex_b4.Thm_SymBreakQGT_theorem_K_8
-- name    : SymBreakQGT.theorem_K_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T12:10:23.040026+00:00
-- url     : https://prove2.me/theorems/36b4ac39-55aa-5369-8b33-635f58a0a171
-- title:
--   Theorem K.8 — QLAN in generator coordinates: |J|-mode Gaussian shift Φ^ρ_{√r Cu}, C_{(k,l),i} = i√(μ_k−μ_l)⟨l|X_i|k⟩
-- statement:
--   **Theorem K.8** (QLAN in generator coordinates; = Theorem C.3; arXiv:2609.11926v3, SM p. 101). Let
--   `ρ` be a state on `ℂ^d`, `{X_i}` Hermitian operators, `r > 0`, and
--   `ρ^{(r)}_{u,n} = (e^{i n^{−1/2} Σ u_i X_i} ρ e^{−i n^{−1/2} Σ u_i X_i})^{⊗⌊rn⌋}` (K.44). With
--   `ρ = Σ_k μ_k |k⟩⟨k|`, `J = {(k, l) : μ_k > μ_l} ≠ ∅` (i.e. `ρ ≠ I/d`), the `|J|`-mode reference state
--   `Φ^ρ = ⊗_{(k,l)∈J} φ_{β_kl}`, `β_kl = −ln(μ_l/μ_k)` (vacuum if `μ_l = 0`) (K.48),
--   `Φ^ρ_z = D(z)Φ^ρD(z)†` (K.47), (K.49) and `C_{(k,l),i} = i√(μ_k − μ_l) ⟨l|X_i|k⟩` (K.50): for
--   `ε ∈ [0, 1/12)` and `6ε < κ < 1/2` there are channels `T^{(r)}_n : T₁(H^{⊗⌊rn⌋}) → T₁(F)`,
--   `S^{(r)}_n : T₁(F) → T₁(H^{⊗⌊rn⌋})` with
--   `sup_{‖u‖ ≤ n^ε} ‖T^{(r)}_n(ρ^{(r)}_{u,n}) − Φ^ρ_{√r Cu}‖₁ = O(n^{−1/2+κ})` and
--   `sup_{‖u‖ ≤ n^ε} ‖ρ^{(r)}_{u,n} − S^{(r)}_n(Φ^ρ_{√r Cu})‖₁ = O(n^{−1/2+κ})` (K.52), for every
--   eigen-decomposition.
--
--   Differences from the source:
--   - encoding: finite-dimensional Hilbert spaces H, H′ and states on them → ℂ^d, ℂ^{d′} for finite types d, d′; states are PSD trace-one matrices; reason: every finite-dimensional Hilbert space is unitarily ℂ^d
--   - encoding: the eigenvalue decomposition ρ = Σ μ_k|k⟩⟨k| (non-unique for degenerate spectra) → every eigen-decomposition (μ, e) with IsEigenDecomp; reason: the paper's choice is arbitrary; the statement holds for each
--   - encoding: operators on a bosonic Fock space, trace norm, channels on trace-class operators → coefficient arrays in the number basis (M → ℕ), the published Dependency50.P33 traceSize (trace norm in ℝ≥0∞) and IsTraceClassChannel; reason: no energy cutoff; same objects
--   - encoding: ‖u‖ for u ∈ ℝ^p → the Euclidean norm eNorm u; reason: the paper's norm on ℝ^p
--   - encoding: an error O(n^{−1/2+κ}) → Asymptotics.IsBigO atTop (resp. ∃ C, ∀ᶠ n, error ≤ C n^{−1/2+κ}, the supremum over the parameter ball inside); reason: definition of O(·); the sup is bounded pointwise in the parameter, avoiding a real ⨆ of an unbounded set
-- source:
--   K. Yamaguchi, H. Tajima, Quantifying Symmetry Breaking with Metric Adjusted Quantum Geometric Tensors, arXiv:2609.11926v3, Theorem K.8, SM p. 101 (PDF 111)

import Mathlib
import Definitions.hex_fc.hex_7d.Def_SymBreakQGT_Basic
import Definitions.hex_fb.hex_c2.Def_SymBreakQGT_SDP
import Definitions.hex_5c.hex_33.Def_SymBreakQGT_Gaussian
import Definitions.hex_ac.hex_3b.Def_SymBreakQGT_QLAN

open Matrix Filter Asymptotics
open scoped ComplexOrder Manifold ContDiff Topology ENNReal

namespace SymBreakQGT

/-- **Theorem K.8** (QLAN in generator coordinates; = Theorem C.3; arXiv:2609.11926v3, SM p. 101). Let
`ρ` be a state on `ℂ^d`, `{X_i}` Hermitian operators, `r > 0`, and
`ρ^{(r)}_{u,n} = (e^{i n^{−1/2} Σ u_i X_i} ρ e^{−i n^{−1/2} Σ u_i X_i})^{⊗⌊rn⌋}` (K.44). With
`ρ = Σ_k μ_k |k⟩⟨k|`, `J = {(k, l) : μ_k > μ_l} ≠ ∅` (i.e. `ρ ≠ I/d`), the `|J|`-mode reference state
`Φ^ρ = ⊗_{(k,l)∈J} φ_{β_kl}`, `β_kl = −ln(μ_l/μ_k)` (vacuum if `μ_l = 0`) (K.48),
`Φ^ρ_z = D(z)Φ^ρD(z)†` (K.47), (K.49) and `C_{(k,l),i} = i√(μ_k − μ_l) ⟨l|X_i|k⟩` (K.50): for
`ε ∈ [0, 1/12)` and `6ε < κ < 1/2` there are channels `T^{(r)}_n : T₁(H^{⊗⌊rn⌋}) → T₁(F)`,
`S^{(r)}_n : T₁(F) → T₁(H^{⊗⌊rn⌋})` with
`sup_{‖u‖ ≤ n^ε} ‖T^{(r)}_n(ρ^{(r)}_{u,n}) − Φ^ρ_{√r Cu}‖₁ = O(n^{−1/2+κ})` and
`sup_{‖u‖ ≤ n^ε} ‖ρ^{(r)}_{u,n} − S^{(r)}_n(Φ^ρ_{√r Cu})‖₁ = O(n^{−1/2+κ})` (K.52), for every
eigen-decomposition. -/
theorem theorem_K_8 {d : Type} [Fintype d] [DecidableEq d] {ι : Type*} [Fintype ι]
    (ρ : Matrix d d ℂ) (hρ : IsState ρ) (μ : d → ℝ)
    (e : OrthonormalBasis d ℂ (EuclideanSpace ℂ d)) (he : IsEigenDecomp ρ μ e)
    (hJ : ∃ k l, μ l < μ k)
    (X : ι → Matrix d d ℂ) (hX : ∀ i, (X i).IsHermitian) (r : ℝ) (hr : 0 < r)
    (ε κ : ℝ) (hε : ε ∈ Set.Ico (0 : ℝ) (1 / 12)) (hκ : 6 * ε < κ) (hκ' : κ < 1 / 2) :
    ∃ (T : ∀ n : ℕ, Matrix (Fin ⌊r * n⌋₊ → d) (Fin ⌊r * n⌋₊ → d) ℂ →
          Matrix (JMode μ → ℕ) (JMode μ → ℕ) ℂ)
      (S : ∀ n : ℕ, Matrix (JMode μ → ℕ) (JMode μ → ℕ) ℂ →
          Matrix (Fin ⌊r * n⌋₊ → d) (Fin ⌊r * n⌋₊ → d) ℂ),
      (∀ n, QAlgorithms.Papers.Independent.Dependency50.P33.IsTraceClassChannel (T n)) ∧ (∀ n, QAlgorithms.Papers.Independent.Dependency50.P33.IsTraceClassChannel (S n)) ∧
      ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ u : ι → ℝ, eNorm u ≤ (n : ℝ) ^ ε →
        QAlgorithms.Papers.Independent.Dependency50.P33.traceSize (T n (localModel ρ X u n ⌊r * n⌋₊) -
            PhiZ μ (((Real.sqrt r : ℂ) • qlanC μ e X) *ᵥ fun i => (u i : ℂ))) ≤
            ENNReal.ofReal (C * (n : ℝ) ^ (-(1 / 2 : ℝ) + κ)) ∧
        QAlgorithms.Papers.Independent.Dependency50.P33.traceSize (localModel ρ X u n ⌊r * n⌋₊ -
            S n (PhiZ μ (((Real.sqrt r : ℂ) • qlanC μ e X) *ᵥ fun i => (u i : ℂ)))) ≤
            ENNReal.ofReal (C * (n : ℝ) ^ (-(1 / 2 : ℝ) + κ)) := by sorry

end SymBreakQGT
