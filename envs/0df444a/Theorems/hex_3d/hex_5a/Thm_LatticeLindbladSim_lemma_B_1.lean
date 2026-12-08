-- Prove2me | Theorems.hex_3d.hex_5a.Thm_LatticeLindbladSim_lemma_B_1
-- name    : LatticeLindbladSim.lemma_B_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:25:13.438537+00:00
-- url     : https://prove2.me/theorems/3d5a8ae8-a0b0-5061-8603-f6085582d372
-- title:
--   Lemma B.1 — Lieb–Robinson-type decay of the nested edge commutator evaluated on S_K
-- statement:
--   There are numerical constants $C_0,c_1,c_2,\xi_0>0$ (those of the quoted Lemma 3.5) such that for every $d$, every Lindbladian obeying Eqs. (1)–(2), every $K\ge1$, $\phi\in S_K$, $\tau\ge\tau'\ge0$, edges $e\ne f$ and edge set $B$: $|\mathrm{tr}([H_e(\tau'),U_B(\tau',\tau)H_f(\tau)U_B(\tau,\tau')]\phi)|\le C(K)\exp(\xi_0^{-1}(v(K)|\tau-\tau'|-d(e,f)))$ with $C(K)=2C_0(8K^2+12K+2)$, $v(K)=c_1+c_2K$ and $d(e,f)$ the distance of the site sets of $e$, $f$. The trace is the limit as $\eta\to0^+$ of the trace with the fields of $H_e(\tau')$, $H_f(\tau)$ smeared against symmetric boxes of width $2\eta$; the limit exists and obeys the bound.
--
--   Differences from the source:
--   - reading: the pointwise fields a_{α,e}(τ), a†_{α,e}(τ) inside H_e(τ) with the symmetric δ of Eq. (6) (Θ = ±1/2 at endpoints of a propagator window) → the fields smeared against the symmetric box (2η)⁻¹1_{[τ−η,τ+η]} (fieldH, annV, creV, characterized on exponential vectors) and the limit η → 0⁺, whose existence is part of the conclusion; reason: the pointwise expression has no meaning as an operator; the symmetric box is the symmetric δ-function of Eq. (6) (half of the box lies inside a window that ends at τ), and since the two fields belong to different edges no δ(0) arises; the trace tr(Xϕ) is computed in a Hilbert basis (trPair; absolutely summable for the finite-rank ϕ ∈ S_K)
--   - reading: C_0, c_1, c_2, ξ_0 'the numerical constants of Lemma 3.5' ([TYR24, Lemma 16], quoted) → ∃ C₀ c₁ c₂ ξ₀ > 0 before every other parameter (including d); reason: Lemma 3.5 is quoted and not planned; existential numerical constants are its content, and it is not assumed as a hypothesis
--   - encoding: d(e,f) → edgeDist x y = |x − y| − 1 for edges x ≠ y; reason: the minimum distance between the sites {x, x+1} and {y, y+1}
--   - encoding: vectorized operators |ϕ⟫ and super-operators on them → bounded operators on ℓ²(S; F) and maps between them (adOp, superExt, vacState); Ω_i linear system super-operators with RandomDimReduction.Channel.diamond (Ω_i) ≤ 1, σ_S with QAlgorithms.traceNorm σ_S ≤ 1; reason: vectorization is a notation for the same operators
--   - encoding: bosonic Fock spaces Fock(L²(ℝ)) per jump, vacuum, and U_A(t,s) = T exp(−i∫_s^t H_A(τ)dτ) with the symmetric δ of Eq. (6) → any Hilbert space F with exponential vectors e : L²(ℝ)^{fields} → F (⟨e f, e g⟩ = exp⟨f,g⟩, dense span; vacuum e 0) and any family U satisfying the weak Hudson–Parthasarathy QSDE dU = (−iH_A − ½ΣL†L)U dτ − iΣ(L dA† + L† dA)U on exponential vectors for s ≤ t, with U(t,s) = U(s,t)† for t < s (IsFockRealization, IsHPFamily); reason: the exponential vectors determine the Fock space up to unitary equivalence, the weak QSDE has a unique solution (linear integral equation for the matrix elements between total vectors) which exists by [HP84], and the symmetric-δ convention of Eq. (6) is exactly the Itô correction −½ΣL†L; so the quantification is over one object
--   - encoding: N qudits on sites 1..N, edges (x, x+1) → N = n + 1 sites Fin (n+1) (0-based), edges Fin n, edge x joining sites x and x + 1; reason: indexing only; N ≥ 1 is built in
--   - encoding: at most d⁴ − 1 jump operators per edge → exactly d⁴ − 1 jump operators per edge (LindbladData.L e : Fin (d⁴−1) → Op), unused ones zero; reason: zero jump operators contribute nothing to 𝓛 or to the dilation; every family of at most d⁴−1 jumps is padded
-- source:
--   arXiv:2609.36203v1, Lemma B.1, p. 32

import Mathlib
import Definitions.hex_d2.hex_f3.Def_RandomDimReduction_Channel_Diamond
import Definitions.hex_6a.hex_12.Def_LatticeLindbladSim_Model
import Definitions.hex_f0.hex_9c.Def_LatticeLindbladSim_Dilation

set_option autoImplicit false

open Filter Topology

namespace LatticeLindbladSim

/-- **Lemma B.1** (arXiv:2609.36203v1, p. 32). There are numerical constants `C₀, c₁, c₂, ξ₀ > 0` (those of
the quoted Lemma 3.5) such that for every Lindbladian obeying Eqs. (1)–(2), every `K ≥ 1`, `ϕ ∈ S_K`,
`τ ≥ τ' ≥ 0`, edges `e ≠ f` and edge set `B`,
`|tr([H_e(τ'), U_B(τ',τ)H_f(τ)U_B(τ,τ')] ϕ)| ≤ C(K) exp(ξ₀⁻¹(v(K)|τ − τ'| − d(e,f)))` with
`C(K) = 2C₀(8K² + 12K + 2)` and `v(K) = c₁ + c₂K`. Rigorous form: the trace is the limit as `η → 0⁺` of
the trace with the fields of `H_e(τ')`, `H_f(τ)` smeared against symmetric boxes of width `2η` (the
symmetric δ of Eq. (6)); the limit exists and obeys the bound. -/
theorem lemma_B_1 :
    ∃ C₀ c₁ c₂ ξ₀ : ℝ, 0 < C₀ ∧ 0 < c₁ ∧ 0 < c₂ ∧ 0 < ξ₀ ∧
      ∀ (d n : ℕ) (D : LindbladData n d), D.Admissible →
      ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
        (e : TestFn (Field n d) → F), IsFockRealization e →
      ∀ U : Finset (Fin n) → ℝ → ℝ → (JS (Sys (n + 1) d) F →L[ℂ] JS (Sys (n + 1) d) F),
        IsHPFamily D e U →
      ∀ (K : ℕ), 1 ≤ K → ∀ ϕ : JS (Sys (n + 1) d) F →L[ℂ] JS (Sys (n + 1) d) F, InSK e U K ϕ →
      ∀ (τ τ' : ℝ) (x y : Fin n) (B : Finset (Fin n)), 0 ≤ τ' → τ' ≤ τ → x ≠ y →
        ∃ z : ℂ,
          Tendsto (fun η => trPair (fun χ =>
              fieldH D e {x} τ' η (U B τ' τ (fieldH D e {y} τ η (U B τ τ' χ))) -
                U B τ' τ (fieldH D e {y} τ η (U B τ τ' (fieldH D e {x} τ' η χ)))) ϕ)
            (𝓝[>] 0) (𝓝 z) ∧
          ‖z‖ ≤ 2 * C₀ * (8 * (K : ℝ) ^ 2 + 12 * K + 2) *
            Real.exp (((c₁ + c₂ * K) * |τ - τ'| - edgeDist x y) / ξ₀) := by sorry

end LatticeLindbladSim
