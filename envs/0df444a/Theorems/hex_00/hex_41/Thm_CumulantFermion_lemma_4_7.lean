-- Prove2me | Theorems.hex_00.hex_41.Thm_CumulantFermion_lemma_4_7
-- name    : CumulantFermion.lemma_4_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:42:41.908952+00:00
-- url     : https://prove2.me/theorems/00417813-fe9c-57e5-ad07-cfb18e73dae1
-- title:
--   Lemma 4.7 — Hilbert-space embeddings of norm $\le1$ representing $g_{\tau-\tau'}(x,y)1_{\tau<\tau'}$ and $g_{\tau-\tau'}(x,y)1_{\tau\ge\tau'}$ as inner products, and the tensor clause
-- statement:
--   For every finite mode set $\Omega$, Hermitian $h$ and $\beta\ge0$ there are a complex Hilbert space $H$ and maps $\varphi_{<0},\varphi'_{<0},\varphi_{\ge0},\varphi'_{\ge0}:\Omega\times[0,\beta]\to H$, each of norm at most 1 everywhere, such that for all $(x,\tau),(y,\tau')$: $g_{\tau-\tau'}(x,y)1_{\tau<\tau'}=\langle\varphi_{<0}(x,\tau),\varphi'_{<0}(y,\tau')\rangle1_{\tau<\tau'}$ and $g_{\tau-\tau'}(x,y)1_{\tau\ge\tau'}=\langle\varphi_{\ge0}(x,\tau),\varphi'_{\ge0}(y,\tau')\rangle1_{\tau\ge\tau'}$; consequently, for every $s$ and unit vectors $u,u'\in S^{s-1}\subset\mathbb R^s$, $G_{<0}(x,\tau,u;y,\tau',u')=g_{\tau-\tau'}(x,y)1_{\tau<\tau'}\langle u,u'\rangle=\langle\varphi_{<0}(x,\tau)\otimes u,\varphi'_{<0}(y,\tau')\otimes u'\rangle1_{\tau<\tau'}$ and likewise $G_{\ge0}$ with $\varphi_{\ge0},\varphi'_{\ge0}$ and $1_{\tau\ge\tau'}$.
--
--   Differences from the source:
--   - generalization: Ω = Λ × {↑,↓} for a finite lattice Λ ⊂ ℤ^d, N = |Ω| → any finite mode type Ω, N = Fintype.card Ω; reason: the statement uses no lattice structure; Ω = Λ × {↑,↓} is the special case
--   - encoding: fermionic Fock space with CAR operators ψ_a, ψ_a† on Ω → the published Jordan–Wigner operators GaussTesting.annihilator on Fin N → Fin 2, the mode a placed at position Fintype.equivFin Ω a; reason: every ordering of the modes gives a unitarily equivalent CAR representation; traces, Gibbs expectations and Green's functions are unchanged
--   - encoding: H ⊗ S^{s−1} and φ ⊗ u → the ℓ²-sum PiLp 2 (Fin s → H) ≅ H ⊗ ℂ^s with (φ ⊗ u)_j = u_j φ (tensVec); reason: ⟪φ⊗u, φ′⊗u′⟫ = ⟨u,u′⟩⟪φ,φ′⟫, the only property used
--   - encoding: sup_{x ∈ X̃} ‖φ(x)‖ ≤ 1 → ∀ z ∈ Ω × [0,β], ‖φ z‖ ≤ 1; reason: same condition
-- source:
--   Chen, Rouzé, Chen, Jiang, Scalet, Zhan, Chan, Ying, Tong, Convergence of the Cumulant Expansion and Polynomial-Time Algorithm for Weakly Interacting Fermions, arXiv:2512.12010v2, Lemma 4.7, p. 45

import Definitions.hex_af.hex_3d.Def_CumulantFermion_Green
import Definitions.hex_bc.hex_e2.Def_CumulantFermion_DetBound

set_option autoImplicit false

noncomputable section

open Matrix

namespace CumulantFermion

/-- **Lemma 4.7.** There are a complex Hilbert space `H` and maps `φ_{<0}, φ'_{<0}, φ_{≥0}, φ'_{≥0}` from
`X̃ = Ω × [0, β]` to `H`, all of norm at most `1`, with
`g_{τ−τ'}(x, y) 1_{τ<τ'} = ⟨φ_{<0}(x, τ), φ'_{<0}(y, τ')⟩ 1_{τ<τ'}` and
`g_{τ−τ'}(x, y) 1_{τ≥τ'} = ⟨φ_{≥0}(x, τ), φ'_{≥0}(y, τ')⟩ 1_{τ≥τ'}`; consequently, for unit vectors
`u, u' ∈ S^{s−1}`, `G_{<0}(x,τ,u; y,τ',u') = ⟨φ_{<0}(x,τ) ⊗ u, φ'_{<0}(y,τ') ⊗ u'⟩ 1_{τ<τ'}` and
`G_{≥0}(x,τ,u; y,τ',u') = ⟨φ_{≥0}(x,τ) ⊗ u, φ'_{≥0}(y,τ') ⊗ u'⟩ 1_{τ≥τ'}`, where
`G_{<0} = g_{τ−τ'}(x,y) 1_{τ<τ'} ⟨u, u'⟩` and `G_{≥0} = g_{τ−τ'}(x,y) 1_{τ≥τ'} ⟨u, u'⟩`
(arXiv:2512.12010v2, Lemma 4.7, p. 45; p. 44). -/
theorem lemma_4_7 {Ω : Type} [Fintype Ω] [DecidableEq Ω] (h : Matrix Ω Ω ℂ) (hh : h.IsHermitian)
    (β : ℝ) (hβ : 0 ≤ β) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (φn φn' φp φp' : Ω × Set.Icc (0 : ℝ) β → H),
      (∀ z, ‖φn z‖ ≤ 1) ∧ (∀ z, ‖φn' z‖ ≤ 1) ∧ (∀ z, ‖φp z‖ ≤ 1) ∧ (∀ z, ‖φp' z‖ ≤ 1) ∧
      (∀ z z' : Ω × Set.Icc (0 : ℝ) β,
        green β h ((z.2 : ℝ) - z'.2) z.1 z'.1 * (if (z.2 : ℝ) < z'.2 then 1 else 0) =
          inner ℂ (φn z) (φn' z') * (if (z.2 : ℝ) < z'.2 then 1 else 0)) ∧
      (∀ z z' : Ω × Set.Icc (0 : ℝ) β,
        green β h ((z.2 : ℝ) - z'.2) z.1 z'.1 * (if (z'.2 : ℝ) ≤ z.2 then 1 else 0) =
          inner ℂ (φp z) (φp' z') * (if (z'.2 : ℝ) ≤ z.2 then 1 else 0)) ∧
      ∀ (s : ℕ) (z z' : Ω × Set.Icc (0 : ℝ) β) (u u' : EuclideanSpace ℝ (Fin s)),
        ‖u‖ = 1 → ‖u'‖ = 1 →
        green β h ((z.2 : ℝ) - z'.2) z.1 z'.1 * (if (z.2 : ℝ) < z'.2 then 1 else 0) *
              ((inner ℝ u u' : ℝ) : ℂ) =
            inner ℂ (tensVec (φn z) u) (tensVec (φn' z') u') *
              (if (z.2 : ℝ) < z'.2 then 1 else 0) ∧
          green β h ((z.2 : ℝ) - z'.2) z.1 z'.1 * (if (z'.2 : ℝ) ≤ z.2 then 1 else 0) *
              ((inner ℝ u u' : ℝ) : ℂ) =
            inner ℂ (tensVec (φp z) u) (tensVec (φp' z') u') *
              (if (z'.2 : ℝ) ≤ z.2 then 1 else 0) := by sorry

end CumulantFermion
