-- Prove2me | Theorems.hex_3e.hex_38.Thm_FullyConnectedAreaLaw_lemma_4
-- name    : FullyConnectedAreaLaw.lemma_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:29:38.724487+00:00
-- url     : https://prove2.me/theorems/3e383bb9-23ba-59d0-a5b6-60585a4f4733
-- title:
--   Lemma 4 — the unique ground state of a uniform H is permutation symmetric; dim Sym^n(ℂ^d) = C(n+d−1, d−1)
-- statement:
--   Let $H$ be a Hermitian operator on $(\mathbb C^d)^{\otimes n}$ with $n>d$ that is uniform ($[H,P_\pi]=0$ for all $\pi\in S_n$) and has a nondegenerate ground state $|\Omega\rangle$ (unit vector, $H\Omega=E_0\Omega$, $\langle\psi,(H-E_0)\psi\rangle\ge\Delta\|\psi\|^2$ for $\psi\perp\Omega$, $\Delta>0$). Then $P_\pi|\Omega\rangle=|\Omega\rangle$ for every $\pi\in S_n$, i.e. $|\Omega\rangle\in\mathrm{Sym}^n(\mathbb C^d)$, and $\dim\mathrm{Sym}^n(\mathbb C^d)=\binom{n+d-1}{d-1}$.
--
--   Differences from the source:
--   - generalization: H|Ω⟩ = 0 (Eq. (S.7)) → HΩ = E₀Ω for an arbitrary real E₀; reason: the statement is invariant under shifting H by a constant (absorbed into h_∅, which (S.5) does not constrain); E₀ = 0 is the paper's case
--   - generalization: the assumptions of Theorem 3 (k-local H with (S.5), constant gap) → H Hermitian and uniform with a nondegenerate ground state (any gap Δ > 0); reason: the proof uses only uniformity, Hermiticity and uniqueness of the ground state; every H of Theorem 3 is an instance
--   - encoding: unique (nondegenerate) ground state |Ω⟩ → unit vector Ω with HΩ = E₀Ω and the gap inequality on Ω^⊥ (IsGappedGroundState); reason: with Δ > 0 this is exactly nondegeneracy of the lowest eigenvalue together with the gap bound; no instance changes
-- source:
--   D. Kim and T. Kuwahara, Quantum complexity and generalized area law in fully connected models, arXiv:2411.02140v3, Lemma 4, SI p. 20 (PDF 31)

import Mathlib
import Definitions.hex_7c.hex_06.Def_FullyConnectedAreaLaw_Basic
import Definitions.hex_e6.hex_a0.Def_FullyConnectedAreaLaw_Model
import Definitions.hex_13.hex_f3.Def_FullyConnectedAreaLaw_Symmetric

set_option autoImplicit false

open scoped BigOperators Matrix

noncomputable section

namespace FullyConnectedAreaLaw

open Classical

/-- **Lemma 4** (symmetry sector of the unique ground state). arXiv:2411.02140v3, Lemma 4,
SI p. 20 (PDF 31).

Let `H` be a Hermitian operator on `(ℂ^d)^{⊗n}` with `n > d`, uniform (`[H, P_π] = 0` for all
`π ∈ S_n`), with a nondegenerate ground state `Ω` (energy `E₀`, gap at least `Δ > 0`). Then
`P_π Ω = Ω` for every `π` (`Ω ∈ Sym^n(ℂ^d)`), and `dim Sym^n(ℂ^d) = C(n + d − 1, d − 1)`. -/
theorem lemma_4 {n d : ℕ} (H : Op n d) (hH : H.IsHermitian) (hdn : d < n) (huni : IsUniform H)
    (Ω : Vec n d) (E0 Δ : ℝ) (hΔ : 0 < Δ) (hgs : IsGappedGroundState H Ω E0 Δ) :
    (∀ π : Equiv.Perm (Fin n), permOp π *ᵥ Ω = Ω) ∧
    Module.finrank ℂ (symSubspace n d) = Nat.choose (n + d - 1) (d - 1) := by sorry

end FullyConnectedAreaLaw
