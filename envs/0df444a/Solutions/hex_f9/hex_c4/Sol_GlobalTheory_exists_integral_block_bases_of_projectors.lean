-- Prove2me | solution 1 for GlobalTheory.exists_integral_block_bases_of_projectors
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:06:11.1329+00:00
-- url     : https://prove2.me/submissions/7eba0487-42b1-4a92-8240-9052cff7031c

import Mathlib
import Definitions.hex_2f.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentTriangularDecomposition
import Theorems.hex_f0.hex_5f.Thm_GlobalTheory_exists_integral_basis_fixed_vectors

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Matrix
namespace GlobalTheory
theorem _root_.solution :
    ∀ (F : Type) [Field F] (R : Subring F), IsPrincipalIdealRing R → (∀ x : F, ∃ d ∈ R, d ≠ 0 ∧ d * x ∈ R) →
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (N : ℕ) (e : ι → Matrix (Fin N) (Fin N) F),
    (∀ σ τ, e σ * e τ = if σ = τ then e τ else 0) → ∑ τ, e τ = 1 →
    ∃ (b : Fin N → ι) (U L : Matrix (Fin N) (Fin N) F), (∀ i j, U i j ∈ R ∧ L i j ∈ R) ∧
      (∀ s, (e (b s)).mulVec (fun i => U i s) = fun i => U i s) ∧
      ∀ r s, b r = b s → (L * U) r s = if r = s then 1 else 0 := by
  intro F _ R hR hd ι _ _ N e he hs
  classical
  choose n u l hu hl heu hlu hx using fun τ => exists_integral_basis_fixed_vectors F R hR hd N (e τ)
  have hule : ∀ τ, u τ * l τ * e τ = e τ := by
    intro τ
    ext i j
    have h1 : (e τ).mulVec (fun i => e τ i j) = fun i => e τ i j := by
      ext i
      have := congrFun (congrFun (he τ τ) i) j
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
    exact congrFun (hx τ _ h1) i
  let Q : Matrix (Fin N) (Σ τ, Fin (n τ)) F := fun i p => u p.1 i p.2
  let P : Matrix (Σ τ, Fin (n τ)) (Fin N) F := fun p j => (l p.1 * e p.1) p.2 j
  have hPQ : P * Q = 1 := by
    ext ⟨σ, k⟩ ⟨τ, k'⟩
    have h1 : (P * Q) ⟨σ, k⟩ ⟨τ, k'⟩ = (l σ * e σ * u τ) k k' := rfl
    rw [h1, ← heu τ, Matrix.mul_assoc, ← Matrix.mul_assoc (e σ), he]
    by_cases h : σ = τ
    · subst h
      simp [heu, hlu, Matrix.one_apply]
    · simp [h, Matrix.one_apply]
  have hQP : Q * P = 1 := by
    rw [← hs]
    ext i j
    rw [Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [← hule τ, Matrix.mul_assoc]
    rfl
  have hcard : Fintype.card (Σ τ, Fin (n τ)) = N := by
    have := (Matrix.toLin'OfInv hPQ hQP).finrank_eq
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at this
    omega
  let φ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun s => (φ s).1, fun i s => u (φ s).1 i (φ s).2, fun r j => l (φ r).1 (φ r).2 j,
    fun i j => ⟨hu _ _ _, hl _ _ _⟩, ?_, ?_⟩
  · intro s
    ext i
    exact congrFun (congrFun (heu (φ s).1) i) (φ s).2
  · intro r s hrs
    have hiff : r = s ↔ φ r = φ s := φ.injective.eq_iff.symm
    change (l (φ r).1 * u (φ s).1) (φ r).2 (φ s).2 = _
    simp only [hiff]
    dsimp only at hrs
    revert hrs
    generalize φ r = p
    generalize φ s = q
    obtain ⟨σ, k⟩ := p
    obtain ⟨τ, k'⟩ := q
    intro h
    dsimp only at h
    subst h
    simp [hlu, Matrix.one_apply]
end GlobalTheory
