-- Prove2me | solution 1 for PositivityTheory.AutomorphicGaloisHodgeTate.G8.occ1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T23:57:13.152939+00:00
-- url     : https://prove2.me/submissions/99218e07-3459-4b33-b175-36ccee2cd568

import Definitions.hex_cb.hex_17.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_GoodCoverEigenspaces_MemRangeOfSol
import Definitions.hex_32.hex_d6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_GoodCoverEigenspaces_CubeCechEquivalences_CoordsOfCommonEigenvector
import Theorems.hex_73.hex_6c.Thm_PositivityTheory_AutomorphicGaloisHodgeTate_G8_map_injective
import Theorems.hex_89.hex_ea.Thm_PositivityTheory_AutomorphicGaloisHodgeTate_G8_mem_range_of_sol


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix TensorProduct
open PositivityTheory PositivityTheory.AutomorphicGaloisHodgeTate PositivityTheory.AutomorphicGaloisHodgeTate.G8
variable {k C : Type*} [Field k] [Field C] [Algebra k C]
namespace PositivityTheory.AutomorphicGaloisHodgeTate.G8
theorem _root_.solution {Γ m n d J : Type*} [Fintype m] [Fintype n] [Fintype d] [DecidableEq m] [DecidableEq n]
    (a : Γ → C →+* C) (R : Γ → Matrix m m k) (Φ : Matrix m n C) (hΦi : Function.Injective Φ.mulVec) (w : Γ → n → C)
    (hΦ : ∀ σ, (R σ).map (algebraMap k C) * Φ.map (a σ) = Φ * diagonal (w σ))
    (TV : J → Matrix m m k) (TH : J → Matrix n n k)
    (hT : ∀ j, (TV j).map (algebraMap k C) * Φ = Φ * (TH j).map (algebraMap k C)) (θ : J → k)
    (y : n → k) (hy : y ≠ 0) (c : Γ → C) (hw : ∀ σ p, y p ≠ 0 → w σ p = c σ)
    (he : ∀ j, (TH j - θ j • (1 : Matrix n n k)) ^ 1 *ᵥ y = 0)
    (B : Matrix m d k) (hBi : Function.Injective B.mulVec)
    (hB : ∀ v : m → k, (∀ j, (TV j - θ j • (1 : Matrix m m k)) ^ 1 *ᵥ v = 0) → ∃ u, B *ᵥ u = v)
    (ρ : Γ → Matrix d d k) (hρ : ∀ σ, R σ * B = B * ρ σ) :
    ∃ z : d → C, z ≠ 0 ∧ ∀ σ, (∀ p, a σ (algebraMap k C (y p)) = algebraMap k C (y p)) →
      (∀ p q, a σ (algebraMap k C (B p q)) = algebraMap k C (B p q)) →
      (ρ σ).map (algebraMap k C) *ᵥ (fun q => a σ (z q)) = c σ • z := by
  classical
  have hN := he
  set i := algebraMap k C
  let yC : n → C := fun p => i (y p)
  have hpow : ∀ j r, ((TV j - θ j • (1 : Matrix m m k)) ^ r).map i * Φ = Φ * ((TH j - θ j • (1 : Matrix n n k)) ^ r).map i := by
    intro j r
    have h1 : (TV j - θ j • (1 : Matrix m m k)).map i * Φ = Φ * (TH j - θ j • (1 : Matrix n n k)).map i := by
      have e1 : (TV j - θ j • (1 : Matrix m m k)).map i = (TV j).map i - i (θ j) • (1 : Matrix m m C) := by
        ext p q; by_cases h : p = q <;> simp [h, one_apply]
      have e2 : (TH j - θ j • (1 : Matrix n n k)).map i = (TH j).map i - i (θ j) • (1 : Matrix n n C) := by
        ext p q; by_cases h : p = q <;> simp [h, one_apply]
      rw [e1, e2, Matrix.sub_mul, Matrix.mul_sub, hT, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
    induction r with
    | zero => simp [Matrix.map_one _ (map_zero i) (map_one i)]
    | succ r ih => rw [pow_succ, pow_succ, Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc, h1, ← Matrix.mul_assoc, ih, Matrix.mul_assoc]
  obtain ⟨z, hz⟩ := mem_range_of_sol (C := C) (fun j => (TV j - θ j • (1 : Matrix m m k)) ^ 1) B
    (fun v hv => hB v hv) (Φ *ᵥ yC) fun j => by
      rw [mulVec_mulVec, hpow, ← mulVec_mulVec]
      have : ((TH j - θ j • (1 : Matrix n n k)) ^ 1).map i *ᵥ yC = 0 := funext fun p => by
        have := congrArg i (congrFun (hN j) p)
        rw [RingHom.map_mulVec] at this
        exact this.trans (map_zero i)
      rw [this, mulVec_zero]
  refine ⟨z, fun h0 => hy (funext fun p => ?_), fun σ h1 h2 => map_injective (C := C) B hBi ?_⟩
  · have : yC = 0 := hΦi (by rw [← hz, h0, mulVec_zero, mulVec_zero])
    exact (map_eq_zero i).1 (congrFun this p)
  · have hBσ : (B.map i).map (a σ) = B.map i := by ext p q; exact h2 p q
    have hx : B.map i *ᵥ (fun q => a σ (z q)) = Φ.map (a σ) *ᵥ yC := funext fun p => by
      have e1 := (RingHom.map_mulVec (a σ) (B.map i) z p).symm
      have e2 := RingHom.map_mulVec (a σ) Φ yC p
      have e3 : (⇑(a σ) ∘ yC) = yC := funext h1
      rw [hBσ, hz, e2, e3] at e1
      exact e1
    change B.map i *ᵥ _ = B.map i *ᵥ _
    rw [mulVec_mulVec, ← Matrix.map_mul, ← hρ, Matrix.map_mul, ← mulVec_mulVec, hx, mulVec_mulVec, hΦ, ← mulVec_mulVec,
      mulVec_smul, hz, ← mulVec_smul]
    congr 1
    funext p
    rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    by_cases hp : y p = 0
    · simp [yC, hp]
    · rw [hw σ p hp]
end PositivityTheory.AutomorphicGaloisHodgeTate.G8
