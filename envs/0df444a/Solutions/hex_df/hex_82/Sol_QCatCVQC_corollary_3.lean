-- Prove2me | solution 1 for QCatCVQC.corollary_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:16:44.629648+00:00
-- url     : https://prove2.me/submissions/ea885955-3c9b-4d79-bcdc-a8f6872f9b3e

import Mathlib
import Definitions.hex_1d.hex_ad.Def_QCatCVQC_RealEnc_Defs
import Theorems.hex_85.hex_50.Thm_QCatCVQC_lemma_7

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

open QCatCVQC

/-- A left-multiplicative fold starting from `M` is the fold starting from `1`, times `M`. -/
private lemma foldl_mul_right {m : ℕ} {α : Type} (F : α → Matrix (Bits m) (Bits m) ℂ)
    (l : List α) (M : Matrix (Bits m) (Bits m) ℂ) :
    l.foldl (fun U g => F g * U) M = l.foldl (fun U g => F g * U) 1 * M := by
  induction l generalizing M with
  | nil => simp
  | cons g l ih =>
    simp only [List.foldl_cons]
    rw [ih (F g * M), ih (F g * 1), Matrix.mul_one, Matrix.mul_assoc]

/-- The compiled circuit of a concatenation is the product of the compiled circuits. -/
private lemma rcircMat_append {w m : ℕ} (h : w + 1 ≤ m) (l₁ l₂ : List (RGate w)) :
    rcircMat h (l₁ ++ l₂) = rcircMat h l₂ * rcircMat h l₁ := by
  unfold rcircMat
  rw [List.foldl_append, foldl_mul_right]

/-- The complex circuit of `g :: gs` is the circuit of `gs` after the gate `g`. -/
private lemma circMat_cons {w m : ℕ} (h : w ≤ m) (g : CGate w) (gs : List (CGate w)) :
    circMat h (g :: gs) = circMat h gs * g.mat h := by
  unfold circMat
  rw [List.foldl_cons, foldl_mul_right, Matrix.mul_one]

private lemma compileC_cons {w : ℕ} (g : CGate w) (gs : List (CGate w)) :
    compileC (g :: gs) = compileC [g] ++ compileC gs := by
  unfold compileC
  simp [List.flatMap_cons]

/-- Full-circuit simulation for an arbitrary work-register state `α`. -/
private lemma sim_general {w : ℕ} (gs : List (CGate w)) (hgs : ∀ g ∈ gs, g.Valid)
    (α : Bits w → ℂ) :
    rcircMat (le_refl (w + 1)) (compileC gs) *ᵥ withAnc α minusY =
      withAnc (circMat (le_refl w) gs *ᵥ α) minusY := by
  induction gs generalizing α with
  | nil =>
    simp [compileC, rcircMat, circMat]
  | cons g gs ih =>
    have hg : g.Valid := hgs g (List.mem_cons_self ..)
    have hgs' : ∀ g' ∈ gs, g'.Valid := fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg')
    rw [compileC_cons, rcircMat_append, ← Matrix.mulVec_mulVec, lemma_7 g hg α,
      ih hgs' (g.mat (le_refl w) *ᵥ α), circMat_cons, Matrix.mulVec_mulVec]

theorem solution (n k : ℕ) (gs : List (CGate (n + k))) (hgs : ∀ g ∈ gs, g.Valid) (ψ : Bits n → ℂ) :
    rcircMat (le_refl (n + k + 1)) (compileC gs) *ᵥ withAnc (padZeros n k ψ) minusY =
      withAnc (circMat (le_refl (n + k)) gs *ᵥ padZeros n k ψ) minusY :=
  sim_general gs hgs (padZeros n k ψ)
