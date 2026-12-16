-- Prove2me | solution 1 for DenserPlanarSC.lemma_6
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-16T03:24:25.834377+00:00
-- url     : https://prove2.me/submissions/3aed5348-617f-42b5-ab74-d102860652fa

import Mathlib
import Definitions.hex_37.hex_f2.Def_DenserPlanarSC_PhaseGradient
import Definitions.hex_12.hex_98.Def_DenserPlanarSC_MultiplexedRotation
import Theorems.hex_d9.hex_2a.Thm_DenserPlanarSC_lemma_5

set_option autoImplicit false

noncomputable section

open Matrix
open DenserPlanarSC

private abbrev Reg (b : ℕ) := Fin (2^b)
private abbrev Full (b : ℕ) := Reg b × Reg b × Bool × Bool

private def slice {b : ℕ} (c : Bool) (u : Full b → ℂ) :
    Reg b × Reg b × Bool → ℂ := fun p => u (p.1,p.2.1,c,p.2.2)

private lemma fanSlice (b : ℕ) (c : Bool) (u : Full b → ℂ) :
    slice c (cnotFanTgt b *ᵥ u) = cnotFan b *ᵥ slice c u := by
  funext ⟨x,k,t⟩
  cases c <;> simp [slice, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    cnotFanTgt, cnotFan]

private lemma onSlice (b : ℕ) (A : Matrix (Reg b × Reg b) (Reg b × Reg b) ℂ)
    (u : Full b → ℂ) :
    slice true (ctrlAdder b A *ᵥ u) = adderOnAFC b A *ᵥ slice true u := by
  funext ⟨x,k,t⟩
  simp [slice, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, 
    ctrlAdder, adderOnAFC]

private lemma offSlice (b : ℕ) (A : Matrix (Reg b × Reg b) (Reg b × Reg b) ℂ)
    (u : Full b → ℂ) :
    slice false (ctrlAdder b A *ᵥ u) = slice false u := by
  funext ⟨x,k,t⟩
  change (ctrlAdder b A *ᵥ u) (x,k,false,t) = u (x,k,false,t)
  rw [Matrix.mulVec, dotProduct, Fintype.sum_eq_single (x,k,false,t)]
  · simp [ctrlAdder]
  · rintro ⟨a,j,c,z⟩ hn
    by_cases h : (false,t) = (c,z)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      have he : (x,k) ≠ (a,j) := by
        intro e
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
        exact hn rfl
      simp only [ctrlAdder,Matrix.of_apply,if_true, Bool.false_eq_true,if_false,if_neg he,zero_mul]
    · simp only [ctrlAdder,Matrix.of_apply,if_neg h,zero_mul]

private lemma fanAction (b : ℕ) (u : Fin (2^b) × Fin (2^b) × Bool → ℂ)
    (x k : Fin (2^b)) (c : Bool) :
    (cnotFan b *ᵥ u) (x,k,c) = u (x,if c then k.rev else k,c) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_eq_single (x,if c then k.rev else k,c)]
  · cases c <;> simp [cnotFan]
  · rintro ⟨a,j,t⟩ hn
    have h : (x,k,c) ≠ (a,if t then j.rev else j,t) := by
      rintro h
      obtain ⟨rfl,hk,rfl⟩ := Prod.mk.inj h |>.imp_right Prod.mk.inj
      apply hn
      cases c <;> simp [hk]
    simp [cnotFan,h]

private lemma twice (b : ℕ) (u : Reg b × Reg b × Bool → ℂ) :
    cnotFan b *ᵥ (cnotFan b *ᵥ u) = u := by
  funext ⟨x,k,t⟩
  rw [fanAction,fanAction]
  cases t <;> simp

private def branch {b : ℕ} (c : Bool) (v : Reg b × Bool × Bool → ℂ) :
    Reg b × Bool → ℂ := fun p => v (p.1,c,p.2)

private lemma rotOn (b : ℕ) (v : Reg b × Bool × Bool → ℂ) :
    branch true (mcrz (gradAngle b) *ᵥ v) = mrz (gradAngle b) *ᵥ branch true v := by
  funext ⟨x,t⟩
  simp [branch,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,mcrz,mrz]

private lemma rotOff (b : ℕ) (v : Reg b × Bool × Bool → ℂ) :
    branch false (mcrz (gradAngle b) *ᵥ v) = branch false v := by
  funext ⟨x,t⟩
  change (mcrz (gradAngle b) *ᵥ v) (x,false,t) = v (x,false,t)
  rw [Matrix.mulVec,dotProduct,Fintype.sum_eq_single (x,false,t)]
  · simp [mcrz]
  · rintro ⟨a,c,z⟩ hn
    by_cases h : x = a ∧ false = c
    · obtain ⟨rfl,rfl⟩ := h
      have ht : t ≠ z := fun e => hn (by rw [e])
      simp [mcrz,ht]
    · simp only [mcrz, Matrix.of_apply, if_neg h, zero_mul]

private lemma resource (b : ℕ) (c : Bool) (v : Reg b × Bool × Bool → ℂ) :
    slice c (withF b v) = withF b (branch c v) := rfl

theorem solution (b : ℕ) (hb : 0 < b)
    (A : Matrix (Fin (2 ^ b) × Fin (2 ^ b)) (Fin (2 ^ b) × Fin (2 ^ b)) ℂ) (hA : IsAdder b A)
    (v : Fin (2 ^ b) × (Bool × Bool) → ℂ) :
    (cnotFanTgt b * ctrlAdder b A * cnotFanTgt b) *ᵥ withF b v =
      withF b (mcrz (gradAngle b) *ᵥ v) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  suffices h : ∀ c : Bool, slice c (cnotFanTgt b *ᵥ (ctrlAdder b A *ᵥ
      (cnotFanTgt b *ᵥ withF b v))) = slice c (withF b (mcrz (gradAngle b) *ᵥ v)) by
    funext ⟨x,k,c,t⟩
    exact congrFun (h c) (x,k,t)
  intro c
  cases c
  · rw [fanSlice, offSlice, fanSlice, twice, resource, resource, rotOff]
  · rw [fanSlice, onSlice, fanSlice, resource, resource, rotOn,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    simpa only [Matrix.mul_assoc] using lemma_5 b hb A hA (branch true v)
