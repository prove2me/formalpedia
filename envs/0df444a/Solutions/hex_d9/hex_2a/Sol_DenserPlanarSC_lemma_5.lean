-- Prove2me | solution 1 for DenserPlanarSC.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-16T03:05:29.736391+00:00
-- url     : https://prove2.me/submissions/f287fa4f-8d0e-4c09-af84-666136f76e96

import Mathlib
import Definitions.hex_37.hex_f2.Def_DenserPlanarSC_PhaseGradient
import Definitions.hex_12.hex_98.Def_DenserPlanarSC_MultiplexedRotation
import Theorems.hex_35.hex_ce.Thm_DenserPlanarSC_lemma_4

set_option autoImplicit false

noncomputable section

open Matrix
open DenserPlanarSC

private lemma phaseStep (b : ℕ) (hb : 0 < b)
    (A : Matrix (Fin (2^b) × Fin (2^b)) (Fin (2^b) × Fin (2^b)) ℂ)
    (hA : IsAdder b A) (x j : Fin (2^b)) :
    fourierState b j = Complex.exp (Complex.I * gradAngle b x) * fourierState b (j+x) := by
  obtain ⟨hs,hk⟩ := lemma_4 b hb A hA x
  have he := congrFun (hs.symm.trans hk) (x,j+x)
  have hphase : kickPhase b x = Complex.exp (Complex.I * gradAngle b x) := by
    unfold kickPhase gradAngle
    push_cast
    congr 1
    ring
  simpa [addrTimesF,hphase,Pi.smul_apply,smul_eq_mul] using he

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

private lemma addAction (b : ℕ)
    (A : Matrix (Fin (2^b) × Fin (2^b)) (Fin (2^b) × Fin (2^b)) ℂ)
    (hA : IsAdder b A) (u : Fin (2^b) × Fin (2^b) × Bool → ℂ)
    (x k : Fin (2^b)) (c : Bool) :
    (adderOnAFC b A *ᵥ u) (x,k,c) = u (x,k-x,c) := by
  have col (a j : Fin (2^b)) :
      A (x,k) (a,j) = if (x,k) = (a,j+a) then 1 else 0 := by
    have h := hA a j
    rw [Matrix.mulVec_single_one] at h
    simpa only [Matrix.col_apply, Pi.single_apply] using congrFun h (x,k)
  rw [Matrix.mulVec, dotProduct, Fintype.sum_eq_single (x,k-x,c)]
  · simp [adderOnAFC,col]
  · rintro ⟨a,j,t⟩ hn
    by_cases hc : c = t
    · subst t
      have h : (x,k) ≠ (a,j+a) := by
        intro he
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
        exact hn (by simp)
      simp only [adderOnAFC, Matrix.of_apply, if_true, col, if_neg h, zero_mul]
    · simp [adderOnAFC,hc]

private lemma rotate (b : ℕ) (v : Fin (2^b) × Bool → ℂ) (x : Fin (2^b)) (c : Bool) :
    (mrz (gradAngle b) *ᵥ v) (x,c) =
    (if c = false then Complex.exp (Complex.I * gradAngle b x)
      else Complex.exp (-(Complex.I * gradAngle b x))) * v (x,c) := by
  rw [Matrix.mulVec,dotProduct,Fintype.sum_eq_single (x,c)]
  · simp [mrz,rotZ]
  · rintro ⟨a,t⟩ hn
    by_cases h : x = a
    · subst a
      have ht : c ≠ t := fun e => hn (by rw [e])
      simp [mrz,rotZ,ht]
    · simp [mrz,h]

theorem solution (b : ℕ) (hb : 0 < b)
    (A : Matrix (Fin (2 ^ b) × Fin (2 ^ b)) (Fin (2 ^ b) × Fin (2 ^ b)) ℂ) (hA : IsAdder b A)
    (v : Fin (2 ^ b) × Bool → ℂ) :
    (cnotFan b * adderOnAFC b A * cnotFan b) *ᵥ withF b v =
      withF b (mrz (gradAngle b) *ᵥ v) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  funext ⟨x,k,c⟩
  rw [fanAction,addAction b A hA,fanAction]
  unfold withF
  rw [rotate]
  cases c
  · simp only [Bool.false_eq_true, if_false, if_true]
    rw [phaseStep b hb A hA x (k-x),sub_add_cancel]
    ring
  · simp only [if_true, Bool.true_eq_false,if_false,Fin.rev_sub,Fin.rev_rev]
    rw [Complex.exp_neg,phaseStep b hb A hA x k, mul_comm _ (v (x,true)), mul_assoc,
      inv_mul_cancel_left₀ (Complex.exp_ne_zero _)]
