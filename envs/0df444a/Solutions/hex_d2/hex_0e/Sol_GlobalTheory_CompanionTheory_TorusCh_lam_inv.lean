-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TorusCh.lam_inv
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T08:59:29.064135+00:00
-- url     : https://prove2.me/submissions/cd0d447a-2836-4671-8bb1-9cb7b4c7c052

import Definitions.hex_33.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LogAbsBasicFacts
import Definitions.hex_46.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulEqOfRangeLe
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Mathlib
import Mathlib.Tactic
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
set_option maxHeartbeats 1000000

section
open NumberField IsDedekindDomain Matrix Polynomial
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TorusCh

section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem aux_fin (u : Ad E) (hu : IsUnit u) :
    (Function.support fun w : HeightOneSpectrum (𝓞 E) => Real.log ‖cW w u‖).Finite := by
  obtain ⟨v, rfl⟩ := hu
  have h1 : ∀ᶠ w : HeightOneSpectrum (𝓞 E) in Filter.cofinite, cW w (v : Ad E) ∈ w.adicCompletionIntegers E :=
    (v : Ad E).2.2
  have h2 : ∀ᶠ w : HeightOneSpectrum (𝓞 E) in Filter.cofinite, cW w ((v⁻¹ : (Ad E)ˣ) : Ad E) ∈ w.adicCompletionIntegers E :=
    ((v⁻¹ : (Ad E)ˣ) : Ad E).2.2
  refine (Filter.eventually_cofinite.mp (h1.and h2)).subset fun w hw => ?_
  intro ⟨a, b⟩
  apply hw
  have na : ‖cW w (v : Ad E)‖ ≤ 1 := Valued.toNormedField.norm_le_one_iff.mpr a
  have nb : ‖cW w ((v⁻¹ : (Ad E)ˣ) : Ad E)‖ ≤ 1 := Valued.toNormedField.norm_le_one_iff.mpr b
  have m : ‖cW w (v : Ad E)‖ * ‖cW w ((v⁻¹ : (Ad E)ˣ) : Ad E)‖ = 1 := by
    rw [← norm_mul, ← map_mul, Units.mul_inv, map_one, norm_one]
  have : ‖cW w (v : Ad E)‖ = 1 := by
    refine le_antisymm na ?_
    calc (1:ℝ) = _ := m.symm
      _ ≤ ‖cW w (v : Ad E)‖ * 1 := mul_le_mul_of_nonneg_left nb (norm_nonneg _)
      _ = _ := mul_one _
  show Real.log ‖cW w (v : Ad E)‖ = 0
  rw [this, Real.log_one]

theorem aux_logmul (u u' : Ad E) (hu : IsUnit u) (hu' : IsUnit u') : logAbs (u * u') = logAbs u + logAbs u' := by
  unfold PositivityTheory.Rg.BcB.logAbs
  have nv : ∀ (x : Ad E), IsUnit x → ∀ v : InfinitePlace E, ‖cV v x‖ ≠ 0 := fun x hx v =>
    norm_ne_zero_iff.mpr (hx.map (cV v)).ne_zero
  have nw : ∀ (x : Ad E), IsUnit x → ∀ w : HeightOneSpectrum (𝓞 E), ‖cW w x‖ ≠ 0 := fun x hx w =>
    norm_ne_zero_iff.mpr (hx.map (cW w)).ne_zero
  have e1 : ∀ v : InfinitePlace E, Real.log (‖cV v (u * u')‖ ^ 2) = Real.log (‖cV v u‖ ^ 2) + Real.log (‖cV v u'‖ ^ 2) := by
    intro v
    rw [map_mul, norm_mul, mul_pow, Real.log_mul (pow_ne_zero _ (nv u hu v)) (pow_ne_zero _ (nv u' hu' v))]
  have e2 : ∀ w : HeightOneSpectrum (𝓞 E), Real.log ‖cW w (u * u')‖ = Real.log ‖cW w u‖ + Real.log ‖cW w u'‖ := by
    intro w
    rw [map_mul, norm_mul, Real.log_mul (nw u hu w) (nw u' hu' w)]
  rw [Finset.sum_congr rfl (fun v _ => e1 v), finsum_congr e2, Finset.sum_add_distrib,
    finsum_add_distrib (aux_fin u hu) (aux_fin u' hu')]
  ring

theorem aux_logone : logAbs (1 : Ad E) = 0 := by
  have h := aux_logmul (E := E) 1 1 isUnit_one isUnit_one
  rw [mul_one] at h
  linarith

theorem aux_idem (e : Matrix (Fin n) (Fin n) E) (he : e * e = e) : rm e * rm e = rm e := by
  unfold GlobalTheory.CompanionTheory.TorusCh.rm
  rw [← Matrix.map_mul, he]

theorem aux_prod (P : Matrix (Fin n) (Fin n) (Ad E)) (hP : P * P = P) (A B : Matrix (Fin n) (Fin n) (Ad E))
    (hA : A * P = P * A) : (1 + P * (A - 1)) * (1 + P * (B - 1)) = 1 + P * (A * B - 1) := by
  have h1 : P * (A - 1) * (P * (B - 1)) = P * (A - 1) * (B - 1) := by
    have c : (A - 1) * P = P * (A - 1) := by rw [sub_mul, mul_sub, one_mul, mul_one, hA]
    rw [mul_assoc, ← mul_assoc (A - 1), c, mul_assoc P (A-1), ← mul_assoc P, ← mul_assoc P, hP, mul_assoc]
  rw [add_mul, one_mul, mul_add, mul_one, h1]
  noncomm_ring

theorem aux_chimul (e : Matrix (Fin n) (Fin n) E) (he : e * e = e) (t t' : GA E n)
    (ht : t.val * rm e = rm e * t.val) : chi e (t * t') = chi e t * chi e t' := by
  unfold GlobalTheory.CompanionTheory.TorusCh.chi
  rw [← Matrix.det_mul, aux_prod _ (aux_idem e he) _ _ ht, Units.val_mul]

theorem aux_chione (e : Matrix (Fin n) (Fin n) E) : chi e (1 : GA E n) = 1 := by
  unfold GlobalTheory.CompanionTheory.TorusCh.chi
  rw [Units.val_one, sub_self, mul_zero, add_zero, Matrix.det_one]

theorem aux_comm_inv (e : Matrix (Fin n) (Fin n) E) (t : GA E n) (ht : t.val * rm e = rm e * t.val) :
    (t⁻¹ : GA E n).val * rm e = rm e * (t⁻¹ : GA E n).val := by
  have h : Commute (t.val) (rm e) := ht
  exact h.units_inv_left

theorem aux_chiunit (e : Matrix (Fin n) (Fin n) E) (he : e * e = e) (t : GA E n)
    (ht : t.val * rm e = rm e * t.val) : IsUnit (chi e t) := by
  have h := aux_chimul e he t t⁻¹ ht
  rw [mul_inv_cancel, aux_chione] at h
  exact IsUnit.of_mul_eq_one _ h.symm

theorem aux_lammul (e : Matrix (Fin n) (Fin n) E) (he : e * e = e) (t t' : GA E n) (ht : t.val * rm e = rm e * t.val)
    (ht' : t'.val * rm e = rm e * t'.val) : lam e (t * t') = lam e t + lam e t' := by
  unfold GlobalTheory.CompanionTheory.TorusCh.lam
  rw [aux_chimul e he t t' ht, aux_logmul _ _ (aux_chiunit e he t ht) (aux_chiunit e he t' ht')]

theorem aux_lamone (e : Matrix (Fin n) (Fin n) E) : lam e (1 : GA E n) = 0 := by
  unfold GlobalTheory.CompanionTheory.TorusCh.lam
  rw [aux_chione, aux_logone]
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TorusCh
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
theorem _root_.solution (e : Matrix (Fin n) (Fin n) E) (he : e * e = e) (t : GA E n) (ht : t.val * rm e = rm e * t.val) :
    lam e t⁻¹ = - lam e t  := by
  have h := aux_lammul e he t t⁻¹ ht (aux_comm_inv e t ht)
  rw [mul_inv_cancel, aux_lamone] at h
  linarith

