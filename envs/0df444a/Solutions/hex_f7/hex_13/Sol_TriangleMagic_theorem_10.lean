-- Prove2me | solution 1 for TriangleMagic.theorem_10
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T01:48:01.864487+00:00
-- url     : https://prove2.me/submissions/a3c6730f-ab51-48f1-8fc6-f7a2a7b74f76

import Mathlib
import Definitions.hex_56.hex_be.Def_TriangleMagic_Basic

set_option autoImplicit false

open scoped Kronecker ComplexOrder

open QThermalClassical.Supplement

namespace T10aux

open QThermalClassical TriangleMagic Matrix

section tensor

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- Product vector `⊗_q v_q`. -/
def tensorVec (v : Q → Bool → ℂ) : (Q → Bool) → ℂ := fun x => ∏ q, v q (x q)

lemma tensorOp_mul (M N : Q → Matrix Bool Bool ℂ) :
    tensorOp M * tensorOp N = tensorOp (fun q => M q * N q) := by
  ext a b
  simp only [tensorOp, Matrix.mul_apply, Matrix.of_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.prod_mul_distrib]

lemma tensorOp_mulVec (M : Q → Matrix Bool Bool ℂ) (v : Q → Bool → ℂ) :
    tensorOp M *ᵥ tensorVec v = tensorVec (fun q => M q *ᵥ v q) := by
  ext a
  simp only [tensorOp, tensorVec, Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.prod_mul_distrib]

lemma tensorOp_one : tensorOp (fun _ : Q => (1 : Matrix Bool Bool ℂ)) = 1 := by
  ext a b
  simp only [tensorOp, Matrix.of_apply, Matrix.one_apply]
  by_cases h : a = b
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨q, hq⟩ : ∃ q, a q ≠ b q := by
      by_contra hc; push Not at hc; exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ q) (by simp [hq])

lemma tensorOp_trace (M : Q → Matrix Bool Bool ℂ) :
    (tensorOp M).trace = ∏ q, (M q).trace := by
  simp only [Matrix.trace, Matrix.diag, tensorOp, Matrix.of_apply]
  rw [Fintype.prod_sum]

lemma tensorOp_smul (c : Q → ℂ) (M : Q → Matrix Bool Bool ℂ) :
    tensorOp (fun q => c q • M q) = (∏ q, c q) • tensorOp M := by
  ext a b
  simp only [tensorOp, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]

lemma proj_tensorVec (v : Q → Bool → ℂ) :
    proj (tensorVec v) = tensorOp (fun q => proj (v q)) := by
  ext a b
  simp only [proj, tensorVec, tensorOp, Matrix.vecMulVec_apply, Matrix.of_apply, Pi.star_apply,
    star_prod, Finset.prod_mul_distrib]

lemma sum_tensorOp (f : Q → Bool → Matrix Bool Bool ℂ) :
    ∑ o : Q → Bool, tensorOp (fun q => f q (o q)) = tensorOp (fun q => ∑ b, f q b) := by
  ext a c
  simp only [tensorOp, Matrix.sum_apply, Matrix.of_apply]
  rw [Fintype.prod_sum]

lemma norm_tensorVec (v : Q → Bool → ℂ) :
    ∑ x, ‖tensorVec v x‖ ^ 2 = ∏ q, ∑ b, ‖v q b‖ ^ 2 := by
  simp only [tensorVec, norm_prod, ← Finset.prod_pow]
  rw [Fintype.prod_sum]

end tensor

section qubit

/-- `1/√2` as a complex number. -/
noncomputable def sq2 : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)

lemma sq2_mul : sq2 * sq2 = 1 / 2 := by
  unfold sq2
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  push_cast; ring

lemma sq2_sq : sq2 ^ 2 = 1 / 2 := by rw [sq, sq2_mul]

lemma sq2_norm : ‖sq2‖ ^ 2 = 1 / 2 := by
  unfold sq2
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

lemma star_sq2 : star sq2 = sq2 := by unfold sq2; rw [Complex.star_def, Complex.conj_ofReal]

/-- The measured Pauli at a site: `Z` for the identity letter. -/
def bb (b : Fin 4) : Fin 4 := if b = 0 then 3 else b

/-- Eigenvectors of the single-qubit Paulis (`o = false`: eigenvalue `+1`). -/
noncomputable def ev1 (b : Fin 4) (o : Bool) : Bool → ℂ := fun x =>
  if b = 1 then (if x then (if o then -sq2 else sq2) else sq2)
  else if b = 2 then (if x then (if o then -(Complex.I * sq2) else Complex.I * sq2) else sq2)
  else (if x = o then 1 else 0)

/-- The eigenvalue sign. -/
def sg (o : Bool) : ℂ := if o then -1 else 1

lemma eig1 (b : Fin 4) (o : Bool) : pauli1 (bb b) *ᵥ ev1 b o = sg o • ev1 b o := by
  ext x
  fin_cases b <;> cases o <;> cases x <;>
    simp [bb, pauli1, ev1, sg, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ,
      Matrix.mulVec, dotProduct, Fintype.sum_bool] <;> ring_nf <;> simp [Complex.I_sq]

lemma unit1 (b : Fin 4) (o : Bool) : ∑ x, ‖ev1 b o x‖ ^ 2 = 1 := by
  fin_cases b <;> cases o <;> simp [ev1, Fintype.sum_bool, sq2_norm] <;> norm_num

lemma compl1 (b : Fin 4) : ∑ o, proj (ev1 b o) = 1 := by
  ext x y
  fin_cases b <;> cases x <;> cases y <;>
    simp [proj, ev1, Fintype.sum_bool, Matrix.vecMulVec_apply, star_sq2, sq2_mul] <;>
    ring_nf <;> simp [sq2_mul, sq2_sq, Complex.I_sq] <;> ring_nf

lemma spec1 (b : Fin 4) : ∑ o, sg o • proj (ev1 b o) = pauli1 (bb b) := by
  ext x y
  fin_cases b <;> cases x <;> cases y <;>
    simp [proj, ev1, sg, bb, pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ,
      Fintype.sum_bool, Matrix.vecMulVec_apply, star_sq2, sq2_mul] <;>
    ring_nf <;> simp [sq2_mul, sq2_sq, Complex.I_sq] <;> ring_nf

lemma sq1 (a : Fin 4) : pauli1 a * pauli1 a = 1 := by
  ext x y
  fin_cases a <;> cases x <;> cases y <;>
    simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ, Matrix.mul_apply,
      Fintype.sum_bool]

lemma tr1 (a : Fin 4) : (pauli1 a).trace = if a = 0 then 2 else 0 := by
  fin_cases a <;>
    simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ, Matrix.trace,
      Fintype.sum_bool] <;> norm_num

lemma trmul1 (a a' : Fin 4) : (pauli1 a * pauli1 a').trace = if a = a' then 2 else 0 := by
  fin_cases a <;> fin_cases a' <;>
    simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ, Matrix.trace,
      Matrix.mul_apply, Fintype.sum_bool] <;> norm_num

lemma complP (i j k l : Bool) :
    ∑ a : Fin 4, pauli1 a i j * pauli1 a k l = if i = l ∧ j = k then 2 else 0 := by
  rw [Fin.sum_univ_four]
  cases i <;> cases j <;> cases k <;> cases l <;>
    simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ] <;> norm_num

lemma herm1 (a : Fin 4) : (pauli1 a)ᴴ = pauli1 a := by
  ext x y
  fin_cases a <;> cases x <;> cases y <;>
    simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ,
      Matrix.conjTranspose_apply]

lemma sg_sq (o : Bool) : sg o * sg o = 1 := by cases o <;> simp [sg]

lemma bb_ne (b : Fin 4) : bb b ≠ 0 := by fin_cases b <;> simp [bb]

lemma bb_of_ne (b : Fin 4) (hb : b ≠ 0) : bb b = b := by simp [bb, hb]

end qubit

section stab

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- The product eigenstate `⊗_q |e_{P_q, o_q}⟩`. -/
noncomputable def estate (P : Q → Fin 4) (o : Q → Bool) : (Q → Bool) → ℂ :=
  tensorVec (fun q => ev1 (P q) (o q))

/-- Site operators of the stabilizer element indexed by `T`. -/
noncomputable def siteOp (P : Q → Fin 4) (o : Q → Bool) (T : Finset Q) (q : Q) : Matrix Bool Bool ℂ :=
  if q ∈ T then sg (o q) • pauli1 (bb (P q)) else 1

/-- The stabilizer element indexed by `T ⊆ Q`. -/
noncomputable def gT (P : Q → Fin 4) (o : Q → Bool) (T : Finset Q) : Op Q :=
  tensorOp (siteOp P o T)

lemma site_sq (P : Q → Fin 4) (o : Q → Bool) (q : Q) :
    (sg (o q) • pauli1 (bb (P q))) * (sg (o q) • pauli1 (bb (P q))) = 1 := by
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq1, sg_sq, one_smul]

lemma gT_mul (P : Q → Fin 4) (o : Q → Bool) (T1 T2 : Finset Q) :
    gT P o T1 * gT P o T2 = gT P o (symmDiff T1 T2) := by
  unfold gT
  rw [tensorOp_mul]
  congr 1
  funext q
  simp only [siteOp, Finset.mem_symmDiff]
  by_cases h1 : q ∈ T1 <;> by_cases h2 : q ∈ T2
  · simp only [h1, h2, if_true, not_true_eq_false, and_false, false_and, or_self, if_false]
    exact site_sq P o q
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

lemma gT_empty (P : Q → Fin 4) (o : Q → Bool) : gT P o ∅ = 1 := by
  unfold gT
  have : siteOp P o ∅ = fun _ => (1 : Matrix Bool Bool ℂ) := by
    funext q; simp [siteOp]
  rw [this, tensorOp_one]

lemma gT_fix (P : Q → Fin 4) (o : Q → Bool) (T : Finset Q) :
    gT P o T *ᵥ estate P o = estate P o := by
  unfold gT estate
  rw [tensorOp_mulVec]
  congr 1
  funext q
  simp only [siteOp]
  split_ifs
  · rw [Matrix.smul_mulVec, eig1, smul_smul, sg_sq, one_smul]
  · rw [Matrix.one_mulVec]

lemma estate_unit (P : Q → Fin 4) (o : Q → Bool) : ∑ x, ‖estate P o x‖ ^ 2 = 1 := by
  unfold estate
  rw [norm_tensorVec]
  exact Finset.prod_eq_one (fun q _ => unit1 _ _)

lemma estate_ne (P : Q → Fin 4) (o : Q → Bool) : estate P o ≠ 0 := by
  intro h
  have := estate_unit P o
  rw [h] at this
  simp at this

lemma gT_pauli (P : Q → Fin 4) (o : Q → Bool) (T : Finset Q) : gT P o T ∈ pauliGroup Q := by
  set c : Q → ℂ := fun q => if q ∈ T then sg (o q) else 1 with hc
  set w : Q → Fin 4 := fun q => if q ∈ T then bb (P q) else 0 with hw
  have hsite : siteOp P o T = fun q => c q • pauli1 (w q) := by
    funext q; simp only [siteOp, hc, hw]; split_ifs <;> simp [pauli1]
  have hg : gT P o T = (∏ q, c q) • pauliOp w := by
    unfold gT pauliOp; rw [hsite, tensorOp_smul]
  have hc1 : ∀ q, c q * c q = 1 := by
    intro q; simp only [hc]; split_ifs <;> simp [sg_sq]
  have hprod : (∏ q, c q) * (∏ q, c q) = 1 := by
    rw [← Finset.prod_mul_distrib]; simp [hc1]
  rcases mul_self_eq_one_iff.mp hprod with h | h
  · exact ⟨0, w, by rw [hg, h]; simp⟩
  · exact ⟨2, w, by rw [hg, h]; simp [pow_two, Complex.I_mul_I]⟩

lemma gT_trace (P : Q → Fin 4) (o : Q → Bool) (T : Finset Q) (hT : T.Nonempty) :
    (gT P o T).trace = 0 := by
  obtain ⟨q, hq⟩ := hT
  unfold gT
  rw [tensorOp_trace]
  refine Finset.prod_eq_zero (Finset.mem_univ q) ?_
  simp only [siteOp, if_pos hq, Matrix.trace_smul, tr1, if_neg (bb_ne (P q)), smul_zero]

lemma gT_inj (P : Q → Fin 4) (o : Q → Bool) : Function.Injective (gT P o) := by
  intro T1 T2 h
  have h1 : gT P o (symmDiff T1 T2) = 1 := by
    rw [← gT_mul, ← h, gT_mul, symmDiff_self]
    exact gT_empty P o
  by_contra hne
  have hT : (symmDiff T1 T2).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    exact hne (symmDiff_eq_bot.mp he)
  have htr := gT_trace P o _ hT
  rw [h1, Matrix.trace_one] at htr
  have : (Fintype.card (Q → Bool) : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := Q → Bool)).ne'
  exact this htr

lemma estate_stab (P : Q → Fin 4) (o : Q → Bool) : IsStabilizerState (estate P o) := by
  refine ⟨estate_unit P o, Set.range (gT P o), ?_, ⟨∅, gT_empty P o⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨T, rfl⟩; exact gT_pauli P o T
  · rintro _ ⟨T1, rfl⟩ _ ⟨T2, rfl⟩; exact ⟨symmDiff T1 T2, (gT_mul P o T1 T2).symm⟩
  · rintro _ ⟨T1, rfl⟩ _ ⟨T2, rfl⟩
    show gT P o T1 * gT P o T2 = gT P o T2 * gT P o T1
    rw [gT_mul, gT_mul, symmDiff_comm]
  · rintro ⟨T, hT⟩
    have hfix := gT_fix P o T
    rw [hT, Matrix.neg_mulVec, Matrix.one_mulVec] at hfix
    apply estate_ne P o
    have h2 : (2 : ℂ) • estate P o = 0 := by
      rw [two_smul]; nth_rewrite 1 [← hfix]; rw [neg_add_cancel]
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  · rw [Set.ncard_range_of_injective (gT_inj P o), Nat.card_eq_fintype_card, Fintype.card_finset]
  · rintro _ ⟨T, rfl⟩; exact gT_fix P o T

/-- The eigenvalue of `pauliOp P` on `estate P o`. -/
def lamR (P : Q → Fin 4) (o : Q → Bool) : ℝ :=
  ∏ q, (if P q = 0 then 1 else (if o q then -1 else 1))

lemma lamR_pm (P : Q → Fin 4) (o : Q → Bool) : lamR P o = 1 ∨ lamR P o = -1 := by
  have h : lamR P o * lamR P o = 1 := by
    unfold lamR; rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun q _ => ?_
    split_ifs <;> norm_num
  exact mul_self_eq_one_iff.mp h

lemma sum_proj (P : Q → Fin 4) : ∑ o, proj (estate P o) = 1 := by
  unfold estate
  simp only [proj_tensorVec]
  rw [sum_tensorOp (fun q b => proj (ev1 (P q) b))]
  have : (fun q => ∑ b, proj (ev1 (P q) b)) = fun _ => (1 : Matrix Bool Bool ℂ) := by
    funext q; exact compl1 _
  rw [this, tensorOp_one]

lemma sum_lam_proj (P : Q → Fin 4) :
    ∑ o, ((lamR P o : ℝ) : ℂ) • proj (estate P o) = pauliOp P := by
  unfold estate
  have h1 : ∀ o : Q → Bool, ((lamR P o : ℝ) : ℂ) • proj (tensorVec fun q => ev1 (P q) (o q)) =
      tensorOp (fun q => (if P q = 0 then (1 : ℂ) else sg (o q)) • proj (ev1 (P q) (o q))) := by
    intro o
    rw [tensorOp_smul, proj_tensorVec]
    congr 1
    unfold lamR
    push_cast
    refine Finset.prod_congr rfl fun q _ => ?_
    simp only [sg]; split_ifs <;> simp
  simp only [h1]
  rw [sum_tensorOp (fun q b => (if P q = 0 then (1 : ℂ) else sg b) • proj (ev1 (P q) b))]
  unfold pauliOp
  congr 1
  funext q
  by_cases hq : P q = 0
  · simp only [hq, if_true, one_smul]; rw [compl1]; simp [pauli1]
  · simp only [hq, if_false]; rw [spec1, bb_of_ne _ hq]

lemma sum_lam (P : Q → Fin 4) (hP : P ≠ 0) : ∑ o, lamR P o = 0 := by
  obtain ⟨q0, hq0⟩ : ∃ q, P q ≠ 0 := by
    by_contra h; push Not at h; exact hP (funext h)
  unfold lamR
  rw [← Fintype.prod_sum (fun (q : Q) (b : Bool) => if P q = 0 then (1 : ℝ) else if b then -1 else 1)]
  refine Finset.prod_eq_zero (Finset.mem_univ q0) ?_
  simp [hq0, Fintype.sum_bool]

lemma card_conf : (Fintype.card (Q → Bool) : ℝ) ≠ 0 := by
  exact_mod_cast (Fintype.card_pos (α := Q → Bool)).ne'

lemma proj_mem (P : Q → Fin 4) (o : Q → Bool) :
    proj (estate P o) ∈ (STAB : Set (Op Q)) :=
  subset_convexHull ℝ _ ⟨estate P o, estate_stab P o, rfl⟩

/-- `(I ± P)/d ∈ STAB` for a non-identity Pauli word. -/
lemma halfspace_mem (P : Q → Fin 4) (hP : P ≠ 0) (τ : ℝ) (hτ : τ = 1 ∨ τ = -1) :
    (((Fintype.card (Q → Bool) : ℝ)⁻¹ : ℝ) : ℂ) • (1 + (τ : ℂ) • pauliOp P) ∈ (STAB : Set (Op Q)) := by
  set d : ℝ := (Fintype.card (Q → Bool) : ℝ) with hd
  have hd0 : d ≠ 0 := card_conf
  have hdpos : 0 < d := by rw [hd]; exact_mod_cast Fintype.card_pos
  set w : (Q → Bool) → ℝ := fun o => (1 + τ * lamR P o) / d with hw
  have h2 : ∀ o, w o • proj (estate P o) = ((d⁻¹ : ℝ) : ℂ) • (proj (estate P o) +
      (τ : ℂ) • (((lamR P o : ℝ) : ℂ) • proj (estate P o))) := by
    intro o
    have e1 : proj (estate P o) + (τ : ℂ) • (((lamR P o : ℝ) : ℂ) • proj (estate P o)) =
        (1 + (τ : ℂ) * ((lamR P o : ℝ) : ℂ)) • proj (estate P o) := by
      rw [add_smul, one_smul, smul_smul]
    rw [e1, smul_smul, ← Complex.coe_smul]
    congr 1
    simp only [hw]
    push_cast
    field_simp
  have hrepr : ((d⁻¹ : ℝ) : ℂ) • (1 + (τ : ℂ) • pauliOp P) = ∑ o, w o • proj (estate P o) := by
    rw [Finset.sum_congr rfl fun o _ => h2 o, ← Finset.smul_sum, Finset.sum_add_distrib,
      ← Finset.smul_sum, sum_proj, sum_lam_proj]
  rw [hrepr]
  refine (convex_convexHull ℝ _).sum_mem (fun o _ => ?_) ?_ (fun o _ => proj_mem P o)
  · simp only [hw]
    apply div_nonneg _ hdpos.le
    rcases hτ with h | h <;> rcases lamR_pm P o with h' | h' <;> rw [h, h'] <;> norm_num
  · simp only [hw]
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, sum_lam P hP]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, mul_zero, add_zero]
    rw [hd]; exact div_self hd0

lemma mixed_mem : (((Fintype.card (Q → Bool) : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Op Q) ∈ (STAB : Set (Op Q)) := by
  set d : ℝ := (Fintype.card (Q → Bool) : ℝ) with hd
  have hd0 : d ≠ 0 := card_conf
  have hdpos : 0 < d := by rw [hd]; exact_mod_cast Fintype.card_pos
  have hrepr : ((d⁻¹ : ℝ) : ℂ) • (1 : Op Q) = ∑ o, (d⁻¹ : ℝ) • proj (estate (0 : Q → Fin 4) o) := by
    rw [← Finset.smul_sum, sum_proj, Complex.coe_smul]
  rw [hrepr]
  refine (convex_convexHull ℝ _).sum_mem (fun o _ => inv_nonneg.mpr hdpos.le) ?_
    (fun o _ => proj_mem 0 o)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hd]; exact mul_inv_cancel₀ hd0

end stab

section expand

variable {Q : Type} [Fintype Q] [DecidableEq Q]

lemma pauliOp_apply (P : Q → Fin 4) (x y : Q → Bool) :
    pauliOp P x y = ∏ q, pauli1 (P q) (x q) (y q) := rfl

lemma pauliOp_zero : pauliOp (0 : Q → Fin 4) = 1 := by
  unfold pauliOp
  have : (fun q : Q => pauli1 ((0 : Q → Fin 4) q)) = fun _ => (1 : Matrix Bool Bool ℂ) := by
    funext q; simp [pauli1]
  rw [this, tensorOp_one]

lemma pauli_complete (x y a b : Q → Bool) :
    ∑ P : Q → Fin 4, pauliOp P x y * pauliOp P a b =
      if x = b ∧ y = a then (Fintype.card (Q → Bool) : ℂ) else 0 := by
  simp only [pauliOp_apply, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (q : Q) (s : Fin 4) => pauli1 s (x q) (y q) * pauli1 s (a q) (b q))]
  simp only [complP]
  by_cases h : x = b ∧ y = a
  · obtain ⟨rfl, rfl⟩ := h
    simp only [and_self, if_true, Finset.prod_const, Finset.card_univ]
    rw [Fintype.card_fun, Fintype.card_bool]; push_cast; ring
  · rw [if_neg h]
    have : ∃ q, ¬ (x q = b q ∧ y q = a q) := by
      by_contra hc; push Not at hc
      exact h ⟨funext fun q => (hc q).1, funext fun q => (hc q).2⟩
    obtain ⟨q, hq⟩ := this
    exact Finset.prod_eq_zero (Finset.mem_univ q) (if_neg hq)

lemma pauli_expand (M : Op Q) :
    M = ∑ P : Q → Fin 4, (((Fintype.card (Q → Bool) : ℂ))⁻¹ * (pauliOp P * M).trace) • pauliOp P := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag,
    Matrix.mul_apply]
  have hd : (Fintype.card (Q → Bool) : ℂ) ≠ 0 := by exact_mod_cast (Fintype.card_pos).ne'
  have e : ∀ P : Q → Fin 4, (Fintype.card (Q → Bool) : ℂ)⁻¹ * (∑ x, ∑ y, pauliOp P x y * M y x) *
      pauliOp P a b = (Fintype.card (Q → Bool) : ℂ)⁻¹ *
        ∑ x, ∑ y, M y x * (pauliOp P x y * pauliOp P a b) := by
    intro P
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  simp only [e]
  rw [← Finset.mul_sum]
  have h3 : ∑ P : Q → Fin 4, ∑ x, ∑ y, M y x * (pauliOp P x y * pauliOp P a b) =
      ∑ x, ∑ y, M y x * ∑ P : Q → Fin 4, (pauliOp P x y * pauliOp P a b) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
  rw [h3]
  simp only [pauli_complete]
  rw [Finset.sum_eq_single b]
  · rw [Finset.sum_eq_single a]
    · simp only [and_self, if_true]; field_simp
    · intro y _ hy; simp [hy]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro x _ hx
    refine Finset.sum_eq_zero fun y _ => ?_
    simp [hx]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma trace_pauli_mul (P P' : Q → Fin 4) :
    (pauliOp P * pauliOp P').trace = if P = P' then (Fintype.card (Q → Bool) : ℂ) else 0 := by
  unfold pauliOp
  rw [tensorOp_mul, tensorOp_trace]
  simp only [trmul1]
  by_cases h : P = P'
  · subst h
    simp only [if_true, Finset.prod_const, Finset.card_univ]
    rw [Fintype.card_fun, Fintype.card_bool]; push_cast; ring
  · rw [if_neg h]
    have : ∃ q, P q ≠ P' q := by
      by_contra hc; push Not at hc; exact h (funext hc)
    obtain ⟨q, hq⟩ := this
    exact Finset.prod_eq_zero (Finset.mem_univ q) (if_neg hq)

lemma pauli_herm (P : Q → Fin 4) : (pauliOp P)ᴴ = pauliOp P := by
  ext a b
  simp only [Matrix.conjTranspose_apply, pauliOp_apply, star_prod]
  refine Finset.prod_congr rfl fun q _ => ?_
  have := congrFun (congrFun (herm1 (P q)) (a q)) (b q)
  rw [Matrix.conjTranspose_apply] at this
  exact this

lemma coef_real (ρ : Op Q) (hρ : ρ.IsHermitian) (P : Q → Fin 4) :
    (((pauliOp P * ρ).trace.re : ℝ) : ℂ) = (pauliOp P * ρ).trace := by
  have h : star ((pauliOp P * ρ).trace) = (pauliOp P * ρ).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hρ.eq, pauli_herm,
      Matrix.trace_mul_comm]
  apply Complex.ext
  · simp
  · simp only [Complex.ofReal_im]
    have h2 := congrArg Complex.im h
    rw [Complex.star_def, Complex.conj_im] at h2
    linarith

/-- Pauli expansion of a Hermitian matrix with real coefficients `c_P = Tr(Pρ)`. -/
lemma herm_expand (ρ : Op Q) (hρ : ρ.IsHermitian) :
    ρ = ∑ P : Q → Fin 4, (((Fintype.card (Q → Bool) : ℝ)⁻¹ * (pauliOp P * ρ).trace.re : ℝ) : ℂ) •
      pauliOp P := by
  conv_lhs => rw [pauli_expand ρ]
  refine Finset.sum_congr rfl fun P _ => ?_
  congr 1
  push_cast
  rw [coef_real ρ hρ P]

lemma purity_expand (ρ : Op Q) (hρ : ρ.IsHermitian) :
    purity ρ = (Fintype.card (Q → Bool) : ℝ)⁻¹ * ∑ P : Q → Fin 4, ((pauliOp P * ρ).trace.re) ^ 2 := by
  unfold purity ovl
  have h := herm_expand ρ hρ
  have e : (ρ * ρ).trace = ∑ P : Q → Fin 4,
      (((Fintype.card (Q → Bool) : ℝ)⁻¹ * (pauliOp P * ρ).trace.re : ℝ) : ℂ) * (pauliOp P * ρ).trace := by
    have hh : ρ * ρ = (∑ P : Q → Fin 4,
        (((Fintype.card (Q → Bool) : ℝ)⁻¹ * (pauliOp P * ρ).trace.re : ℝ) : ℂ) • pauliOp P) * ρ := by
      rw [← h]
    rw [hh, Finset.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  rw [e, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [Complex.re_ofReal_mul]
  ring

end expand

section decomp

variable {Q : Type} [Fintype Q] [DecidableEq Q]

lemma decomp (ρ : Op Q) (hρ : ρ.IsHermitian) (htr : ρ.trace = 1)
    (hs : ∑ P ∈ (Finset.univ : Finset (Q → Fin 4)).erase 0, |(pauliOp P * ρ).trace.re| ≤ 1) :
    ρ ∈ (STAB : Set (Op Q)) := by
  set d : ℝ := (Fintype.card (Q → Bool) : ℝ) with hd
  set c : (Q → Fin 4) → ℝ := fun P => (pauliOp P * ρ).trace.re with hc
  set s : ℝ := ∑ P ∈ (Finset.univ : Finset (Q → Fin 4)).erase 0, |c P| with hsdef
  set τ : (Q → Fin 4) → ℝ := fun P => if 0 ≤ c P then 1 else -1 with hτ
  have hc0 : c 0 = 1 := by
    simp only [hc, pauliOp_zero, Matrix.one_mul, htr, Complex.one_re]
  have hτc : ∀ P, |c P| * τ P = c P := by
    intro P; simp only [hτ]; split_ifs with h
    · rw [abs_of_nonneg h, mul_one]
    · push Not at h; rw [abs_of_neg h]; ring
  have hτpm : ∀ P, τ P = 1 ∨ τ P = -1 := by
    intro P; simp only [hτ]; split_ifs <;> simp
  set w : Option (Q → Fin 4) → ℝ := fun i => i.elim (1 - s) (fun P => if P = 0 then 0 else |c P|)
    with hw
  set z : Option (Q → Fin 4) → Op Q := fun i => i.elim (((d⁻¹ : ℝ) : ℂ) • 1)
    (fun P => if P = 0 then ((d⁻¹ : ℝ) : ℂ) • 1 else ((d⁻¹ : ℝ) : ℂ) • (1 + ((τ P : ℝ) : ℂ) • pauliOp P))
    with hz
  have hsum_ite : ∑ P : Q → Fin 4, (if P = 0 then (0 : ℝ) else |c P|) = s := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Q → Fin 4)), if_pos rfl, zero_add, hsdef]
    refine Finset.sum_congr rfl fun P hP => ?_
    rw [if_neg (Finset.ne_of_mem_erase hP)]
  have hrepr : ρ = ∑ i, w i • z i := by
    rw [Fintype.sum_option]
    have hterm : ∀ P : Q → Fin 4, w (some P) • z (some P) =
        (((if P = 0 then 0 else |c P| * d⁻¹ : ℝ)) : ℂ) • (1 : Op Q) +
          (((if P = 0 then 0 else d⁻¹ * c P : ℝ)) : ℂ) • pauliOp P := by
      intro P
      simp only [hw, hz, Option.elim]
      by_cases hP : P = 0
      · simp [hP]
      · simp only [if_neg hP]
        rw [← Complex.coe_smul]
        simp only [smul_add, smul_smul]
        congr 2
        · push_cast; ring
        · have e := hτc P
          calc _ = (((d⁻¹ * (|c P| * τ P)) : ℝ) : ℂ) := by push_cast; ring
            _ = _ := by rw [e]
    simp only [hterm, Finset.sum_add_distrib, ← Finset.sum_smul]
    have eρ : ρ = ((d⁻¹ : ℝ) : ℂ) • (1 : Op Q) + ∑ P ∈ (Finset.univ : Finset (Q → Fin 4)).erase 0,
        ((d⁻¹ * c P : ℝ) : ℂ) • pauliOp P := by
      conv_lhs => rw [herm_expand ρ hρ]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Q → Fin 4))]
      congr 1
      have : (pauliOp (0 : Q → Fin 4) * ρ).trace.re = 1 := hc0
      rw [this, mul_one, pauliOp_zero]
    have eS : ∑ P : Q → Fin 4, (((if P = 0 then 0 else d⁻¹ * c P : ℝ)) : ℂ) • pauliOp P =
        ∑ P ∈ (Finset.univ : Finset (Q → Fin 4)).erase 0, ((d⁻¹ * c P : ℝ) : ℂ) • pauliOp P := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Q → Fin 4)), if_pos rfl,
        Complex.ofReal_zero, zero_smul, zero_add]
      refine Finset.sum_congr rfl fun P hP => ?_
      rw [if_neg (Finset.ne_of_mem_erase hP)]
    have h3 : ∑ P : Q → Fin 4, ((((if P = 0 then 0 else |c P| * d⁻¹ : ℝ)) : ℂ)) = ((s * d⁻¹ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_sum, ← hsum_ite, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun P _ => ?_
      split_ifs <;> simp
    rw [eS, h3]
    conv_lhs => rw [eρ]
    simp only [hw, hz, Option.elim]
    rw [← Complex.coe_smul, smul_smul, ← add_assoc, ← add_smul]
    congr 2
    push_cast; ring
  rw [hrepr]
  refine (convex_convexHull ℝ _).sum_mem (fun i _ => ?_) ?_ (fun i _ => ?_)
  · cases i with
    | none => simp only [hw, Option.elim]; linarith
    | some P => simp only [hw, Option.elim]; split_ifs <;> simp
  · rw [Fintype.sum_option]
    simp only [hw, Option.elim]
    rw [hsum_ite]; ring
  · cases i with
    | none => exact mixed_mem
    | some P =>
      simp only [hz, Option.elim]
      split_ifs with hP
      · exact mixed_mem
      · exact halfspace_mem P hP (τ P) (hτpm P)

end decomp

end T10aux

open T10aux in
/-- **Theorem 10** (arXiv:2512.16777v2, p. 13). An `n`-qubit state (`d = 2ⁿ`) with purity lower than
`1/(d − 1/d)` is a mixture of stabilizer states. -/
theorem solution (n : ℕ) (hn : 1 ≤ n) (ρ : TriangleMagic.Mat n) (hρ : TriangleMagic.IsDensity ρ)
    (hp : TriangleMagic.purity ρ < 1 / ((2 : ℝ) ^ n - 1 / (2 : ℝ) ^ n)) :
    ρ ∈ (STAB : Set (TriangleMagic.Mat n)) := by
  have herm : ρ.IsHermitian := hρ.1.1
  have htr : ρ.trace = 1 := hρ.2
  apply decomp ρ herm htr
  set c : (Fin n → Fin 4) → ℝ := fun P => (QThermalClassical.pauliOp P * ρ).trace.re with hc
  set D : ℝ := (2 : ℝ) ^ n with hD
  have hD2 : 2 ≤ D := by
    rw [hD]
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
  have hcard : (Fintype.card (Fin n → Bool) : ℝ) = D := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, hD]; push_cast; ring
  have hc0 : c 0 = 1 := by
    simp only [hc, pauliOp_zero, Matrix.one_mul, htr, Complex.one_re]
  have hpur := purity_expand ρ herm
  rw [hcard] at hpur
  set Sx : ℝ := ∑ P ∈ (Finset.univ : Finset (Fin n → Fin 4)).erase 0, c P ^ 2 with hSx
  have hsplit : ∑ P : Fin n → Fin 4, c P ^ 2 = 1 + Sx := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin n → Fin 4)), hc0, one_pow]
  have hpur' : TriangleMagic.purity ρ = D⁻¹ * (1 + Sx) := by
    rw [hpur, ← hsplit]
  rw [hpur'] at hp
  have hDsq : 0 < D ^ 2 - 1 := by nlinarith
  have hthr : 1 / (D - 1 / D) = D / (D ^ 2 - 1) := by
    have hD0 : D ≠ 0 := by linarith
    field_simp
  rw [hthr] at hp
  have hSx_lt : (D ^ 2 - 1) * Sx < 1 := by
    have hDpos : 0 < D := by linarith
    rw [inv_mul_eq_div, div_lt_div_iff₀ hDpos hDsq] at hp
    nlinarith
  have hcardE : (((Finset.univ : Finset (Fin n → Fin 4)).erase 0).card : ℝ) = D ^ 2 - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
    have h1 : 1 ≤ 4 ^ n := Nat.one_le_pow _ _ (by norm_num)
    rw [Nat.cast_sub h1]
    push_cast
    rw [hD, ← pow_mul, mul_comm, pow_mul]; norm_num
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n → Fin 4)).erase 0)
    (f := fun P => |c P|)
  simp only [sq_abs] at hcs
  rw [hcardE, ← hSx] at hcs
  have hs0 : 0 ≤ ∑ P ∈ (Finset.univ : Finset (Fin n → Fin 4)).erase 0, |c P| :=
    Finset.sum_nonneg fun P _ => abs_nonneg _
  nlinarith
