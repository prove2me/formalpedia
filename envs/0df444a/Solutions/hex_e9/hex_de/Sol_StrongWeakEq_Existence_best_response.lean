-- Prove2me | solution 1 for StrongWeakEq.Existence.best_response
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T15:17:08.484663+00:00
-- url     : https://prove2.me/submissions/e0fd1f0b-d021-48eb-b0de-98b565f5eb62

import Mathlib
import Definitions.hex_d2.hex_09.Def_StrongWeakEq_Existence_Model
import Definitions.hex_22.hex_8e.Def_StrongWeakEq_Existence_BestResponse

namespace StrongWeakEq.Existence
open MeasureTheory Filter Topology Matrix

section Gen
variable {N : ℕ}

lemma genRow_sum {i : Fin N} {q : Fin N → ℝ} (hq : q ∈ GenRow i) : ∑ j, q j = 0 := by
  obtain ⟨_, h⟩ := hq
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), h]; ring

open scoped Matrix.Norms.Operator in
lemma exp_hasSum (A : Matrix (Fin N) (Fin N) ℝ) :
    HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • A ^ n) (NormedSpace.exp A) :=
  NormedSpace.exp_series_hasSum_exp' A

lemma exp_mulVec_one (Q : Matrix (Fin N) (Fin N) ℝ) (hQ : ∀ i, ∑ j, Q i j = 0) (t : ℝ) :
    NormedSpace.exp (t • Q) *ᵥ (1 : Fin N → ℝ) = 1 := by
  have h1 : (t • Q) *ᵥ (1 : Fin N → ℝ) = 0 := by
    ext i; simp [Matrix.mulVec, dotProduct, ← Finset.mul_sum, hQ i]
  have hs := (exp_hasSum (t • Q)).map (Matrix.mulVec.addMonoidHomLeft (1 : Fin N → ℝ))
    (Continuous.matrix_mulVec continuous_id continuous_const)
  have hs2 : HasSum (fun n : ℕ => (Matrix.mulVec.addMonoidHomLeft (1 : Fin N → ℝ))
      (((n.factorial : ℝ)⁻¹) • (t • Q) ^ n)) 1 := by
    convert hasSum_single (f := fun n : ℕ => (Matrix.mulVec.addMonoidHomLeft (1 : Fin N → ℝ))
      (((n.factorial : ℝ)⁻¹) • (t • Q) ^ n)) 0 ?_ using 1
    · simp [Matrix.mulVec.addMonoidHomLeft]
    · intro n hn
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      simp only [Matrix.mulVec.addMonoidHomLeft, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rw [Matrix.smul_mulVec, pow_succ, ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_zero, smul_zero]
  exact hs.unique hs2

lemma isClosed_nonneg_entries :
    IsClosed {M : Matrix (Fin N) (Fin N) ℝ | ∀ i j, 0 ≤ M i j} := by
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le continuous_const ?_
  exact (continuous_apply j).comp (continuous_apply i)

lemma pow_nonneg_entries {A : Matrix (Fin N) (Fin N) ℝ} (hA : ∀ i j, 0 ≤ A i j) (n : ℕ) :
    ∀ i j, 0 ≤ (A ^ n) i j := by
  induction n with
  | zero => intro i j; simp [Matrix.one_apply]; split_ifs <;> norm_num
  | succ n ih =>
    intro i j; rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (ih i k) (hA k j)

lemma exp_nonneg_entries_of_nonneg {A : Matrix (Fin N) (Fin N) ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    ∀ i j, 0 ≤ NormedSpace.exp A i j := by
  have h := exp_hasSum A
  refine isClosed_nonneg_entries.mem_of_tendsto h (Eventually.of_forall fun s => ?_)
  intro i j
  simp only [Matrix.sum_apply]
  refine Finset.sum_nonneg fun n _ => ?_
  simp only [Matrix.smul_apply, smul_eq_mul]
  exact mul_nonneg (by positivity) (pow_nonneg_entries hA n i j)

open scoped Matrix.Norms.Operator in
lemma exp_smul_one (s : ℝ) :
    NormedSpace.exp (s • (1 : Matrix (Fin N) (Fin N) ℝ)) = Real.exp s • 1 := by
  have h := NormedSpace.algebraMap_exp_comm (𝕂 := ℝ) (𝔸 := Matrix (Fin N) (Fin N) ℝ) s
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, ← Real.exp_eq_exp_ℝ] at h
  exact h.symm

lemma exp_nonneg_entries (Q : Matrix (Fin N) (Fin N) ℝ) (hQ : ∀ i j, j ≠ i → 0 ≤ Q i j)
    {t : ℝ} (ht : 0 ≤ t) : ∀ i j, 0 ≤ NormedSpace.exp (t • Q) i j := by
  set c : ℝ := ∑ i, |Q i i|
  set A : Matrix (Fin N) (Fin N) ℝ := Q + c • 1
  have hA : ∀ i j, 0 ≤ (t • A) i j := by
    intro i j
    simp only [A, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul]
    apply mul_nonneg ht
    by_cases hij : i = j
    · subst hij
      simp only [if_true, mul_one]
      have : |Q i i| ≤ c := Finset.single_le_sum (f := fun i => |Q i i|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
      have := neg_abs_le (Q i i)
      linarith
    · simp [hij, hQ i j (Ne.symm hij)]
  have hsplit : t • Q = t • A + (-(t * c)) • (1 : Matrix (Fin N) (Fin N) ℝ) := by
    simp only [A, smul_add, smul_smul, neg_smul]; abel
  have hcomm : Commute (t • A) ((-(t * c)) • (1 : Matrix (Fin N) (Fin N) ℝ)) :=
    (Commute.one_right _).smul_right _
  rw [hsplit, Matrix.exp_add_of_commute _ _ hcomm, exp_smul_one]
  intro i j
  rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul]
  exact mul_nonneg (Real.exp_pos _).le (exp_nonneg_entries_of_nonneg hA i j)

open scoped Matrix.Norms.Operator in
lemma hasDerivAt_exp_entry (Q : Matrix (Fin N) (Fin N) ℝ) (s : ℝ) (i k : Fin N) :
    HasDerivAt (fun u : ℝ => NormedSpace.exp (u • Q) i k)
      ((NormedSpace.exp (s • Q) * Q) i k) s := by
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) Q s
  let L : Matrix (Fin N) (Fin N) ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ i k)
  exact L.hasFDerivAt.comp_hasDerivAt s h

open scoped Matrix.Norms.Operator in
lemma continuous_exp_smul (Q : Matrix (Fin N) (Fin N) ℝ) :
    Continuous (fun u : ℝ => NormedSpace.exp (u • Q)) :=
  NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)

open scoped Matrix.Norms.Operator in
lemma continuous_exp_matrix :
    Continuous (fun M : Matrix (Fin N) (Fin N) ℝ => NormedSpace.exp M) :=
  NormedSpace.exp_continuous

end Gen
end StrongWeakEq.Existence

namespace StrongWeakEq.Existence
open MeasureTheory Filter Topology Matrix Set

section Core
variable {N : ℕ} {D : Fin N → Set (Fin N → ℝ)} {f : ℝ → Fin N → (Fin N → ℝ) → ℝ}

/-- The integrand vector `t ↦ e^{tQ} (f(t,j,Q_j))_j`. -/
noncomputable def phi (f : ℝ → Fin N → (Fin N → ℝ) → ℝ) (Q : Matrix (Fin N) (Fin N) ℝ)
    (t : ℝ) : Fin N → ℝ :=
  NormedSpace.exp (t • Q) *ᵥ (fun j => f t j (Q j))

lemma payoff_eq_phi (Q : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    payoff f Q i = ∫ t in Ioi (0:ℝ), phi f Q t i := rfl

lemma ctrl_offdiag (hS : Standing D f) {Q : Matrix (Fin N) (Fin N) ℝ} (hQ : Q ∈ Controls D) :
    ∀ i j, j ≠ i → 0 ≤ Q i j := fun i j hj => (hS.rows i (hQ i)).1 j hj

lemma ctrl_rowsum (hS : Standing D f) {Q : Matrix (Fin N) (Fin N) ℝ} (hQ : Q ∈ Controls D) :
    ∀ i, ∑ j, Q i j = 0 := fun i => genRow_sum (hS.rows i (hQ i))

lemma ctrl_exp_nonneg (hS : Standing D f) {Q : Matrix (Fin N) (Fin N) ℝ} (hQ : Q ∈ Controls D)
    {t : ℝ} (ht : 0 ≤ t) (i j : Fin N) : 0 ≤ NormedSpace.exp (t • Q) i j :=
  exp_nonneg_entries Q (ctrl_offdiag hS hQ) ht i j

lemma ctrl_exp_rowsum (hS : Standing D f) {Q : Matrix (Fin N) (Fin N) ℝ} (hQ : Q ∈ Controls D)
    (t : ℝ) (i : Fin N) : ∑ j, NormedSpace.exp (t • Q) i j = 1 := by
  have h := congrFun (exp_mulVec_one Q (ctrl_rowsum hS hQ) t) i
  simpa [Matrix.mulVec, dotProduct] using h

lemma stoch_bound {E : Matrix (Fin N) (Fin N) ℝ} {i : Fin N} (h0 : ∀ j, 0 ≤ E i j)
    (h1 : ∑ j, E i j = 1) {x : Fin N → ℝ} {b : ℝ} (hx : ∀ j, |x j| ≤ b) :
    |(E *ᵥ x) i| ≤ b := by
  simp only [Matrix.mulVec, dotProduct]
  calc |∑ j, E i j * x j| ≤ ∑ j, |E i j * x j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, E i j * b := Finset.sum_le_sum fun j _ => by
        rw [abs_mul, abs_of_nonneg (h0 j)]; exact mul_le_mul_of_nonneg_left (hx j) (h0 j)
    _ = b := by rw [← Finset.sum_mul, h1, one_mul]

/-- A bound on the row norms of a matrix. -/
noncomputable def rowBound (Q : Matrix (Fin N) (Fin N) ℝ) : ℝ := ∑ j, ‖Q j‖ + 1

lemma rowBound_pos (Q : Matrix (Fin N) (Fin N) ℝ) : 0 < rowBound Q := by
  unfold rowBound; have := Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => norm_nonneg (Q j))
  linarith

lemma le_rowBound (Q : Matrix (Fin N) (Fin N) ℝ) (j : Fin N) : ‖Q j‖ ≤ rowBound Q := by
  unfold rowBound
  have := Finset.single_le_sum (f := fun j => ‖Q j‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ j)
  linarith

lemma phi_bound (hS : Standing D f) {Q : Matrix (Fin N) (Fin N) ℝ} (hQ : Q ∈ Controls D)
    {c : ℝ} (hc : ∀ j, ‖Q j‖ ≤ c) {g : ℝ → ℝ}
    (hg : ∀ t, 0 ≤ t → ∀ i, ∀ q ∈ D i, ‖q‖ ≤ c → |f t i q| ≤ g t) {t : ℝ} (ht : 0 ≤ t)
    (k : Fin N) : |phi f Q t k| ≤ g t :=
  stoch_bound (ctrl_exp_nonneg hS hQ ht k) (ctrl_exp_rowsum hS hQ t k)
    (fun j => hg t ht j (Q j) (hQ j) (hc j))

lemma phi_contOn (hS : Standing D f) {Q : Matrix (Fin N) (Fin N) ℝ} (hQ : Q ∈ Controls D)
    (k : Fin N) : ContinuousOn (fun t => phi f Q t k) (Ici 0) := by
  unfold phi
  simp only [Matrix.mulVec, dotProduct]
  refine continuousOn_finsetSum _ fun j _ => ContinuousOn.mul ?_ (hS.cont j (Q j) (hQ j))
  exact (((continuous_apply j).comp (continuous_apply k)).comp
    (continuous_exp_smul Q)).continuousOn

lemma phi_integrableOn (hS : Standing D f) {Q : Matrix (Fin N) (Fin N) ℝ} (hQ : Q ∈ Controls D)
    (k : Fin N) : IntegrableOn (fun t => phi f Q t k) (Ici 0) := by
  obtain ⟨g, hgi, hg⟩ := hS.integ (rowBound Q) (rowBound_pos Q)
  refine Integrable.mono' hgi ((phi_contOn hS hQ k).aestronglyMeasurable measurableSet_Ici) ?_
  refine ae_restrict_of_forall_mem measurableSet_Ici fun t ht => ?_
  rw [Real.norm_eq_abs]
  exact phi_bound hS hQ (le_rowBound Q) hg ht k

lemma phi_integrableOn_Ioi (hS : Standing D f) {Q : Matrix (Fin N) (Fin N) ℝ}
    (hQ : Q ∈ Controls D) (k : Fin N) {a : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (fun t => phi f Q t k) (Ioi a) :=
  (phi_integrableOn hS hQ k).mono_set (Ioi_subset_Ici ha)

lemma phi_intervalIntegrable (hS : Standing D f) {Q : Matrix (Fin N) (Fin N) ℝ}
    (hQ : Q ∈ Controls D) (k : Fin N) {b : ℝ} (hb : 0 ≤ b) :
    IntervalIntegrable (fun t => phi f Q t k) volume 0 b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb]
  exact (phi_integrableOn hS hQ k).mono_set (Ioc_subset_Icc_self.trans Icc_subset_Ici_self)

/-- Splitting the tail integral. -/
lemma integral_Ioi_split {F : ℝ → ℝ} {s : ℝ} (hs : 0 ≤ s) (h1 : IntegrableOn F (Ioc 0 s))
    (h2 : IntegrableOn F (Ioi s)) :
    ∫ t in Ioi (0:ℝ), F t = (∫ t in (0:ℝ)..s, F t) + ∫ t in Ioi s, F t := by
  rw [intervalIntegral.integral_of_le hs, ← setIntegral_union Ioc_disjoint_Ioi_same
    measurableSet_Ioi h1 h2, Ioc_union_Ioi_eq_Ioi hs]

lemma tail_eq (hS : Standing D f) {Q : Matrix (Fin N) (Fin N) ℝ} (hQ : Q ∈ Controls D)
    (k : Fin N) {s : ℝ} (hs : 0 ≤ s) :
    ∫ t in Ioi s, phi f Q t k = payoff f Q k - ∫ t in (0:ℝ)..s, phi f Q t k := by
  rw [payoff_eq_phi, integral_Ioi_split hs ((phi_integrableOn hS hQ k).mono_set
    (Ioc_subset_Icc_self.trans Icc_subset_Ici_self)) (phi_integrableOn_Ioi hS hQ k hs)]
  ring

lemma exp_shift (Qs : Matrix (Fin N) (Fin N) ℝ) (ε t : ℝ) :
    NormedSpace.exp ((t - ε) • Qs) = NormedSpace.exp (ε • -Qs) * NormedSpace.exp (t • Qs) := by
  have hc : Commute (ε • -Qs) (t • Qs) :=
    (((Commute.refl Qs).neg_left).smul_left ε).smul_right t
  rw [← Matrix.exp_add_of_commute _ _ hc]
  congr 1
  rw [smul_neg, sub_smul]; abel

lemma exp_neg_mul_exp (Qs : Matrix (Fin N) (Fin N) ℝ) (s : ℝ) :
    NormedSpace.exp (s • -Qs) * NormedSpace.exp (s • Qs) = 1 := by
  rw [← exp_shift Qs s s, sub_self, zero_smul, NormedSpace.exp_zero]

lemma concat_split (hS : Standing D f) {Q Qs : Matrix (Fin N) (Fin N) ℝ}
    (hQ : Q ∈ Controls D) (hQs : Qs ∈ Controls D) {ε : ℝ} (hε : 0 < ε) (i : Fin N) :
    concatPayoff f ε Q Qs i = (∫ t in (0:ℝ)..ε, phi f Q t i) +
      ((NormedSpace.exp (ε • Q) * NormedSpace.exp (ε • -Qs)) *ᵥ
        (fun k => ∫ t in Ioi ε, phi f Qs t k)) i := by
  set M := NormedSpace.exp (ε • Q) * NormedSpace.exp (ε • -Qs)
  set F : ℝ → ℝ := fun t => ∑ j, concatTrans ε Q Qs t i j *
    f t j (if t ≤ ε then Q j else Qs j)
  have e1 : EqOn F (fun t => phi f Q t i) (Ioc 0 ε) := by
    intro t ht
    simp only [F, concatTrans, if_pos ht.2, phi, Matrix.mulVec, dotProduct]
  have e2 : EqOn F (fun t => ∑ k, M i k * phi f Qs t k) (Ioi ε) := by
    intro t ht
    have ht' : ¬ t ≤ ε := not_le.2 ht
    simp only [F, concatTrans, if_neg ht', phi]
    rw [exp_shift, ← Matrix.mul_assoc]
    change ((M * NormedSpace.exp (t • Qs)) *ᵥ (fun j => f t j (Qs j))) i = _
    rw [← Matrix.mulVec_mulVec]
    simp [Matrix.mulVec, dotProduct]
  have i1 : IntegrableOn F (Ioc 0 ε) :=
    ((phi_integrableOn hS hQ i).mono_set (Ioc_subset_Icc_self.trans Icc_subset_Ici_self)).congr_fun e1.symm measurableSet_Ioc
  have i2' : IntegrableOn (fun t => ∑ k, M i k * phi f Qs t k) (Ioi ε) :=
    integrable_finsetSum _ fun k _ =>
      (phi_integrableOn_Ioi hS hQs k hε.le).const_mul (M i k)
  have i2 : IntegrableOn F (Ioi ε) := i2'.congr_fun e2.symm measurableSet_Ioi
  unfold concatPayoff
  change ∫ t in Ioi (0:ℝ), F t = _
  rw [integral_Ioi_split hε.le i1 i2]
  congr 1
  · rw [intervalIntegral.integral_of_le hε.le, intervalIntegral.integral_of_le hε.le]
    exact setIntegral_congr_fun measurableSet_Ioc e1
  · rw [setIntegral_congr_fun measurableSet_Ioi e2, integral_finsetSum _ (fun k _ =>
      (phi_integrableOn_Ioi hS hQs k hε.le).const_mul (M i k))]
    simp only [Matrix.mulVec, dotProduct, integral_const_mul]

lemma hasDerivAt_mulVec_apply {A : ℝ → Matrix (Fin N) (Fin N) ℝ} {A' : Matrix (Fin N) (Fin N) ℝ}
    {v : ℝ → Fin N → ℝ} {v' : Fin N → ℝ} {s : ℝ}
    (hA : ∀ i k, HasDerivAt (fun u => A u i k) (A' i k) s)
    (hv : ∀ k, HasDerivAt (fun u => v u k) (v' k) s) (i : Fin N) :
    HasDerivAt (fun u => (A u *ᵥ v u) i) ((A' *ᵥ v s) i + (A s *ᵥ v') i) s := by
  simp only [Matrix.mulVec, dotProduct]
  have := HasDerivAt.fun_sum (u := Finset.univ) (fun k _ => (hA i k).fun_mul (hv k))
  exact this.congr_deriv (by rw [Finset.sum_add_distrib])

lemma hasDerivAt_mul_apply {A B : ℝ → Matrix (Fin N) (Fin N) ℝ} {A' B' : Matrix (Fin N) (Fin N) ℝ}
    {s : ℝ} (hA : ∀ i k, HasDerivAt (fun u => A u i k) (A' i k) s)
    (hB : ∀ i k, HasDerivAt (fun u => B u i k) (B' i k) s) (i k : Fin N) :
    HasDerivAt (fun u => (A u * B u) i k) ((A' * B s + A s * B') i k) s := by
  simp only [Matrix.mul_apply, Matrix.add_apply]
  have := HasDerivAt.fun_sum (u := Finset.univ) (fun l _ => (hA i l).fun_mul (hB l k))
  exact this.congr_deriv (by rw [Finset.sum_add_distrib])

open scoped Matrix.Norms.Operator in
lemma hasDerivAt_exp_entry' (Q : Matrix (Fin N) (Fin N) ℝ) (s : ℝ) (i k : Fin N) :
    HasDerivAt (fun u : ℝ => NormedSpace.exp (u • Q) i k)
      ((Q * NormedSpace.exp (s • Q)) i k) s := by
  have h := hasDerivAt_exp_smul_const' (𝕂 := ℝ) Q s
  let L : Matrix (Fin N) (Fin N) ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ i k)
  exact L.hasFDerivAt.comp_hasDerivAt s h

/-- `V(s) = F(Q*) − ∫₀ˢ e^{tQ*} f^{Q*}_t dt = ∫ₛ^∞ e^{tQ*} f^{Q*}_t dt`. -/
noncomputable def Vv (f : ℝ → Fin N → (Fin N → ℝ) → ℝ) (Qs : Matrix (Fin N) (Fin N) ℝ)
    (s : ℝ) : Fin N → ℝ :=
  fun k => payoff f Qs k - ∫ t in (0:ℝ)..s, phi f Qs t k

/-- `W(s) = e^{-sQ*} V(s)`, the continuation value from time `s` under `Q*`. -/
noncomputable def Ww (f : ℝ → Fin N → (Fin N → ℝ) → ℝ) (Qs : Matrix (Fin N) (Fin N) ℝ)
    (s : ℝ) : Fin N → ℝ :=
  NormedSpace.exp (s • -Qs) *ᵥ Vv f Qs s

/-- The interpolating payoff `ψ(s) = F(i, Q ⊗_s Q*)`. -/
noncomputable def psi (f : ℝ → Fin N → (Fin N → ℝ) → ℝ) (Q Qs : Matrix (Fin N) (Fin N) ℝ)
    (i : Fin N) (s : ℝ) : ℝ :=
  (∫ t in (0:ℝ)..s, phi f Q t i) +
    ((NormedSpace.exp (s • Q) * NormedSpace.exp (s • -Qs)) *ᵥ Vv f Qs s) i

/-- The instantaneous gain vector `δ(s)_k = Γ_s^k(Q*_k) − Γ_s^k(Q_k)`. -/
noncomputable def delta (f : ℝ → Fin N → (Fin N → ℝ) → ℝ) (Q Qs : Matrix (Fin N) (Fin N) ℝ)
    (s : ℝ) : Fin N → ℝ :=
  fun k => f s k (Qs k) - f s k (Q k) + ((Qs - Q) *ᵥ Ww f Qs s) k

lemma psi_zero (Q Qs : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    psi f Q Qs i 0 = payoff f Qs i := by
  simp [psi, Vv]

lemma psi_eq_concat (hS : Standing D f) {Q Qs : Matrix (Fin N) (Fin N) ℝ}
    (hQ : Q ∈ Controls D) (hQs : Qs ∈ Controls D) {ε : ℝ} (hε : 0 < ε) (i : Fin N) :
    psi f Q Qs i ε = concatPayoff f ε Q Qs i := by
  rw [concat_split hS hQ hQs hε i, psi]
  congr 3
  funext k
  rw [tail_eq hS hQs k hε.le, Vv]

lemma Vv_hasDerivAt (hS : Standing D f) {Qs : Matrix (Fin N) (Fin N) ℝ}
    (hQs : Qs ∈ Controls D) {s : ℝ} (hs : 0 < s) (k : Fin N) :
    HasDerivAt (fun u => Vv f Qs u k) (-phi f Qs s k) s := by
  have h := intervalIntegral.integral_hasDerivAt_right (phi_intervalIntegrable hS hQs k hs.le)
    (((phi_contOn hS hQs k).mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi s hs)
    ((phi_contOn hS hQs k).continuousAt (Ici_mem_nhds hs))
  exact h.const_sub (payoff f Qs k)

lemma phi_hasDerivAt_int (hS : Standing D f) {Q : Matrix (Fin N) (Fin N) ℝ}
    (hQ : Q ∈ Controls D) {s : ℝ} (hs : 0 < s) (k : Fin N) :
    HasDerivAt (fun u => ∫ t in (0:ℝ)..u, phi f Q t k) (phi f Q s k) s :=
  intervalIntegral.integral_hasDerivAt_right (phi_intervalIntegrable hS hQ k hs.le)
    (((phi_contOn hS hQ k).mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi s hs)
    ((phi_contOn hS hQ k).continuousAt (Ici_mem_nhds hs))

lemma psi_hasDerivAt (hS : Standing D f) {Q Qs : Matrix (Fin N) (Fin N) ℝ}
    (hQ : Q ∈ Controls D) (hQs : Qs ∈ Controls D) {s : ℝ} (hs : 0 < s) (i : Fin N) :
    HasDerivAt (psi f Q Qs i) (-(NormedSpace.exp (s • Q) *ᵥ delta f Q Qs s) i) s := by
  set E := NormedSpace.exp (s • Q)
  set E' := NormedSpace.exp (s • -Qs)
  set F := NormedSpace.exp (s • Qs)
  have hA := hasDerivAt_mul_apply (A := fun u => NormedSpace.exp (u • Q))
    (B := fun u => NormedSpace.exp (u • -Qs)) (s := s)
    (fun i k => hasDerivAt_exp_entry Q s i k) (fun i k => hasDerivAt_exp_entry' (-Qs) s i k)
  have h := (phi_hasDerivAt_int hS hQ hs i).fun_add
    (hasDerivAt_mulVec_apply hA (fun k => Vv_hasDerivAt hS hQs hs k) i)
  refine h.congr_deriv ?_
  have hEF : E' * F = 1 := exp_neg_mul_exp Qs s
  have key : -(E *ᵥ delta f Q Qs s) = E *ᵥ (fun j => f s j (Q j)) +
      ((E * Q * E' + E * (-Qs * E')) *ᵥ Vv f Qs s) +
      ((E * E') *ᵥ (fun k => -phi f Qs s k)) := by
    have h1 : (fun k => -phi f Qs s k) = -(F *ᵥ fun j => f s j (Qs j)) := rfl
    have h2 : (E * E') *ᵥ (-(F *ᵥ fun j => f s j (Qs j))) = -(E *ᵥ fun j => f s j (Qs j)) := by
      rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_assoc, hEF, Matrix.mul_one]
    have h3 : (E * Q * E' + E * (-Qs * E')) *ᵥ Vv f Qs s =
        E *ᵥ ((Q - Qs) *ᵥ Ww f Qs s) := by
      have hm : E * Q * E' + E * (-Qs * E') = E * (Q - Qs) * E' := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.neg_mul, Matrix.mul_neg,
          Matrix.mul_assoc]
        abel
      rw [hm, Ww, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [h1, h2, h3]
    have h4 : delta f Q Qs s = (fun j => f s j (Qs j)) - (fun j => f s j (Q j)) +
        (Qs - Q) *ᵥ Ww f Qs s := rfl
    rw [h4, Matrix.mulVec_add, Matrix.mulVec_sub]
    have h5 : (Q - Qs) *ᵥ Ww f Qs s = -((Qs - Q) *ᵥ Ww f Qs s) := by
      rw [← Matrix.neg_mulVec, neg_sub]
    rw [h5, Matrix.mulVec_neg]
    abel
  have hk := congrFun key i
  simp only [Pi.add_apply, Pi.neg_apply] at hk
  rw [hk, add_assoc]
  rfl

lemma contOn_mulVec_apply {S : Set ℝ} {M : ℝ → Matrix (Fin N) (Fin N) ℝ} {v : ℝ → Fin N → ℝ}
    (hM : Continuous M) (hv : ∀ k, ContinuousOn (fun s => v s k) S) (i : Fin N) :
    ContinuousOn (fun s => (M s *ᵥ v s) i) S := by
  simp only [Matrix.mulVec, dotProduct]
  exact continuousOn_finsetSum _ fun k _ =>
    (((continuous_apply k).comp ((continuous_apply i).comp hM)).continuousOn).mul (hv k)

lemma primitive_contOn (hS : Standing D f) {Q : Matrix (Fin N) (Fin N) ℝ}
    (hQ : Q ∈ Controls D) (k : Fin N) {b : ℝ} (hb : 0 ≤ b) :
    ContinuousOn (fun s => ∫ t in (0:ℝ)..s, phi f Q t k) (Icc 0 b) := by
  have h := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := b)
    (f := fun t => phi f Q t k) (by
      rw [uIcc_of_le hb]; exact (phi_integrableOn hS hQ k).mono_set Icc_subset_Ici_self)
  rwa [uIcc_of_le hb] at h

lemma Vv_contOn (hS : Standing D f) {Qs : Matrix (Fin N) (Fin N) ℝ}
    (hQs : Qs ∈ Controls D) (k : Fin N) {b : ℝ} (hb : 0 ≤ b) :
    ContinuousOn (fun s => Vv f Qs s k) (Icc 0 b) :=
  continuousOn_const.sub (primitive_contOn hS hQs k hb)

lemma Ww_contOn (hS : Standing D f) {Qs : Matrix (Fin N) (Fin N) ℝ}
    (hQs : Qs ∈ Controls D) (k : Fin N) {b : ℝ} (hb : 0 ≤ b) :
    ContinuousOn (fun s => Ww f Qs s k) (Icc 0 b) :=
  contOn_mulVec_apply (continuous_exp_smul (-Qs)) (fun k => Vv_contOn hS hQs k hb) k

lemma psi_contOn (hS : Standing D f) {Q Qs : Matrix (Fin N) (Fin N) ℝ}
    (hQ : Q ∈ Controls D) (hQs : Qs ∈ Controls D) (i : Fin N) {b : ℝ} (hb : 0 ≤ b) :
    ContinuousOn (psi f Q Qs i) (Icc 0 b) :=
  (primitive_contOn hS hQ i hb).add (contOn_mulVec_apply
    ((continuous_exp_smul Q).mul (continuous_exp_smul (-Qs))) (fun k => Vv_contOn hS hQs k hb) i)

lemma delta_contOn (hS : Standing D f) {Q Qs : Matrix (Fin N) (Fin N) ℝ}
    (hQ : Q ∈ Controls D) (hQs : Qs ∈ Controls D) (k : Fin N) {b : ℝ} (hb : 0 ≤ b) :
    ContinuousOn (fun s => delta f Q Qs s k) (Icc 0 b) := by
  unfold delta
  refine (((hS.cont k (Qs k) (hQs k)).mono Icc_subset_Ici_self).sub
    ((hS.cont k (Q k) (hQ k)).mono Icc_subset_Ici_self)).add ?_
  exact contOn_mulVec_apply continuous_const (fun j => Ww_contOn hS hQs j hb) k

lemma gain_contOn (hS : Standing D f) {Q Qs : Matrix (Fin N) (Fin N) ℝ}
    (hQ : Q ∈ Controls D) (hQs : Qs ∈ Controls D) (i : Fin N) {b : ℝ} (hb : 0 ≤ b) :
    ContinuousOn (fun s => (NormedSpace.exp (s • Q) *ᵥ delta f Q Qs s) i) (Icc 0 b) :=
  contOn_mulVec_apply (continuous_exp_smul Q) (fun k => delta_contOn hS hQ hQs k hb) i

lemma contWithin_of_Icc {g : ℝ → ℝ} (h : ContinuousOn g (Icc 0 1)) :
    ContinuousWithinAt g (Ici 0) 0 :=
  (h 0 (left_mem_Icc.2 zero_le_one)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE one_pos)

lemma delta_zero (Q Qs : Matrix (Fin N) (Fin N) ℝ) (k : Fin N) :
    delta f Q Qs 0 k = Gamma f Qs k (Qs k) - Gamma f Qs k (Q k) := by
  have hV : Vv f Qs 0 = fun j => payoff f Qs j := by funext j; simp [Vv]
  simp only [delta, Ww, hV, Gamma, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec]
  simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]
  ring

lemma delta_eq_zero_of_eq {Q Qs : Matrix (Fin N) (Fin N) ℝ} {k : Fin N} (h : Q k = Qs k)
    (s : ℝ) : delta f Q Qs s k = 0 := by
  simp only [delta, Matrix.mulVec, dotProduct, Matrix.sub_apply, h, sub_self, zero_mul,
    Finset.sum_const_zero, add_zero]

lemma gain_zero (Q Qs : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    (NormedSpace.exp ((0:ℝ) • Q) *ᵥ delta f Q Qs 0) i =
      Gamma f Qs i (Qs i) - Gamma f Qs i (Q i) := by
  rw [zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec, delta_zero]

/-- Descent: a lower bound `c` on the instantaneous gain on `(0, s₀)` gives
`F(i,Q*) − F(i, Q ⊗_ε Q*) ≥ c ε` for `ε ∈ (0, s₀]`. -/
lemma descent (hS : Standing D f) {Q Qs : Matrix (Fin N) (Fin N) ℝ}
    (hQ : Q ∈ Controls D) (hQs : Qs ∈ Controls D) (i : Fin N) {c s0 : ℝ} (hs0 : 0 < s0)
    (hg : ∀ s ∈ Ioo 0 s0, c ≤ (NormedSpace.exp (s • Q) *ᵥ delta f Q Qs s) i)
    {ε : ℝ} (hε : ε ∈ Ioc 0 s0) :
    c * ε ≤ payoff f Qs i - concatPayoff f ε Q Qs i := by
  have hanti : AntitoneOn (fun s => psi f Q Qs i s + s * c) (Icc 0 s0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 s0)
      ((psi_contOn hS hQ hQs i hs0.le).add (continuousOn_id.mul continuousOn_const))
      (f' := fun s => -(NormedSpace.exp (s • Q) *ᵥ delta f Q Qs s) i + c) ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx
      exact ((psi_hasDerivAt hS hQ hQs hx.1 i).add (hasDerivAt_mul_const c)).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have := hg x hx
      linarith
  have h := hanti (left_mem_Icc.2 hs0.le) ⟨hε.1.le, hε.2⟩ hε.1.le
  simp only [psi_zero, zero_mul, add_zero] at h
  rw [psi_eq_concat hS hQ hQs hε.1 i] at h
  linarith

/-- The "if" half of Theorem 3.1, with no shift bound: if `Q*` maximizes `Γ^{Q*}` row-wise, then
`Q*` is a weak equilibrium. -/
theorem weak_of_gamma (hS : Standing D f) {Qs : Matrix (Fin N) (Fin N) ℝ}
    (hQs : Qs ∈ Controls D)
    (hΓ : ∀ i, ∀ Q ∈ Controls D, Gamma f Qs i (Q i) ≤ Gamma f Qs i (Qs i)) :
    IsWeakEquilibrium D f Qs := by
  refine ⟨hQs, fun Q hQ i η hη => ?_⟩
  have hc := contWithin_of_Icc (gain_contOn hS hQ hQs i zero_le_one)
  have h0 : -η < (NormedSpace.exp ((0:ℝ) • Q) *ᵥ delta f Q Qs 0) i := by
    rw [gain_zero]; linarith [hΓ i Q hQ]
  have hev := hc.eventually (isOpen_Ioi.mem_nhds h0)
  obtain ⟨s0, hs0, hsub⟩ := (mem_nhdsGE_iff_exists_Ico_subset).1 hev
  filter_upwards [Ioo_mem_nhdsGT hs0] with ε hε
  have hd := descent hS hQ hQs i (c := -η) hs0 (fun s hs => le_of_lt (hsub ⟨hs.1.le, hs.2⟩))
    ⟨hε.1, hε.2.le⟩
  rw [le_div_iff₀ hε.1]
  exact hd

/-- Proposition 3.2 without second-order regularity: strict row-wise maximality (3.21) gives a
strong equilibrium. -/
theorem strong_of_strict (hS : Standing D f) {Qs : Matrix (Fin N) (Fin N) ℝ}
    (hQs : Qs ∈ Controls D)
    (h321 : ∀ i, ∀ Q ∈ Controls D, Q i ≠ Qs i → Gamma f Qs i (Q i) < Gamma f Qs i (Qs i)) :
    IsStrongEquilibrium D f Qs := by
  refine ⟨hQs, fun Q hQ i => ?_⟩
  have hev : ∀ᶠ s in 𝓝[Ici 0] (0:ℝ), ∀ k, 0 ≤ delta f Q Qs s k := by
    rw [eventually_all]
    intro k
    by_cases hk : Q k = Qs k
    · exact Eventually.of_forall fun s => (delta_eq_zero_of_eq hk s).ge
    · have hc := contWithin_of_Icc (delta_contOn hS hQ hQs k zero_le_one)
      have h0 : (0:ℝ) < delta f Q Qs 0 k := by
        rw [delta_zero]; linarith [h321 k Q hQ hk]
      exact (hc.eventually (isOpen_Ioi.mem_nhds h0)).mono fun s hs => le_of_lt hs
  obtain ⟨s0, hs0, hsub⟩ := (mem_nhdsGE_iff_exists_Ico_subset).1 hev
  refine ⟨s0, hs0, fun ε hε => ?_⟩
  have hd := descent hS hQ hQs i (c := 0) hs0 (fun s hs => by
    have hδ := hsub ⟨hs.1.le, hs.2⟩
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (ctrl_exp_nonneg hS hQ hs.1.le i k) (hδ k)) hε
  linarith

end Core
end StrongWeakEq.Existence

namespace StrongWeakEq.Existence
open MeasureTheory Filter Topology Matrix Set

section Cont
variable {N : ℕ} {D : Fin N → Set (Fin N → ℝ)} {f : ℝ → Fin N → (Fin N → ℝ) → ℝ}

instance matrix_firstCountable : FirstCountableTopology (Matrix (Fin N) (Fin N) ℝ) :=
  inferInstanceAs (FirstCountableTopology (Fin N → Fin N → ℝ))

theorem payoff_continuous' (hS : Standing D f)
    (hcq : ∀ t, 0 ≤ t → ∀ i, ContinuousOn (f t i) (D i)) :
    ContinuousOn (fun Q : Matrix (Fin N) (Fin N) ℝ => fun i => payoff f Q i) (Controls D) := by
  intro Q0 hQ0
  rw [continuousWithinAt_pi]
  intro i
  set c := rowBound Q0 + 1
  have hc : 0 < c := by have := rowBound_pos Q0; simp only [c]; linarith
  obtain ⟨g, hgi, hg⟩ := hS.integ c hc
  have hnear0 : ∀ᶠ Q in 𝓝 Q0, ∀ j, ‖(Q : Matrix (Fin N) (Fin N) ℝ) j‖ ≤ c := by
    rw [eventually_all]
    intro j
    have h1 : ‖Q0 j‖ < ‖Q0 j‖ + 1 := by linarith
    have hcont : Continuous fun Q : Matrix (Fin N) (Fin N) ℝ => ‖Q j‖ :=
      (continuous_apply j).norm
    filter_upwards [hcont.continuousAt.eventually (isOpen_Iio.mem_nhds h1)] with Q hQ
    have := le_rowBound Q0 j
    have hQ' : ‖Q j‖ < ‖Q0 j‖ + 1 := hQ
    simp only [c]; linarith
  have hnear : ∀ᶠ Q in 𝓝[Controls D] Q0, ∀ j, ‖(Q : Matrix (Fin N) (Fin N) ℝ) j‖ ≤ c :=
    nhdsWithin_le_nhds hnear0
  apply continuousWithinAt_of_dominated (bound := g)
  · filter_upwards [self_mem_nhdsWithin] with Q hQ
    exact ((phi_contOn hS hQ i).mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [self_mem_nhdsWithin, hnear] with Q hQ hQc
    exact ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => by
      rw [Real.norm_eq_abs]; exact phi_bound hS hQ hQc hg (le_of_lt ht) i
  · exact hgi.mono_set Ioi_subset_Ici_self
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
    show Tendsto (fun Q : Matrix (Fin N) (Fin N) ℝ => ∑ j, NormedSpace.exp (t • Q) i j * f t j (Q j))
      (𝓝[Controls D] Q0) (𝓝 (∑ j, NormedSpace.exp (t • Q0) i j * f t j (Q0 j)))
    refine tendsto_finsetSum _ fun j _ => Tendsto.mul ?_ ?_
    · have hce : Continuous fun Q : Matrix (Fin N) (Fin N) ℝ => NormedSpace.exp (t • Q) i j :=
        (continuous_apply j).comp ((continuous_apply i).comp
          (continuous_exp_matrix.comp (continuous_const_smul t)))
      exact hce.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · have h1 : ContinuousWithinAt (f t j) (D j) (Q0 j) := hcq t (le_of_lt ht) j (Q0 j) (hQ0 j)
      have h2 : ContinuousWithinAt (fun Q : Matrix (Fin N) (Fin N) ℝ => Q j) (Controls D) Q0 :=
        (continuous_apply j).continuousWithinAt
      exact ContinuousWithinAt.comp (x := Q0) (f := fun Q : Matrix (Fin N) (Fin N) ℝ => Q j)
        h1 h2 (fun Q hQ => hQ j)

lemma controls_closed (hcpt : ∀ i, IsCompact (D i)) : IsClosed (Controls D) := by
  have : Controls D = ⋂ i, (fun Q : Matrix (Fin N) (Fin N) ℝ => Q i) ⁻¹' D i := by
    ext Q; simp [Controls]
  rw [this]
  exact isClosed_iInter fun i => (hcpt i).isClosed.preimage (continuous_apply i)

lemma controls_compact (hcpt : ∀ i, IsCompact (D i)) : IsCompact (Controls D) := by
  have : Controls D = Set.pi univ D := by
    ext Q; exact ⟨fun h i _ => h i, fun h i => h i (Set.mem_univ i)⟩
  rw [this]
  exact isCompact_univ_pi hcpt

lemma controls_convex (hconv : ∀ i, Convex ℝ (D i)) : Convex ℝ (Controls D) := by
  intro R1 h1 R2 h2 a b ha hb hab i
  exact hconv i (h1 i) (h2 i) ha hb hab

lemma controls_nonempty (hne : ∀ i, (D i).Nonempty) : (Controls D).Nonempty := by
  choose R hR using hne
  exact ⟨fun i => R i, hR⟩

lemma tendsto_payoff (hS : Standing D f) (hcq : ∀ t, 0 ≤ t → ∀ i, ContinuousOn (f t i) (D i))
    {Qn : ℕ → Matrix (Fin N) (Fin N) ℝ} {Q : Matrix (Fin N) (Fin N) ℝ}
    (hQn : ∀ n, Qn n ∈ Controls D) (hQ : Q ∈ Controls D) (hlim : Tendsto Qn atTop (𝓝 Q)) :
    Tendsto (fun n => fun j => payoff f (Qn n) j) atTop (𝓝 (fun j => payoff f Q j)) :=
  ((payoff_continuous' hS hcq) Q hQ).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall hQn⟩)

theorem best_response_usc (hS : Standing D f) (hcpt : ∀ i, IsCompact (D i))
    (hcq : ∀ t, 0 ≤ t → ∀ i, ContinuousOn (f t i) (D i))
    (Qn Rn : ℕ → Matrix (Fin N) (Fin N) ℝ) (Q R : Matrix (Fin N) (Fin N) ℝ)
    (hQn : ∀ n, Qn n ∈ Controls D) (hQ : Q ∈ Controls D)
    (hQlim : Tendsto Qn atTop (𝓝 Q)) (hRn : ∀ n, Rn n ∈ bestResponse D f (Qn n))
    (hRlim : Tendsto Rn atTop (𝓝 R)) : R ∈ bestResponse D f Q := by
  have hR : R ∈ Controls D :=
    (controls_closed hcpt).mem_of_tendsto hRlim (Eventually.of_forall fun n => (hRn n).1)
  refine ⟨hR, fun i q hq => ?_⟩
  have hP := tendsto_payoff hS hcq hQn hQ hQlim
  have hRi : Tendsto (fun n => Rn n i) atTop (𝓝 (R i)) :=
    ((continuous_apply i).tendsto R).comp hRlim
  have hlhs : Tendsto (fun n => f 0 i q + q ⬝ᵥ (fun j => payoff f (Qn n) j)) atTop
      (𝓝 (f 0 i q + q ⬝ᵥ (fun j => payoff f Q j))) :=
    tendsto_const_nhds.add ((continuous_const.dotProduct continuous_id).continuousAt.tendsto.comp hP)
  have hf0 : Tendsto (fun n => f 0 i (Rn n i)) atTop (𝓝 (f 0 i (R i))) :=
    ((hcq 0 le_rfl i) (R i) (hR i)).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hRi, Eventually.of_forall fun n => (hRn n).1 i⟩)
  have hrhs : Tendsto (fun n => f 0 i (Rn n i) + Rn n i ⬝ᵥ (fun j => payoff f (Qn n) j)) atTop
      (𝓝 (f 0 i (R i) + R i ⬝ᵥ (fun j => payoff f Q j))) :=
    hf0.add ((continuous_fst.dotProduct continuous_snd).continuousAt.tendsto.comp
      (hRi.prodMk_nhds hP))
  exact le_of_tendsto_of_tendsto' hlhs hrhs fun n => (hRn n).2 i q hq

theorem best_response' (hS : Standing D f)
    (hne : ∀ i, (D i).Nonempty) (hconv : ∀ i, Convex ℝ (D i)) (hcpt : ∀ i, IsCompact (D i))
    (hcq : ∀ t, 0 ≤ t → ∀ i, ContinuousOn (f t i) (D i))
    (hconc : ∀ i, ConcaveOn ℝ (D i) (f 0 i)) :
    (∀ Q ∈ Controls D, (bestResponse D f Q).Nonempty ∧ IsClosed (bestResponse D f Q) ∧
        Convex ℝ (bestResponse D f Q) ∧ bestResponse D f Q ⊆ Controls D) ∧
    (∀ (Qn Rn : ℕ → Matrix (Fin N) (Fin N) ℝ) (Q R : Matrix (Fin N) (Fin N) ℝ),
      (∀ n, Qn n ∈ Controls D) → Q ∈ Controls D →
      Tendsto Qn atTop (𝓝 Q) → (∀ n, Rn n ∈ bestResponse D f (Qn n)) →
      Tendsto Rn atTop (𝓝 R) → R ∈ bestResponse D f Q) := by
  refine ⟨fun Q hQ => ⟨?_, ?_, ?_, fun R hR => hR.1⟩, best_response_usc hS hcpt hcq⟩
  · -- nonempty
    have hmax : ∀ i, ∃ x ∈ D i, IsMaxOn (fun q => f 0 i q + q ⬝ᵥ (fun j => payoff f Q j))
        (D i) x := fun i =>
      (hcpt i).exists_isMaxOn (hne i) ((hcq 0 le_rfl i).add
        (continuous_id.dotProduct continuous_const).continuousOn)
    choose R hRD hRmax using hmax
    exact ⟨fun i => R i, hRD, fun i q hq => hRmax i hq⟩
  · -- closed
    refine IsSeqClosed.isClosed fun Rn R hRn hRlim => ?_
    exact best_response_usc hS hcpt hcq (fun _ => Q) Rn Q R (fun _ => hQ) hQ
      tendsto_const_nhds hRn hRlim
  · -- convex
    intro R1 h1 R2 h2 a b ha hb hab
    refine ⟨controls_convex hconv h1.1 h2.1 ha hb hab, fun i q hq => ?_⟩
    have hc := (hconc i).2 (h1.1 i) (h2.1 i) ha hb hab
    have e1 := h1.2 i q hq
    have e2 := h2.2 i q hq
    have hrow : (a • R1 + b • R2) i = a • R1 i + b • R2 i := rfl
    rw [hrow, add_dotProduct, smul_dotProduct, smul_dotProduct]
    simp only [smul_eq_mul] at hc ⊢
    have m1 := mul_le_mul_of_nonneg_left e1 ha
    have m2 := mul_le_mul_of_nonneg_left e2 hb
    have hX : f 0 i q + q ⬝ᵥ (fun j => payoff f Q j) =
        a * (f 0 i q + q ⬝ᵥ (fun j => payoff f Q j)) +
          b * (f 0 i q + q ⬝ᵥ (fun j => payoff f Q j)) := by
      rw [← add_mul, hab, one_mul]
    linarith

end Cont
end StrongWeakEq.Existence

open StrongWeakEq.Existence Filter Topology in
theorem solution {N : ℕ} (D : Fin N → Set (Fin N → ℝ))
    (f : ℝ → Fin N → (Fin N → ℝ) → ℝ) (hS : Standing D f)
    (hne : ∀ i, (D i).Nonempty) (hconv : ∀ i, Convex ℝ (D i)) (hcpt : ∀ i, IsCompact (D i))
    (hcq : ∀ t, 0 ≤ t → ∀ i, ContinuousOn (f t i) (D i))
    (hconc : ∀ i, ConcaveOn ℝ (D i) (f 0 i)) :
    (∀ Q ∈ Controls D, (bestResponse D f Q).Nonempty ∧ IsClosed (bestResponse D f Q) ∧
        Convex ℝ (bestResponse D f Q) ∧ bestResponse D f Q ⊆ Controls D) ∧
    (∀ (Qn Rn : ℕ → Matrix (Fin N) (Fin N) ℝ) (Q R : Matrix (Fin N) (Fin N) ℝ),
      (∀ n, Qn n ∈ Controls D) → Q ∈ Controls D →
      Tendsto Qn atTop (𝓝 Q) → (∀ n, Rn n ∈ bestResponse D f (Qn n)) →
      Tendsto Rn atTop (𝓝 R) → R ∈ bestResponse D f Q) :=
  best_response' hS hne hconv hcpt hcq hconc
