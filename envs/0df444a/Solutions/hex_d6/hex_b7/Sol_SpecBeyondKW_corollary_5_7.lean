-- Prove2me | solution 1 for SpecBeyondKW.corollary_5_7
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T07:35:49.843339+00:00
-- url     : https://prove2.me/submissions/36ec376b-ddd1-4dc6-8ac4-b92da269899d

import Mathlib
import Definitions.hex_ea.hex_97.Def_SpecBeyondKW_MomentEstimator
import Theorems.hex_f7.hex_ba.Thm_SpecBeyondKW_lemma_5_6

noncomputable section

open Matrix MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder MatrixOrder
open SpecBeyondKW MixedCloning.Optimal

namespace C57

/-! ### Finite weighted Dirac sums -/

section atoms

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] {ι : Type*}

/-- A finite weighted sum of Dirac masses. -/
def atoms (s : Finset ι) (c : ι → ℝ) (f : ι → α) : Measure α :=
  ∑ a ∈ s, ENNReal.ofReal (c a) • Measure.dirac (f a)

lemma atoms_apply (s : Finset ι) (c : ι → ℝ) (f : ι → α) (E : Set α) :
    atoms s c f E = ∑ a ∈ s, ENNReal.ofReal (c a) * E.indicator 1 (f a) := by
  simp only [atoms, Measure.coe_finset_sum, Finset.sum_apply, Measure.smul_apply,
    Measure.dirac_apply, smul_eq_mul]

lemma atoms_integral (s : Finset ι) (c : ι → ℝ) (hc : ∀ a ∈ s, 0 ≤ c a) (f : ι → α)
    (g : α → ℝ) : ∫ y, g y ∂(atoms s c f) = ∑ a ∈ s, c a * g (f a) := by
  rw [atoms, integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun a ha => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hc a ha), smul_eq_mul]
  · intro a _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

lemma atoms_variance (s : Finset ι) (c : ι → ℝ) (hc : ∀ a ∈ s, 0 ≤ c a) (f : ι → α)
    (g : α → ℝ) :
    ProbabilityTheory.variance g (atoms s c f) =
      ∑ a ∈ s, c a * (g (f a) - ∫ y, g y ∂(atoms s c f)) ^ 2 := by
  rw [ProbabilityTheory.variance, ProbabilityTheory.evariance]
  rw [atoms, lintegral_finsetSum_measure]
  simp only [lintegral_smul_measure, lintegral_dirac]
  rw [ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun a ha => ?_
    rw [smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hc a ha)]
    congr 1
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _),
      ENNReal.toReal_ofReal (by positivity), sq_abs]
  · intro a _
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp)

/-- Chebyshev's inequality for a finite weighted Dirac sum. -/
lemma atoms_cheb (s : Finset ι) (c : ι → ℝ) (hc : ∀ a ∈ s, 0 ≤ c a) (f : ι → α)
    (g : α → ℝ) (e b : ℝ) (hb : 0 < b) :
    atoms s c f {y | b < |g y - e|} ≤
      ENNReal.ofReal ((∑ a ∈ s, c a * (g (f a) - e) ^ 2) / b ^ 2) := by
  rw [atoms_apply]
  have h1 : ∀ a ∈ s, ENNReal.ofReal (c a) * ({y | b < |g y - e|} : Set α).indicator 1 (f a) ≤
      ENNReal.ofReal (c a * (g (f a) - e) ^ 2 / b ^ 2) := by
    intro a ha
    by_cases hy : b < |g (f a) - e|
    · rw [Set.indicator_of_mem (show f a ∈ {y | b < |g y - e|} from hy), Pi.one_apply, mul_one]
      apply ENNReal.ofReal_le_ofReal
      have hb2 : b ^ 2 ≤ (g (f a) - e) ^ 2 := by
        rw [← sq_abs (g (f a) - e)]
        exact pow_le_pow_left₀ hb.le hy.le 2
      rw [le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left hb2 (hc a ha)
    · rw [Set.indicator_of_notMem (show f a ∉ {y | b < |g y - e|} from hy), mul_zero]
      exact bot_le
  calc _ ≤ ∑ a ∈ s, ENNReal.ofReal (c a * (g (f a) - e) ^ 2 / b ^ 2) := Finset.sum_le_sum h1
    _ = ENNReal.ofReal (∑ a ∈ s, c a * (g (f a) - e) ^ 2 / b ^ 2) := by
      rw [ENNReal.ofReal_sum_of_nonneg]
      intro a ha
      have := hc a ha
      positivity
    _ = _ := by rw [Finset.sum_div]

end atoms

/-! ### Tensor powers -/

section tensor

variable {a : Type} [Fintype a]

lemma tensorPower_psd [DecidableEq a] {n : ℕ} {X : Matrix a a ℂ} (hX : X.PosSemidef) :
    (tensorPower n X).PosSemidef := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hX.nonneg
  have hk : tensorPower n X = (tensorPower n B)ᴴ * tensorPower n B := by
    ext x y
    simp only [tensorPower, hB, Matrix.star_eq_conjTranspose, Matrix.mul_apply,
      Matrix.conjTranspose_apply]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [star_prod, ← Finset.prod_mul_distrib]
  rw [hk]
  exact Matrix.posSemidef_conjTranspose_mul_self _

lemma tensorPower_trace (n : ℕ) (X : Matrix a a ℂ) :
    (tensorPower n X).trace = X.trace ^ n := by
  simp only [Matrix.trace, Matrix.diag, tensorPower]
  rw [show (∑ x : Fin n → a, ∏ i, X (x i) (x i)) = ∏ _i : Fin n, ∑ j, X j j from
    (Fintype.prod_sum (fun (_ : Fin n) (j : a) => X j j)).symm, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

end tensor

end C57

namespace C57

/-! ### Spectral projectors through the Hermitian functional calculus -/

section spec

variable {N : Type} [Fintype N] [DecidableEq N]

lemma cfc_apply' {M : Matrix N N ℂ} (h : M.IsHermitian) (f : ℝ → ℝ) (i j : N) :
    h.cfc f i j = ∑ l, (h.eigenvectorUnitary : Matrix N N ℂ) i l * ((f (h.eigenvalues l) : ℝ) : ℂ) *
      star ((h.eigenvectorUnitary : Matrix N N ℂ) j l) := by
  rw [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.mul_diagonal]
  simp [Matrix.star_apply]

lemma specProj_eq {M : Matrix N N ℂ} (h : M.IsHermitian) (x : ℝ) :
    specProj M x = h.cfc (fun t => if t = x then 1 else 0) := by
  ext i j
  rw [cfc_apply', specProj, dif_pos h, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs with hl
  · simp [MixedCloning.Optimal.pure, Complex.star_def]
  · simp

lemma cfc_congr' {M : Matrix N N ℂ} (h : M.IsHermitian) (f g : ℝ → ℝ)
    (hfg : ∀ l, f (h.eigenvalues l) = g (h.eigenvalues l)) : h.cfc f = h.cfc g := by
  ext i j
  rw [cfc_apply', cfc_apply']
  simp only [hfg]

lemma cfc_mul' {M : Matrix N N ℂ} (h : M.IsHermitian) (f g : ℝ → ℝ) :
    h.cfc f * h.cfc g = h.cfc (fun t => f t * g t) := by
  rw [Matrix.IsHermitian.cfc, Matrix.IsHermitian.cfc, Matrix.IsHermitian.cfc, ← map_mul,
    Matrix.diagonal_mul_diagonal]
  congr 2
  funext l
  simp

lemma cfc_sum' {M : Matrix N N ℂ} (h : M.IsHermitian) {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) : ∑ x ∈ s, h.cfc (f x) = h.cfc (fun t => ∑ x ∈ s, f x t) := by
  ext i j
  rw [Matrix.sum_apply, cfc_apply']
  simp_rw [cfc_apply']
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  push_cast
  rfl

lemma cfc_one' {M : Matrix N N ℂ} (h : M.IsHermitian) : h.cfc (fun _ => 1) = 1 := by
  rw [Matrix.IsHermitian.cfc]
  have : (diagonal (RCLike.ofReal ∘ (fun _ : ℝ => (1 : ℝ)) ∘ h.eigenvalues) : Matrix N N ℂ) = 1 := by
    ext i j
    simp [Matrix.diagonal_apply, Matrix.one_apply]
  rw [this, map_one]

lemma cfc_herm' {M : Matrix N N ℂ} (h : M.IsHermitian) (f : ℝ → ℝ) : (h.cfc f).IsHermitian := by
  ext i j
  rw [Matrix.conjTranspose_apply, cfc_apply', cfc_apply', star_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [star_mul', star_star, Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
  ring

lemma specProj_herm {M : Matrix N N ℂ} (h : M.IsHermitian) (x : ℝ) :
    (specProj M x).IsHermitian := by
  rw [specProj_eq h]; exact cfc_herm' h _

lemma specProj_idem {M : Matrix N N ℂ} (h : M.IsHermitian) (x : ℝ) :
    specProj M x * specProj M x = specProj M x := by
  rw [specProj_eq h, cfc_mul']
  congr 1
  funext t
  split_ifs <;> simp

lemma specProj_sum {M : Matrix N N ℂ} (h : M.IsHermitian) :
    ∑ x ∈ eigvals M, specProj M x = 1 := by
  rw [eigvals, dif_pos h]
  simp_rw [specProj_eq h]
  rw [cfc_sum', ← cfc_one' h]
  apply cfc_congr'
  intro l
  rw [Finset.sum_ite_eq]
  simp

lemma specProj_commute {M B : Matrix N N ℂ} (h : M.IsHermitian) (hMB : Commute M B) (x : ℝ) :
    Commute (specProj M x) B := by
  rw [specProj_eq h, ← h.cfc_eq]
  exact hMB.cfc_real _

end spec

end C57

namespace C57

/-! ### Permutation operators and the moment observables -/

section perm

variable {a : Type} [Fintype a] [DecidableEq a]

lemma permMatrix_mul (m : ℕ) (p q : Equiv.Perm (Fin m)) :
    permMatrix (a := a) m p * permMatrix m q = permMatrix m (p * q) := by
  ext i j
  simp only [permMatrix, Matrix.mul_apply]
  rw [Finset.sum_eq_single (j ∘ q.symm)]
  · rw [if_pos rfl, mul_one]
    congr 1
  · intro l _ hl
    rw [if_neg (fun h => hl h), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma permMatrix_conjTranspose (m : ℕ) (p : Equiv.Perm (Fin m)) :
    (permMatrix (a := a) m p)ᴴ = permMatrix m p⁻¹ := by
  ext i j
  rw [Matrix.conjTranspose_apply]
  simp only [permMatrix]
  have hiff : (j = i ∘ p.symm) ↔ (i = j ∘ (p⁻¹ : Equiv.Perm (Fin m)).symm) := by
    constructor
    · intro h; funext t; simp [h, Equiv.Perm.inv_def]
    · intro h; funext t; simp [h, Equiv.Perm.inv_def]
  by_cases h : j = i ∘ p.symm
  · rw [if_pos h, if_pos (hiff.mp h)]; simp
  · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]; simp

lemma kCycles_inv (m k : ℕ) (π : Equiv.Perm (Fin m)) :
    π⁻¹ ∈ kCycles m k ↔ π ∈ kCycles m k := by
  simp only [kCycles, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.cycleType_inv,
    inv_eq_one]

lemma kCycles_conj (m k : ℕ) (g π : Equiv.Perm (Fin m)) :
    g * π * g⁻¹ ∈ kCycles m k ↔ π ∈ kCycles m k := by
  simp only [kCycles, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.cycleType_conj]
  constructor
  · intro h
    split_ifs at h ⊢ with hk
    · rw [mul_inv_eq_one] at h
      have h2 := congrArg (g⁻¹ * ·) h
      simpa using h2
    · exact h
  · intro h
    split_ifs at h ⊢ with hk
    · rw [h, mul_one, mul_inv_cancel]
    · exact h

lemma momentObs_herm (d m k : ℕ) : (momentObs d m k).IsHermitian := by
  unfold Matrix.IsHermitian momentObs
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  simp_rw [permMatrix_conjTranspose]
  congr 1
  · simp
  · refine Finset.sum_nbij' (fun π => π⁻¹) (fun π => π⁻¹) ?_ ?_ ?_ ?_ ?_
    · intro π hπ; exact (kCycles_inv m k π).mpr hπ
    · intro π hπ; exact (kCycles_inv m k π).mpr hπ
    · intro π _; simp
    · intro π _; simp
    · intro π _; rfl

lemma permMatrix_commute_momentObs (d m k : ℕ) (g : Equiv.Perm (Fin m)) :
    Commute (permMatrix (a := Fin d) m g) (momentObs d m k) := by
  unfold Commute SemiconjBy momentObs
  rw [Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  rw [Finset.mul_sum, Finset.sum_mul]
  simp_rw [permMatrix_mul]
  refine Finset.sum_nbij' (fun π => g * π * g⁻¹) (fun π => g⁻¹ * π * g) ?_ ?_ ?_ ?_ ?_
  · intro π hπ; exact (kCycles_conj m k g π).mpr hπ
  · intro π hπ
    have := (kCycles_conj m k g⁻¹ π).mpr hπ
    simpa using this
  · intro π _; simp [mul_assoc]
  · intro π _; simp [mul_assoc]
  · intro π _; simp [mul_assoc]

lemma momentObs_commute (d m k k' : ℕ) : Commute (momentObs d m k) (momentObs d m k') := by
  conv_rhs => unfold momentObs
  apply Commute.smul_right
  apply Commute.sum_right
  intro π _
  exact (permMatrix_commute_momentObs d m k π).symm

end perm

end C57

namespace C57

/-! ### Products of commuting spectral projectors -/

section weights

variable {N : Type} [Fintype N] [DecidableEq N]

/-- An orthogonal projector (Hermitian idempotent). -/
def OP (E : Matrix N N ℂ) : Prop := E.IsHermitian ∧ E * E = E

lemma list_prod_OP (l : List (Matrix N N ℂ)) (hl : ∀ E ∈ l, OP E)
    (hc : l.Pairwise Commute) : OP l.prod := by
  induction l with
  | nil => exact ⟨Matrix.isHermitian_one, by simp⟩
  | cons E l ih =>
    rw [List.prod_cons]
    have hE := hl E List.mem_cons_self
    have hl' := ih (fun F hF => hl F (List.mem_cons_of_mem _ hF)) (List.pairwise_cons.mp hc).2
    have hcomm : Commute E l.prod :=
      Commute.list_prod_right _ _ (fun F hF => (List.pairwise_cons.mp hc).1 F hF)
    refine ⟨?_, ?_⟩
    · unfold Matrix.IsHermitian
      rw [Matrix.conjTranspose_mul, hl'.1.eq, hE.1.eq]
      exact hcomm.eq.symm
    · calc E * l.prod * (E * l.prod) = E * (l.prod * E) * l.prod := by
            simp only [Matrix.mul_assoc]
        _ = E * (E * l.prod) * l.prod := by rw [hcomm.eq]
        _ = (E * E) * (l.prod * l.prod) := by simp only [Matrix.mul_assoc]
        _ = E * l.prod := by rw [hE.2, hl'.2]

lemma rtr_OP_nonneg {E T : Matrix N N ℂ} (hE : OP E) (hT : T.PosSemidef) : 0 ≤ rtr (E * T) := by
  have h1 : (E * T).trace = (Eᴴ * T * E).trace := by
    rw [hE.1.eq, Matrix.trace_mul_comm (E * T) E, ← Matrix.mul_assoc, hE.2]
  have h2 := (hT.conjTranspose_mul_mul_same E).trace_nonneg
  rw [rtr, h1]
  exact (Complex.nonneg_iff.mp h2).1

/-- The joint-measurement weights of the moment law are nonnegative. -/
lemma weight_nonneg (d m K : ℕ) (ks : Fin K → ℕ) (x : Fin K → ℝ)
    {T : Matrix (Fin m → Fin d) (Fin m → Fin d) ℂ} (hT : T.PosSemidef) :
    0 ≤ rtr ((List.ofFn fun i => specProj (momentObs d m (ks i)) (x i)).prod * T) := by
  apply rtr_OP_nonneg _ hT
  apply list_prod_OP
  · intro E hE
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hE
    exact ⟨specProj_herm (momentObs_herm d m (ks i)) (x i),
      specProj_idem (momentObs_herm d m (ks i)) (x i)⟩
  · rw [List.pairwise_ofFn]
    intro i j _
    have h1 := specProj_commute (momentObs_herm d m (ks i)) (momentObs_commute d m (ks i) (ks j))
      (x i)
    have h2 := specProj_commute (momentObs_herm d m (ks j)) h1.symm (x j)
    exact h2.symm

end weights

/-! ### Multilinear expansion of ordered products over a box -/

section multilin

variable {N : Type} [Fintype N] [DecidableEq N]

lemma sum_piFinset_succ {M : Type*} [AddCommMonoid M] {K : ℕ} (S : Fin (K + 1) → Finset ℝ)
    (F : (Fin (K + 1) → ℝ) → M) :
    ∑ x ∈ Fintype.piFinset S, F x =
      ∑ y ∈ S 0, ∑ z ∈ Fintype.piFinset (fun i => S i.succ), F (Fin.cons y z) := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun x => (x 0, Fin.tail x)) (fun p => Fin.cons p.1 p.2) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Fintype.mem_piFinset] at hx
    simp only [Finset.mem_product, Fintype.mem_piFinset, Fin.tail]
    exact ⟨hx 0, fun i => hx i.succ⟩
  · intro p hp
    simp only [Finset.mem_product, Fintype.mem_piFinset] at hp
    simp only [Fintype.mem_piFinset]
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using hp.1
    · simpa using hp.2 j
  · intro x _
    simp
  · intro p _
    simp
  · intro x _
    simp

lemma sum_listProd {K : ℕ} (S : Fin K → Finset ℝ) (A : Fin K → ℝ → Matrix N N ℂ) :
    ∑ x ∈ Fintype.piFinset S, (List.ofFn fun i => A i (x i)).prod =
      (List.ofFn fun i => ∑ y ∈ S i, A i y).prod := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_piFinset_succ, List.ofFn_succ, List.prod_cons, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← ih (fun i => S i.succ) (fun i => A i.succ), Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [List.ofFn_succ, List.prod_cons]
    simp

lemma ofFn_prod_single {K : ℕ} (i₀ : Fin K) (B : Matrix N N ℂ) :
    (List.ofFn fun i => if i = i₀ then B else 1).prod = B := by
  induction K with
  | zero => exact i₀.elim0
  | succ K ih =>
    rw [List.ofFn_succ, List.prod_cons]
    refine Fin.cases ?_ (fun j => ?_) i₀
    · simp only [if_true]
      have : (List.ofFn fun i : Fin K => if i.succ = (0 : Fin (K + 1)) then B else 1) =
          List.ofFn fun _ : Fin K => (1 : Matrix N N ℂ) := by
        simp [Fin.succ_ne_zero]
      rw [this, List.ofFn_const, List.prod_replicate, one_pow, Matrix.mul_one]
    · rw [if_neg (Fin.succ_ne_zero j).symm, Matrix.one_mul]
      have : (List.ofFn fun i : Fin K => if i.succ = j.succ then B else 1) =
          List.ofFn fun i : Fin K => if i = j then B else 1 := by
        congr 1
        funext i
        simp only [Fin.succ_inj]
      rw [this, ih]

end multilin

end C57

namespace C57

/-! ### The moment law as a finite atomic measure -/

section law

variable {d K : ℕ}

/-- `t = tr(PρP)` lies in `[0, 1]` and `tr(PρP) = t` as a complex number. -/
lemma trace_facts {ρ P : Matrix (Fin d) (Fin d) ℂ} (hρ : QAlgorithms.IsDensityMatrix ρ)
    (hP : IsProjector P) :
    0 ≤ rtr (P * ρ * P) ∧ rtr (P * ρ * P) ≤ 1 ∧ (P * ρ * P).trace = ((rtr (P * ρ * P) : ℝ) : ℂ) := by
  have hPh : Pᴴ = P := hP.1
  have hQh : (1 - P)ᴴ = 1 - P := by rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPh]
  have hA := hρ.1.conjTranspose_mul_mul_same P
  have hB := hρ.1.conjTranspose_mul_mul_same (1 - P)
  rw [hPh] at hA
  rw [hQh] at hB
  have hsum : (P * ρ * P).trace + ((1 - P) * ρ * (1 - P)).trace = ρ.trace := by
    have hPP : P * P = P := hP.2
    rw [Matrix.trace_mul_comm (P * ρ) P, ← Matrix.mul_assoc, hPP,
      Matrix.trace_mul_comm ((1 - P) * ρ) (1 - P), ← Matrix.mul_assoc,
      show (1 - P) * (1 - P) = 1 - P by rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub,
        Matrix.mul_one, hPP, sub_self, sub_zero], ← Matrix.trace_add, ← Matrix.add_mul,
      add_sub_cancel, Matrix.one_mul]
  have h1 := Complex.nonneg_iff.mp hA.trace_nonneg
  have h2 := Complex.nonneg_iff.mp hB.trace_nonneg
  have hre := congrArg Complex.re hsum
  rw [Complex.add_re, hρ.2, Complex.one_re] at hre
  refine ⟨h1.1, by unfold rtr; linarith [h2.1], ?_⟩
  apply Complex.ext
  · simp [rtr]
  · simpa [rtr] using h1.2.symm

/-- The binomial weights. -/
def bw (n m : ℕ) (t : ℝ) : ℝ := (n.choose m : ℝ) * t ^ m * (1 - t) ^ (n - m)

lemma bw_nonneg (n m : ℕ) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : 0 ≤ bw n m t := by
  unfold bw
  have : 0 ≤ 1 - t := by linarith
  positivity

lemma bw_sum (n : ℕ) (t : ℝ) : ∑ m ∈ Finset.range (n + 1), bw n m t = 1 := by
  have h := (add_pow t (1 - t) n).symm
  rw [add_sub_cancel, one_pow] at h
  rw [← h]
  refine Finset.sum_congr rfl fun m _ => ?_
  unfold bw
  ring

/-- The weights of the moment law sum to one over every box of eigenvalues. -/
lemma weights_sum (m : ℕ) (ks : Fin K → ℕ) (T : Matrix (Fin m → Fin d) (Fin m → Fin d) ℂ) :
    ∑ x ∈ Fintype.piFinset (fun i => eigvals (momentObs d m (ks i))),
        rtr ((List.ofFn fun i => specProj (momentObs d m (ks i)) (x i)).prod * T) = rtr T := by
  have h := sum_listProd (fun i => eigvals (momentObs d m (ks i)))
    (fun i y => specProj (momentObs d m (ks i)) y)
  simp only [specProj_sum (momentObs_herm d m _), List.ofFn_const, List.prod_replicate,
    one_pow] at h
  have h2 : ∑ x ∈ Fintype.piFinset (fun i => eigvals (momentObs d m (ks i))),
      rtr ((List.ofFn fun i => specProj (momentObs d m (ks i)) (x i)).prod * T) =
      rtr ((∑ x ∈ Fintype.piFinset (fun i => eigvals (momentObs d m (ks i))),
        (List.ofFn fun i => specProj (momentObs d m (ks i)) (x i)).prod) * T) := by
    rw [Finset.sum_mul, rtr, Matrix.trace_sum, Complex.re_sum]
    rfl
  rw [h2, h, Matrix.one_mul]

/-- The fibre of the weights over one coordinate is the single-observable weight. -/
lemma weights_fiber (m : ℕ) (ks : Fin K → ℕ) (T : Matrix (Fin m → Fin d) (Fin m → Fin d) ℂ)
    (i₀ : Fin K) (y : ℝ) (hy : y ∈ eigvals (momentObs d m (ks i₀))) :
    ∑ x ∈ (Fintype.piFinset (fun i => eigvals (momentObs d m (ks i)))).filter (fun x => x i₀ = y),
        rtr ((List.ofFn fun i => specProj (momentObs d m (ks i)) (x i)).prod * T) =
      rtr (specProj (momentObs d m (ks i₀)) y * T) := by
  set S := fun i => eigvals (momentObs d m (ks i))
  set A := fun i z => specProj (momentObs d m (ks i)) z
  let A' : Fin K → ℝ → Matrix (Fin m → Fin d) (Fin m → Fin d) ℂ :=
    fun i z => if i = i₀ then (if z = y then A i z else 0) else A i z
  have hfib : ∑ x ∈ (Fintype.piFinset S).filter (fun x => x i₀ = y),
      (List.ofFn fun i => A i (x i)).prod =
      ∑ x ∈ Fintype.piFinset S, (List.ofFn fun i => A' i (x i)).prod := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x i₀ = y
    · rw [if_pos hx]
      congr 1
      congr 1
      funext i
      simp only [A']
      by_cases hi : i = i₀
      · subst hi; simp [hx]
      · simp [hi]
    · rw [if_neg hx]
      symm
      apply List.prod_eq_zero
      rw [List.mem_ofFn]
      exact ⟨i₀, by simp [A', hx]⟩
  have hsum : (List.ofFn fun i => ∑ z ∈ S i, A' i z).prod = A i₀ y := by
    have : (fun i => ∑ z ∈ S i, A' i z) = fun i => if i = i₀ then A i₀ y else 1 := by
      funext i
      by_cases hi : i = i₀
      · subst hi
        simp only [A', if_true]
        rw [Finset.sum_ite_eq' (S i) y, if_pos hy]
      · simp only [A', if_neg hi]
        exact specProj_sum (momentObs_herm d m (ks i))
    rw [this, ofFn_prod_single]
  have h2 : ∑ x ∈ (Fintype.piFinset S).filter (fun x => x i₀ = y),
      rtr ((List.ofFn fun i => A i (x i)).prod * T) =
      rtr ((∑ x ∈ (Fintype.piFinset S).filter (fun x => x i₀ = y),
        (List.ofFn fun i => A i (x i)).prod) * T) := by
    rw [Finset.sum_mul, rtr, Matrix.trace_sum, Complex.re_sum]
    rfl
  change ∑ x ∈ (Fintype.piFinset S).filter (fun x => x i₀ = y),
      rtr ((List.ofFn fun i => A i (x i)).prod * T) = rtr (A i₀ y * T)
  rw [h2, hfib, sum_listProd, hsum]

end law

end C57

namespace C57

section law2

variable {d K : ℕ}

lemma tau_psd {ρ P : Matrix (Fin d) (Fin d) ℂ} (hρ : QAlgorithms.IsDensityMatrix ρ)
    (hP : IsProjector P) : ((((rtr (P * ρ * P) : ℝ) : ℂ)⁻¹) • (P * ρ * P)).PosSemidef := by
  have hA := hρ.1.conjTranspose_mul_mul_same P
  rw [show Pᴴ = P from hP.1] at hA
  apply hA.smul
  rw [← Complex.ofReal_inv]
  exact Complex.zero_le_real.mpr (inv_nonneg.mpr (trace_facts hρ hP).1)

lemma momentLaw_apply (n : ℕ) (ks : Fin K → ℕ) (ρ P : Matrix (Fin d) (Fin d) ℂ)
    (E : Set (Fin K → ℝ)) :
    momentLaw n ks ρ P E = ∑ m ∈ Finset.range (n + 1), ENNReal.ofReal (bw n m (rtr (P * ρ * P))) *
      ∑ x ∈ Fintype.piFinset (fun i => eigvals (momentObs d m (ks i))),
        ENNReal.ofReal (rtr ((List.ofFn fun i => specProj (momentObs d m (ks i)) (x i)).prod *
            tensorPower m ((((rtr (P * ρ * P) : ℝ) : ℂ)⁻¹) • (P * ρ * P)))) *
          E.indicator 1 (fun i => if ks i ≤ m then
            x i * (m.descFactorial (ks i) : ℝ) / (n.descFactorial (ks i) : ℝ) else 0) := by
  simp only [momentLaw, Measure.coe_finset_sum, Finset.sum_apply, Measure.smul_apply,
    Measure.dirac_apply, smul_eq_mul, Finset.mul_sum, bw]

lemma sum_fin_one {M : Type*} [AddCommMonoid M] (S : Finset ℝ) (F : ℝ → M) :
    ∑ x ∈ Fintype.piFinset (fun _ : Fin 1 => S), F (x 0) = ∑ y ∈ S, F y := by
  refine Finset.sum_nbij' (fun x => x 0) (fun y => fun _ => y) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    exact Fintype.mem_piFinset.mp hx 0
  · intro y hy
    exact Fintype.mem_piFinset.mpr fun _ => hy
  · intro x _
    funext i
    rw [Subsingleton.elim i 0]
  · intro y _
    rfl
  · intro x _
    rfl

open Classical in
lemma marginal (n : ℕ) (ks : Fin K → ℕ) {ρ P : Matrix (Fin d) (Fin d) ℂ}
    (hρ : QAlgorithms.IsDensityMatrix ρ) (hP : IsProjector P) (i₀ : Fin K) (Q : ℝ → Prop) :
    momentLaw n ks ρ P {p | Q (p i₀)} = momentLaw n (fun _ : Fin 1 => ks i₀) ρ P {q | Q (q 0)} := by
  rw [momentLaw_apply, momentLaw_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  set T := tensorPower m ((((rtr (P * ρ * P) : ℝ) : ℂ)⁻¹) • (P * ρ * P)) with hTdef
  have hT : T.PosSemidef := tensorPower_psd (tau_psd hρ hP)
  set f : ℝ → ℝ := fun y => if ks i₀ ≤ m then
    y * (m.descFactorial (ks i₀) : ℝ) / (n.descFactorial (ks i₀) : ℝ) else 0 with hf
  have hL : ∀ x : Fin K → ℝ, ({p | Q (p i₀)} : Set (Fin K → ℝ)).indicator 1
      (fun i => if ks i ≤ m then x i * (m.descFactorial (ks i) : ℝ) / (n.descFactorial (ks i) : ℝ)
        else 0) = if Q (f (x i₀)) then (1 : ENNReal) else 0 := by
    intro x
    simp only [Set.indicator, Set.mem_setOf_eq, Pi.one_apply, hf]
  have hR : ∀ x : Fin 1 → ℝ, ({q | Q (q 0)} : Set (Fin 1 → ℝ)).indicator 1
      (fun i => if ks i₀ ≤ m then x i * (m.descFactorial (ks i₀) : ℝ) /
        (n.descFactorial (ks i₀) : ℝ) else 0) = if Q (f (x 0)) then (1 : ENNReal) else 0 := by
    intro x
    simp only [Set.indicator, Set.mem_setOf_eq, Pi.one_apply, hf]
  trans ∑ y ∈ eigvals (momentObs d m (ks i₀)),
      ENNReal.ofReal (rtr (specProj (momentObs d m (ks i₀)) y * T)) *
        (if Q (f y) then (1 : ENNReal) else 0)
  · rw [Finset.sum_congr rfl (fun x _ => by rw [hL x])]
    have hmaps : ∀ x ∈ Fintype.piFinset (fun i => eigvals (momentObs d m (ks i))),
        x i₀ ∈ eigvals (momentObs d m (ks i₀)) := fun x hx => Fintype.mem_piFinset.mp hx i₀
    have hfw := Finset.sum_fiberwise_of_maps_to hmaps (fun x : Fin K → ℝ =>
      ENNReal.ofReal (rtr ((List.ofFn fun i => specProj (momentObs d m (ks i)) (x i)).prod * T)) *
        (if Q (f (x i₀)) then (1 : ENNReal) else 0))
    rw [← hfw]
    refine Finset.sum_congr rfl fun y hy => ?_
    have hfil : ∀ x ∈ (Fintype.piFinset (fun i => eigvals (momentObs d m (ks i)))).filter
        (fun x => x i₀ = y),
        ENNReal.ofReal (rtr ((List.ofFn fun i => specProj (momentObs d m (ks i)) (x i)).prod * T)) *
          (if Q (f (x i₀)) then (1 : ENNReal) else 0) =
        ENNReal.ofReal (rtr ((List.ofFn fun i => specProj (momentObs d m (ks i)) (x i)).prod * T)) *
          (if Q (f y) then (1 : ENNReal) else 0) := by
      intro x hx
      rw [(Finset.mem_filter.mp hx).2]
    rw [Finset.sum_congr rfl hfil, ← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg
      (fun x _ => weight_nonneg d m K ks x hT), weights_fiber m ks T i₀ y hy]
  · rw [← sum_fin_one (eigvals (momentObs d m (ks i₀)))
      (fun y => ENNReal.ofReal (rtr (specProj (momentObs d m (ks i₀)) y * T)) *
        (if Q (f y) then (1 : ENNReal) else 0))]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hR x]
    simp

lemma rtr_tensor_tau {ρ P : Matrix (Fin d) (Fin d) ℂ} (hρ : QAlgorithms.IsDensityMatrix ρ)
    (hP : IsProjector P) (m : ℕ) :
    rtr (tensorPower m ((((rtr (P * ρ * P) : ℝ) : ℂ)⁻¹) • (P * ρ * P))) =
      (((((rtr (P * ρ * P) : ℝ) : ℂ)⁻¹) * ((rtr (P * ρ * P) : ℝ) : ℂ)) ^ m).re := by
  obtain ⟨-, -, htr⟩ := trace_facts hρ hP
  have h : (tensorPower m ((((rtr (P * ρ * P) : ℝ) : ℂ)⁻¹) • (P * ρ * P))).trace =
      ((((rtr (P * ρ * P) : ℝ) : ℂ)⁻¹) * ((rtr (P * ρ * P) : ℝ) : ℂ)) ^ m := by
    rw [tensorPower_trace, Matrix.trace_smul, htr, smul_eq_mul]
  exact congrArg Complex.re h

lemma bw_mul_rtr {ρ P : Matrix (Fin d) (Fin d) ℂ} (hρ : QAlgorithms.IsDensityMatrix ρ)
    (hP : IsProjector P) (n m : ℕ) :
    bw n m (rtr (P * ρ * P)) * rtr (tensorPower m ((((rtr (P * ρ * P) : ℝ) : ℂ)⁻¹) • (P * ρ * P)))
      = bw n m (rtr (P * ρ * P)) := by
  rw [rtr_tensor_tau hρ hP]
  generalize rtr (P * ρ * P) = t
  by_cases ht : t = 0
  · subst ht
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm; simp
    · have hb : bw n m 0 = 0 := by
        rw [bw, zero_pow hm.ne']; ring
      rw [hb, zero_mul]
  · have h1 : (((t : ℝ) : ℂ)⁻¹) * ((t : ℝ) : ℂ) = 1 := by
      rw [inv_mul_cancel₀]
      exact_mod_cast ht
    rw [h1, one_pow, Complex.one_re, mul_one]

lemma momentLaw_univ (n : ℕ) (ks : Fin K → ℕ) {ρ P : Matrix (Fin d) (Fin d) ℂ}
    (hρ : QAlgorithms.IsDensityMatrix ρ) (hP : IsProjector P) :
    momentLaw n ks ρ P Set.univ = 1 := by
  obtain ⟨ht0, ht1, -⟩ := trace_facts hρ hP
  rw [momentLaw_apply]
  simp only [Set.indicator_univ, Pi.one_apply, mul_one]
  have key : ∀ m ∈ Finset.range (n + 1), ENNReal.ofReal (bw n m (rtr (P * ρ * P))) *
      ∑ x ∈ Fintype.piFinset (fun i => eigvals (momentObs d m (ks i))),
        ENNReal.ofReal (rtr ((List.ofFn fun i => specProj (momentObs d m (ks i)) (x i)).prod *
          tensorPower m ((((rtr (P * ρ * P) : ℝ) : ℂ)⁻¹) • (P * ρ * P)))) =
      ENNReal.ofReal (bw n m (rtr (P * ρ * P))) := by
    intro m _
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => weight_nonneg d m K ks x
      (tensorPower_psd (tau_psd hρ hP))), weights_sum, ← ENNReal.ofReal_mul
      (bw_nonneg n m ht0 ht1), bw_mul_rtr hρ hP]
  rw [Finset.sum_congr rfl key, ← ENNReal.ofReal_sum_of_nonneg
    (fun m _ => bw_nonneg n m ht0 ht1), bw_sum, ENNReal.ofReal_one]

lemma momentLaw_prob (n : ℕ) (ks : Fin K → ℕ) {ρ P : Matrix (Fin d) (Fin d) ℂ}
    (hρ : QAlgorithms.IsDensityMatrix ρ) (hP : IsProjector P) :
    IsProbabilityMeasure (momentLaw n ks ρ P) :=
  ⟨momentLaw_univ n ks hρ hP⟩

end law2

end C57

namespace C57

section law3

variable {d K : ℕ}

lemma momentLaw_eq_atoms (n : ℕ) (ks : Fin K → ℕ) (ρ P : Matrix (Fin d) (Fin d) ℂ)
    (h0 : 0 ≤ rtr (P * ρ * P)) (h1 : rtr (P * ρ * P) ≤ 1) :
    momentLaw n ks ρ P = atoms ((Finset.range (n + 1)).sigma
        (fun m => Fintype.piFinset (fun i => eigvals (momentObs d m (ks i)))))
      (fun p => bw n p.1 (rtr (P * ρ * P)) *
        rtr ((List.ofFn fun i => specProj (momentObs d p.1 (ks i)) (p.2 i)).prod *
          tensorPower p.1 ((((rtr (P * ρ * P) : ℝ) : ℂ)⁻¹) • (P * ρ * P))))
      (fun p => fun i => if ks i ≤ p.1 then
        p.2 i * (p.1.descFactorial (ks i) : ℝ) / (n.descFactorial (ks i) : ℝ) else 0) := by
  simp only [momentLaw, atoms]
  rw [Finset.sum_sigma]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [smul_smul, ← ENNReal.ofReal_mul (by simpa only [bw] using bw_nonneg n m h0 h1)]
  rfl

/-- Chebyshev's inequality for every coordinate of the moment law. -/
lemma cheb_law (n : ℕ) (ks : Fin K → ℕ) {ρ P : Matrix (Fin d) (Fin d) ℂ}
    (hρ : QAlgorithms.IsDensityMatrix ρ) (hP : IsProjector P) (i : Fin K) (e b : ℝ)
    (hb : 0 < b) (he : e = ∫ q, q i ∂(momentLaw n ks ρ P)) :
    momentLaw n ks ρ P {p | b < |p i - e|} ≤
      ENNReal.ofReal (ProbabilityTheory.variance (fun q => q i) (momentLaw n ks ρ P) / b ^ 2) := by
  obtain ⟨h0, h1, -⟩ := trace_facts hρ hP
  have hc : ∀ p ∈ (Finset.range (n + 1)).sigma
      (fun m => Fintype.piFinset (fun i => eigvals (momentObs d m (ks i)))),
      0 ≤ bw n p.1 (rtr (P * ρ * P)) *
        rtr ((List.ofFn fun i => specProj (momentObs d p.1 (ks i)) (p.2 i)).prod *
          tensorPower p.1 ((((rtr (P * ρ * P) : ℝ) : ℂ)⁻¹) • (P * ρ * P))) := by
    intro p _
    exact mul_nonneg (bw_nonneg n p.1 h0 h1)
      (weight_nonneg d p.1 K ks p.2 (tensorPower_psd (tau_psd hρ hP)))
  rw [he, momentLaw_eq_atoms n ks ρ P h0 h1]
  refine (atoms_cheb _ _ hc _ (fun q : Fin K → ℝ => q i) _ b hb).trans ?_
  rw [atoms_variance _ _ hc _ (fun q : Fin K → ℝ => q i)]

/-! ### Traces of powers -/

def orderIndex (d : ℕ) : Fin d ≃ Fin d :=
  (finCongr (Fintype.card_fin d).symm).trans (Fintype.equivOfCardEq (Fintype.card_fin _))

lemma spec_ordered {A : Matrix (Fin d) (Fin d) ℂ} (h : A.IsHermitian) (i : Fin d) :
    spec A i = h.eigenvalues (orderIndex d i) := by
  rw [spec, dif_pos h]
  simp [Matrix.IsHermitian.eigenvalues, orderIndex]

lemma cfc_id' {N : Type} [Fintype N] [DecidableEq N] {A : Matrix N N ℂ} (h : A.IsHermitian) :
    h.cfc (fun t => t) = A := by
  conv_rhs => rw [h.spectral_theorem]
  rfl

lemma pow_eq_cfc {N : Type} [Fintype N] [DecidableEq N] {A : Matrix N N ℂ} (h : A.IsHermitian)
    (j : ℕ) : A ^ j = h.cfc (fun t => t ^ j) := by
  induction j with
  | zero => rw [pow_zero, ← cfc_one' h]; congr 1
  | succ j ih =>
    rw [pow_succ, ih]
    have e : h.cfc (fun t => t ^ j) * A = h.cfc (fun t => t ^ j) * h.cfc (fun t => t) := by
      rw [cfc_id' h]
    rw [e, cfc_mul']
    congr 1

lemma trace_cfc {N : Type} [Fintype N] [DecidableEq N] {A : Matrix N N ℂ} (h : A.IsHermitian)
    (f : ℝ → ℝ) : (h.cfc f).trace = ∑ l, ((f (h.eigenvalues l) : ℝ) : ℂ) := by
  rw [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  have hU : star (h.eigenvectorUnitary : Matrix N N ℂ) * (h.eigenvectorUnitary : Matrix N N ℂ) = 1 :=
    Unitary.coe_star_mul_self _
  rw [hU, Matrix.one_mul, Matrix.trace_diagonal]
  rfl

/-- `tr(A^j) ≤ d·B^j` for a positive semidefinite `A` with eigenvalues at most `B`. -/
lemma rtr_pow_le {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosSemidef) {B : ℝ}
    (hB : ∀ i, spec A i ≤ B) (j : ℕ) : rtr (A ^ j) ≤ d * B ^ j := by
  have h := hA.isHermitian
  rw [rtr, pow_eq_cfc h, trace_cfc, Complex.re_sum]
  simp only [Complex.ofReal_re]
  have hle : ∀ l, h.eigenvalues l ^ j ≤ B ^ j := by
    intro l
    have h1 : h.eigenvalues l ≤ B := by
      have := hB ((orderIndex d).symm l)
      rwa [spec_ordered h, Equiv.apply_symm_apply] at this
    exact pow_le_pow_left₀ (hA.eigenvalues_nonneg l) h1 j
  calc ∑ l, h.eigenvalues l ^ j ≤ ∑ _l : Fin d, B ^ j := Finset.sum_le_sum fun l _ => hle l
    _ = d * B ^ j := by simp

end law3

end C57

namespace C57

/-! ### Arithmetic for one coordinate -/

lemma rpow_half_sq {x : ℝ} (hx : 0 ≤ x) (k : ℕ) : (x ^ ((k : ℝ) / 2)) ^ 2 = x ^ k := by
  rw [← Real.rpow_natCast (x ^ ((k : ℝ) / 2)) 2, ← Real.rpow_mul hx]
  rw [show (k : ℝ) / 2 * ((2 : ℕ) : ℝ) = (k : ℝ) by push_cast; ring, Real.rpow_natCast]

lemma coord_bound (d n k K : ℕ) (B ε : ℝ) (hB0 : 0 < B) (hε0 : 0 < ε) (hd : 1 ≤ d)
    (hn : (10 ^ 4 : ℝ) * d / (B * ε ^ 2) ≤ n) (hk1 : 1 ≤ k) (hkK : k ≤ K) (V tr : ℝ)
    (htr : tr ≤ d * B ^ (2 * k - 1))
    (hV : V ≤ 100 * 2 ^ (6 * k) * (k : ℝ) ^ (8 * k) / (n : ℝ) ^ k +
      100 * 2 ^ (6 * k) * (k : ℝ) ^ (8 * k) / n * tr) :
    V / (2 ^ (3 * K) * (K : ℝ) ^ (5 * K) *
      (B ^ ((k : ℝ) / 2) * ε ^ k / (d : ℝ) ^ ((k : ℝ) / 2) + B ^ k * ε)) ^ 2 ≤ 1 / (100 * K) := by
  have hD : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hD0 : (0 : ℝ) < d := by linarith
  have hBe : 0 < B * ε ^ 2 := by positivity
  have hN0 : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hn
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast (le_trans hk1 hkK)
  set r := B * ε ^ 2 / (10 ^ 4 * d) with hr
  have hr0 : 0 < r := by positivity
  have hNr : 1 / (n : ℝ) ≤ r := by
    rw [hr, div_le_div_iff₀ hN0 (by positivity)]
    rw [div_le_iff₀ hBe] at hn
    linarith
  set A : ℝ := 2 ^ (6 * k) * (k : ℝ) ^ (8 * k) with hA
  have hA0 : 0 < A := by
    have : (0 : ℝ) < k := by exact_mod_cast hk1
    positivity
  set X := B ^ ((k : ℝ) / 2) * ε ^ k / (d : ℝ) ^ ((k : ℝ) / 2) with hX
  set Y := B ^ k * ε with hY
  have hX0 : 0 ≤ X := by positivity
  have hY0 : 0 ≤ Y := by positivity
  have hX2 : X ^ 2 = B ^ k * ε ^ (2 * k) / (d : ℝ) ^ k := by
    rw [hX, div_pow, mul_pow, rpow_half_sq hB0.le, rpow_half_sq hD0.le, ← pow_mul, mul_comm k 2]
  have hY2 : Y ^ 2 = B ^ (2 * k) * ε ^ 2 := by
    rw [hY, mul_pow, ← pow_mul, mul_comm k 2]
  -- first term
  have hT1 : 100 * 2 ^ (6 * k) * (k : ℝ) ^ (8 * k) / (n : ℝ) ^ k ≤ A / 100 * X ^ 2 := by
    have h1 : 1 / (n : ℝ) ^ k ≤ r ^ k := by
      rw [one_div, ← inv_pow, ← one_div]
      exact pow_le_pow_left₀ (by positivity) hNr k
    have h2 : r ^ k ≤ X ^ 2 / 10 ^ 4 := by
      rw [hX2, hr, div_pow, mul_pow, mul_pow, ← pow_mul, mul_comm 2 k]
      have h10 : (10 : ℝ) ^ 4 ≤ (10 ^ 4) ^ k := by
        calc (10 : ℝ) ^ 4 = (10 ^ 4) ^ 1 := by ring
          _ ≤ (10 ^ 4) ^ k := pow_le_pow_right₀ (by norm_num) hk1
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hpos : 0 ≤ B ^ k * ε ^ (k * 2) := by positivity
      calc B ^ k * ε ^ (k * 2) * 10 ^ 4 ≤ B ^ k * ε ^ (k * 2) * (10 ^ 4) ^ k :=
            mul_le_mul_of_nonneg_left h10 hpos
        _ = B ^ k * ε ^ (k * 2) / (d : ℝ) ^ k * ((10 ^ 4) ^ k * (d : ℝ) ^ k) := by
            field_simp
    calc 100 * 2 ^ (6 * k) * (k : ℝ) ^ (8 * k) / (n : ℝ) ^ k
        = 100 * A * (1 / (n : ℝ) ^ k) := by rw [hA]; ring
      _ ≤ 100 * A * (X ^ 2 / 10 ^ 4) := by
          apply mul_le_mul_of_nonneg_left (h1.trans h2); positivity
      _ = A / 100 * X ^ 2 := by ring
  -- second term
  have hT2 : 100 * 2 ^ (6 * k) * (k : ℝ) ^ (8 * k) / n * tr ≤ A / 100 * Y ^ 2 := by
    rcases le_or_gt tr 0 with htr0 | htr0
    · have : 100 * 2 ^ (6 * k) * (k : ℝ) ^ (8 * k) / n * tr ≤ 0 := by
        apply mul_nonpos_of_nonneg_of_nonpos _ htr0; positivity
      exact this.trans (by positivity)
    · have hBB : B * B ^ (2 * k - 1) = B ^ (2 * k) := by
        rw [← pow_succ']; congr 1; omega
      calc 100 * 2 ^ (6 * k) * (k : ℝ) ^ (8 * k) / n * tr
          = 100 * A * (1 / (n : ℝ)) * tr := by rw [hA]; ring
        _ ≤ 100 * A * r * (d * B ^ (2 * k - 1)) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left hNr (by positivity)) htr htr0.le
            positivity
        _ = A / 100 * (B * B ^ (2 * k - 1)) * ε ^ 2 := by
            rw [hr]; field_simp; ring
        _ = A / 100 * Y ^ 2 := by rw [hBB, hY2]; ring
  have hVle : V ≤ A / 100 * (X ^ 2 + Y ^ 2) := by linarith
  -- denominator
  set c : ℝ := 2 ^ (3 * K) * (K : ℝ) ^ (5 * K) with hc
  have hc0 : 0 < c := by positivity
  have hXY : 0 < X ^ 2 + Y ^ 2 := by
    have : 0 < Y := by positivity
    positivity
  have hden : c ^ 2 * (X ^ 2 + Y ^ 2) ≤ (c * (X + Y)) ^ 2 := by
    have : X ^ 2 + Y ^ 2 ≤ (X + Y) ^ 2 := by nlinarith
    calc c ^ 2 * (X ^ 2 + Y ^ 2) ≤ c ^ 2 * (X + Y) ^ 2 :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = (c * (X + Y)) ^ 2 := by ring
  have hAc : A ≤ c ^ 2 / K := by
    have hkK' : (k : ℝ) ≤ K := by exact_mod_cast hkK
    have hk0 : (0 : ℝ) ≤ k := by positivity
    have h1 : (2 : ℝ) ^ (6 * k) ≤ 2 ^ (6 * K) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : (k : ℝ) ^ (8 * k) ≤ (K : ℝ) ^ (8 * K) :=
      (pow_le_pow_left₀ hk0 hkK' _).trans (pow_le_pow_right₀ hK1 (by omega))
    have h3 : (K : ℝ) ≤ (K : ℝ) ^ (2 * K) := by
      calc (K : ℝ) = (K : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (K : ℝ) ^ (2 * K) := pow_le_pow_right₀ hK1 (by omega)
    rw [hc, le_div_iff₀ (by positivity), hA]
    calc 2 ^ (6 * k) * (k : ℝ) ^ (8 * k) * K ≤ 2 ^ (6 * K) * (K : ℝ) ^ (8 * K) * (K : ℝ) ^ (2 * K) := by
          apply mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3 (by positivity)
            (by positivity)
      _ = (2 ^ (3 * K) * (K : ℝ) ^ (5 * K)) ^ 2 := by
          rw [mul_pow, ← pow_mul, ← pow_mul, show 3 * K * 2 = 6 * K by ring,
            show 5 * K * 2 = 8 * K + 2 * K by ring, pow_add]
          ring
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc V * (100 * K) ≤ A / 100 * (X ^ 2 + Y ^ 2) * (100 * K) :=
        mul_le_mul_of_nonneg_right hVle (by positivity)
    _ = A * K * (X ^ 2 + Y ^ 2) := by ring
    _ ≤ c ^ 2 * (X ^ 2 + Y ^ 2) := by
        apply mul_le_mul_of_nonneg_right _ hXY.le
        rw [le_div_iff₀ (by positivity)] at hAc
        linarith
    _ ≤ (c * (X + Y)) ^ 2 := hden
    _ = 1 * (c * (X + Y)) ^ 2 := by ring

end C57

theorem solution :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (d : ℕ) (B ε : ℝ) (ρ P : Matrix (Fin d) (Fin d) ℂ) (n K : ℕ),
      0 < B → B < 1 → 0 < ε → ε < 1 → QAlgorithms.IsDensityMatrix ρ → IsProjector P →
      (∀ i, spec (P * ρ * P) i ≤ B) → C₀ * d / (B * ε ^ 2) ≤ n → 1 ≤ K →
      (K : ℝ) ≤ Real.sqrt n →
      momentLaw n (fun i : Fin K => i.val + 1) ρ P {p | ∀ i : Fin K,
        |p i - rtr ((P * ρ * P) ^ (i.val + 1))| ≤
          2 ^ (3 * K) * (K : ℝ) ^ (5 * K) *
            (B ^ (((i.val + 1 : ℕ) : ℝ) / 2) * ε ^ (i.val + 1) / (d : ℝ) ^ (((i.val + 1 : ℕ) : ℝ) / 2) +
              B ^ (i.val + 1) * ε)} ≥ ENNReal.ofReal 0.99 := by
  refine ⟨10 ^ 4, by norm_num, ?_⟩
  intro d B ε ρ P n K hB0 hB1 hε0 hε1 hρ hP hspec hn hK1 hKn
  have hd : 1 ≤ d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h
      exfalso
      have h2 := hρ.2
      simp [Matrix.trace] at h2
    · exact h
  have hpos : (0 : ℝ) < 10 ^ 4 * d / (B * ε ^ 2) := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    positivity
  have hnpos : 0 < n := by exact_mod_cast hpos.trans_le hn
  haveI := C57.momentLaw_prob n (fun i : Fin K => i.val + 1) hρ hP
  set b : Fin K → ℝ := fun i => 2 ^ (3 * K) * (K : ℝ) ^ (5 * K) *
    (B ^ (((i.val + 1 : ℕ) : ℝ) / 2) * ε ^ (i.val + 1) / (d : ℝ) ^ (((i.val + 1 : ℕ) : ℝ) / 2) +
      B ^ (i.val + 1) * ε) with hbdef
  set e : Fin K → ℝ := fun i => rtr ((P * ρ * P) ^ (i.val + 1)) with hedef
  have hσ : (P * ρ * P).PosSemidef := by
    have hA := hρ.1.conjTranspose_mul_mul_same P
    rwa [show Pᴴ = P from hP.1] at hA
  have hbad : ∀ i : Fin K, momentLaw n (fun i : Fin K => i.val + 1) ρ P {p | b i < |p i - e i|} ≤
      ENNReal.ofReal (1 / (100 * K)) := by
    intro i
    have hk1 : 1 ≤ i.val + 1 := by omega
    have hkK : i.val + 1 ≤ K := i.isLt
    have hkn : ((i.val + 1 : ℕ) : ℝ) ≤ Real.sqrt n := le_trans (by exact_mod_cast hkK) hKn
    have hkn' : i.val + 1 ≤ n := by
      have h1 : ((i.val + 1 : ℕ) : ℝ) ^ 2 ≤ n := by
        have h0 : (0 : ℝ) ≤ ((i.val + 1 : ℕ) : ℝ) := by positivity
        have := Real.le_sqrt h0 (Nat.cast_nonneg n) |>.mp hkn
        exact this
      have h2 : (i.val + 1) ^ 2 ≤ n := by exact_mod_cast h1
      nlinarith
    obtain ⟨hmean, hvar⟩ := lemma_5_6 d n (i.val + 1) ρ P hρ hP hk1
    have hm := hmean hkn'
    have hv := hvar hkn
    have hmarg := C57.marginal n (fun i : Fin K => i.val + 1) hρ hP i (fun y => b i < |y - e i|)
    have hset : {p : Fin K → ℝ | b i < |p i - e i|} = {p | (fun y => b i < |y - e i|) (p i)} := rfl
    rw [hset, hmarg]
    have hb : 0 < b i := by
      have : (0 : ℝ) < d := by exact_mod_cast hd
      simp only [hbdef]
      positivity
    have hcheb := C57.cheb_law n (fun _ : Fin 1 => i.val + 1) hρ hP 0 (e i) (b i) hb hm.symm
    refine hcheb.trans (ENNReal.ofReal_le_ofReal ?_)
    have htr : rtr ((P * ρ * P) ^ (2 * (i.val + 1) - 1)) ≤ d * B ^ (2 * (i.val + 1) - 1) :=
      C57.rtr_pow_le hσ hspec _
    exact C57.coord_bound d n (i.val + 1) K B ε hB0 hε0 hd hn hk1 hkK _ _ htr hv
  have hcompl : {p : Fin K → ℝ | ∀ i : Fin K, |p i - e i| ≤ b i}ᶜ ⊆
      ⋃ i : Fin K, {p | b i < |p i - e i|} := by
    intro p hp
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_forall, not_le] at hp
    simpa using hp
  have hU : momentLaw n (fun i : Fin K => i.val + 1) ρ P
      {p : Fin K → ℝ | ∀ i : Fin K, |p i - e i| ≤ b i}ᶜ ≤ ENNReal.ofReal (1 / 100) := by
    calc _ ≤ momentLaw n (fun i : Fin K => i.val + 1) ρ P (⋃ i : Fin K, {p | b i < |p i - e i|}) :=
          measure_mono hcompl
      _ ≤ ∑ i : Fin K, momentLaw n (fun i : Fin K => i.val + 1) ρ P {p | b i < |p i - e i|} :=
          measure_iUnion_fintype_le _ _
      _ ≤ ∑ _i : Fin K, ENNReal.ofReal (1 / (100 * K)) := Finset.sum_le_sum fun i _ => hbad i
      _ = ENNReal.ofReal (1 / 100) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hK0 : (0 : ℝ) < K := by exact_mod_cast hK1
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg K)]
          congr 1
          field_simp
  have h1 : (1 : ENNReal) ≤ momentLaw n (fun i : Fin K => i.val + 1) ρ P
      {p : Fin K → ℝ | ∀ i : Fin K, |p i - e i| ≤ b i} +
      momentLaw n (fun i : Fin K => i.val + 1) ρ P
        {p : Fin K → ℝ | ∀ i : Fin K, |p i - e i| ≤ b i}ᶜ := by
    rw [← C57.momentLaw_univ n (fun i : Fin K => i.val + 1) hρ hP, ← Set.union_compl_self
      {p : Fin K → ℝ | ∀ i : Fin K, |p i - e i| ≤ b i}]
    exact measure_union_le _ _
  have h2 : (1 : ENNReal) ≤ momentLaw n (fun i : Fin K => i.val + 1) ρ P
      {p : Fin K → ℝ | ∀ i : Fin K, |p i - e i| ≤ b i} + ENNReal.ofReal (1 / 100) :=
    h1.trans (add_le_add le_rfl hU)
  have h3 : ENNReal.ofReal 0.99 = 1 - ENNReal.ofReal (1 / 100) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]
    norm_num
  show ENNReal.ofReal 0.99 ≤ momentLaw n (fun i : Fin K => i.val + 1) ρ P
      {p : Fin K → ℝ | ∀ i : Fin K, |p i - e i| ≤ b i}
  rw [h3]
  exact tsub_le_iff_right.mpr h2
