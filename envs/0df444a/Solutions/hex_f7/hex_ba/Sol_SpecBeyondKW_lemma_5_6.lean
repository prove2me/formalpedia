-- Prove2me | solution 1 for SpecBeyondKW.lemma_5_6
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T08:19:51.253875+00:00
-- url     : https://prove2.me/submissions/ef4cb2e1-4fdc-451d-b0fd-4e1748d6cd44

import Mathlib
import Definitions.hex_ea.hex_97.Def_SpecBeyondKW_MomentEstimator
import Theorems.hex_6f.hex_8f.Thm_SpecBeyondKW_lemma_3_7
import Theorems.hex_83.hex_96.Thm_SpecBeyondKW_lemma_3_8
import Theorems.hex_f0.hex_77.Thm_SpecBeyondKW_lemma_3_9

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

namespace L56

open C57

/-! ### Reduction of permutation traces to a diagonal state -/

section classical

variable {a : Type} [Fintype a] [DecidableEq a]

lemma tensorPower_mul (m : ℕ) (A B : Matrix a a ℂ) :
    tensorPower m (A * B) = tensorPower m A * tensorPower m B := by
  ext i j
  simp only [tensorPower, Matrix.mul_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.prod_mul_distrib]

lemma tensorPower_conjTranspose (m : ℕ) (A : Matrix a a ℂ) :
    (tensorPower m A)ᴴ = tensorPower m Aᴴ := by
  ext i j
  simp [tensorPower, Matrix.conjTranspose_apply, star_prod]

lemma tensorPower_one (m : ℕ) : tensorPower m (1 : Matrix a a ℂ) = 1 := by
  ext i j
  simp only [tensorPower, Matrix.one_apply]
  by_cases h : i = j
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨t, ht⟩ : ∃ t, i t ≠ j t := by
      by_contra hc
      push Not at hc
      exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ t) (by simp [ht])

lemma permMatrix_tensorPower_comm (m : ℕ) (g : Equiv.Perm (Fin m)) (A : Matrix a a ℂ) :
    permMatrix (a := a) m g * tensorPower m A = tensorPower m A * permMatrix m g := by
  ext i j
  simp only [Matrix.mul_apply, permMatrix, tensorPower]
  rw [Finset.sum_eq_single (i ∘ g), Finset.sum_eq_single (j ∘ g.symm)]
  · simp only [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id, if_true, one_mul,
      mul_one]
    symm
    rw [← Equiv.prod_comp g]
    refine Finset.prod_congr rfl fun t _ => ?_
    simp
  · intro l _ hl
    rw [if_neg (fun h => hl h), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro l _ hl
    rw [if_neg, zero_mul]
    intro h
    apply hl
    rw [h]
    funext t
    simp
  · intro h; exact absurd (Finset.mem_univ _) h

/-- For a Hermitian `τ`, traces of permutation operators against `τ^{⊗m}` only depend on the
eigenvalues of `τ`. -/
lemma trace_perm_diag (m : ℕ) (g : Equiv.Perm (Fin m)) {τ : Matrix a a ℂ} (h : τ.IsHermitian) :
    (permMatrix (a := a) m g * tensorPower m τ).trace =
      (permMatrix (a := a) m g *
        tensorPower m (diagonal (fun i => ((h.eigenvalues i : ℝ) : ℂ)))).trace := by
  set U : Matrix a a ℂ := (h.eigenvectorUnitary : Matrix a a ℂ) with hU
  set D : Matrix a a ℂ := diagonal (fun i => ((h.eigenvalues i : ℝ) : ℂ)) with hD
  have hτ : τ = U * D * Uᴴ := by
    conv_lhs => rw [h.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply]
    rfl
  have hUU : Uᴴ * U = 1 := by
    have := Unitary.coe_star_mul_self h.eigenvectorUnitary
    simpa [Matrix.star_eq_conjTranspose] using this
  set V := tensorPower m U with hV
  have hVV : Vᴴ * V = 1 := by
    rw [hV, tensorPower_conjTranspose, ← tensorPower_mul, hUU, tensorPower_one]
  have hT : tensorPower m τ = V * tensorPower m D * Vᴴ := by
    rw [hτ, tensorPower_mul, tensorPower_mul, hV, tensorPower_conjTranspose]
  rw [hT, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc]
  have hc : Vᴴ * permMatrix m g = permMatrix m g * Vᴴ := by
    rw [hV, tensorPower_conjTranspose]
    exact (permMatrix_tensorPower_comm m g Uᴴ).symm
  rw [hc, Matrix.mul_assoc (permMatrix m g) Vᴴ V, hVV, Matrix.mul_one]

/-- The trace of a permutation operator against a diagonal tensor power. -/
lemma trace_perm_diagonal (m : ℕ) (g : Equiv.Perm (Fin m)) (q : a → ℂ) :
    (permMatrix (a := a) m g * tensorPower m (diagonal q)).trace =
      ∑ x : Fin m → a, if x ∘ g = x then ∏ t, q (x t) else 0 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, permMatrix]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single (x ∘ g)]
  · simp only [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id, if_true, one_mul]
    simp only [tensorPower, Matrix.diagonal_apply]
    split_ifs with hx
    · refine Finset.prod_congr rfl fun t _ => ?_
      have : x (g t) = x t := congrFun hx t
      simp [this]
    · obtain ⟨t, ht⟩ : ∃ t, x (g t) ≠ x t := by
        by_contra hc
        push Not at hc
        exact hx (funext hc)
      exact Finset.prod_eq_zero (Finset.mem_univ t) (by simp [ht])
  · intro l _ hl
    rw [if_neg, zero_mul]
    intro h
    apply hl
    rw [h]
    funext t
    simp
  · intro h; exact absurd (Finset.mem_univ _) h

end classical

end L56

namespace L56

open C57

/-! ### Sums over functions that are constant on a block -/

section blocks

variable {R : Type*} [CommSemiring R] {m d : ℕ}

lemma ite_prod_block (S : Finset (Fin m)) (q : Fin d → R) (x : Fin m → Fin d) (i : Fin d) :
    (if ∀ s ∈ S, x s = i then ∏ t, q (x t) else 0) =
      ∏ t, (if t ∈ S then (if x t = i then q (x t) else 0) else q (x t)) := by
  by_cases h : ∀ s ∈ S, x s = i
  · rw [if_pos h]
    refine Finset.prod_congr rfl fun t _ => ?_
    by_cases ht : t ∈ S
    · rw [if_pos ht, if_pos (h t ht)]
    · rw [if_neg ht]
  · rw [if_neg h]
    push Not at h
    obtain ⟨s, hs, hne⟩ := h
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ s) (by rw [if_pos hs, if_neg hne])

lemma sum_const_block (S : Finset (Fin m)) (hS : S.Nonempty) (q : Fin d → R) :
    ∑ x : Fin m → Fin d, (if ∀ s ∈ S, ∀ s' ∈ S, x s = x s' then ∏ t, q (x t) else 0) =
      (∑ i, q i ^ S.card) * (∑ i, q i) ^ (m - S.card) := by
  obtain ⟨s₀, hs₀⟩ := hS
  have key : ∀ x : Fin m → Fin d,
      (if ∀ s ∈ S, ∀ s' ∈ S, x s = x s' then ∏ t, q (x t) else 0) =
        ∑ i, (if ∀ s ∈ S, x s = i then ∏ t, q (x t) else 0) := by
    intro x
    by_cases h : ∀ s ∈ S, ∀ s' ∈ S, x s = x s'
    · rw [if_pos h, Finset.sum_eq_single (x s₀)]
      · rw [if_pos (fun s hs => h s hs s₀ hs₀)]
      · intro i _ hi
        rw [if_neg]
        intro h'
        exact hi (h' s₀ hs₀).symm
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · rw [if_neg h]
      symm
      apply Finset.sum_eq_zero
      intro i _
      rw [if_neg]
      intro h'
      exact h (fun s hs s' hs' => (h' s hs).trans (h' s' hs').symm)
  simp_rw [key, ite_prod_block]
  rw [Finset.sum_comm]
  have h2 : ∀ i : Fin d, ∑ x : Fin m → Fin d,
      ∏ t, (if t ∈ S then (if x t = i then q (x t) else 0) else q (x t)) =
        q i ^ S.card * (∑ j, q j) ^ (m - S.card) := by
    intro i
    rw [← Fintype.prod_sum (fun t y => if t ∈ S then (if y = i then q y else 0) else q y)]
    have h3 : ∀ t : Fin m, ∑ y, (if t ∈ S then (if y = i then q y else 0) else q y) =
        if t ∈ S then q i else ∑ j, q j := by
      intro t
      split_ifs with ht
      · rw [Finset.sum_ite_eq']; simp
      · rfl
    simp_rw [h3]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    congr 2
    · simp
    · rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
      simp
  simp_rw [h2]
  rw [← Finset.sum_mul]

end blocks

/-! ### `k`-cycles -/

section cycles

variable {m : ℕ}

lemma kCycles_isCycle {k : ℕ} (hk : 2 ≤ k) {π : Equiv.Perm (Fin m)} (hπ : π ∈ kCycles m k) :
    π.IsCycle ∧ π.support.card = k := by
  simp only [kCycles, Finset.mem_filter, Finset.mem_univ, true_and] at hπ
  rw [if_neg (by omega)] at hπ
  refine ⟨?_, ?_⟩
  · rw [← Equiv.Perm.card_cycleType_eq_one, hπ]; rfl
  · rw [← Equiv.Perm.sum_cycleType, hπ]; simp

/-- A function is invariant under a cycle iff it is constant on its support. -/
lemma comp_cycle_iff {d : ℕ} {π : Equiv.Perm (Fin m)} (hπ : π.IsCycle) (x : Fin m → Fin d) :
    x ∘ π = x ↔ ∀ s ∈ π.support, ∀ s' ∈ π.support, x s = x s' := by
  constructor
  · intro h s hs s' hs'
    have hsc := hπ.sameCycle (Equiv.Perm.mem_support.mp hs) (Equiv.Perm.mem_support.mp hs')
    obtain ⟨i, -, hi⟩ := hsc.exists_pow_eq'
    have hinv : ∀ n : ℕ, x ((π ^ n) s) = x s := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        have := congrFun h ((π ^ n) s)
        simp only [Function.comp_apply] at this
        rw [this, ih]
    rw [← hi, hinv i]
  · intro h
    funext t
    simp only [Function.comp_apply]
    by_cases ht : t ∈ π.support
    · exact h _ (Equiv.Perm.apply_mem_support.mpr ht) t ht
    · rw [Equiv.Perm.notMem_support.mp ht]

end cycles

end L56

namespace L56

open C57

section cyctrace

variable {m : ℕ}

lemma kCycles_one (m : ℕ) : kCycles m 1 = {1} := by
  ext π
  simp [kCycles]

lemma kCycles_nonempty {k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) : (kCycles m k).Nonempty := by
  rcases Nat.lt_or_ge k 2 with h | h
  · have : k = 1 := by omega
    subst this
    rw [kCycles_one]; exact Finset.singleton_nonempty _
  · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    refine ⟨(⟨k - 1, by omega⟩ : Fin (m' + 1)).cycleRange, ?_⟩
    simp only [kCycles, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [if_neg (by omega), Fin.cycleType_cycleRange]
    · congr 1; simp; omega
    · intro h0
      have := congrArg Fin.val h0
      simp at this
      omega

lemma permMatrix_one_eq {a : Type} [Fintype a] [DecidableEq a] (m : ℕ) :
    permMatrix (a := a) m 1 = 1 := by
  ext i j
  simp only [permMatrix, Matrix.one_apply]
  congr 1

/-- The trace of a `k`-cycle against `τ^{⊗m}`: `tr(τ^k) · (tr τ)^{m-k}`. -/
lemma trace_kcycle {d k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) {π : Equiv.Perm (Fin m)}
    (hπ : π ∈ kCycles m k) {τ : Matrix (Fin d) (Fin d) ℂ} (h : τ.IsHermitian) :
    (permMatrix (a := Fin d) m π * tensorPower m τ).trace =
      (∑ i, ((h.eigenvalues i : ℝ) : ℂ) ^ k) * (∑ i, ((h.eigenvalues i : ℝ) : ℂ)) ^ (m - k) := by
  rw [trace_perm_diag m π h, trace_perm_diagonal]
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · have hk1 : k = 1 := by omega
    subst hk1
    rw [kCycles_one, Finset.mem_singleton] at hπ
    subst hπ
    simp only [Equiv.Perm.coe_one, Function.comp_id, if_true, pow_one]
    rw [← Fintype.prod_sum (fun (_ : Fin m) (i : Fin d) => ((h.eigenvalues i : ℝ) : ℂ)),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_succ']
    congr 1
    omega
  · obtain ⟨hcyc, hcard⟩ := kCycles_isCycle hk2 hπ
    have hne : π.support.Nonempty := by
      rw [← Finset.card_pos, hcard]; omega
    have hcongr : ∀ x : Fin m → Fin d,
        (if x ∘ π = x then ∏ t, ((h.eigenvalues (x t) : ℝ) : ℂ) else 0) =
          (if ∀ s ∈ π.support, ∀ s' ∈ π.support, x s = x s' then
            ∏ t, ((h.eigenvalues (x t) : ℝ) : ℂ) else 0) := by
      intro x
      exact if_congr (comp_cycle_iff hcyc x) rfl rfl
    simp_rw [hcongr]
    convert sum_const_block π.support hne (fun i => ((h.eigenvalues i : ℝ) : ℂ)) using 1
    rw [hcard]

lemma sum_eig_pow {d : ℕ} {τ : Matrix (Fin d) (Fin d) ℂ} (h : τ.IsHermitian) (k : ℕ) :
    ∑ i, ((h.eigenvalues i : ℝ) : ℂ) ^ k = (τ ^ k).trace := by
  rw [pow_eq_cfc h, trace_cfc]
  push_cast
  rfl

lemma trace_momentObs {d k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) {τ : Matrix (Fin d) (Fin d) ℂ}
    (h : τ.IsHermitian) :
    (momentObs d m k * tensorPower m τ).trace = (τ ^ k).trace * τ.trace ^ (m - k) := by
  have hC := kCycles_nonempty hk hkm
  unfold momentObs
  rw [Matrix.smul_mul, Matrix.trace_smul, Finset.sum_mul, Matrix.trace_sum]
  rw [Finset.sum_congr rfl (fun π hπ => trace_kcycle hk hkm hπ h), Finset.sum_const, nsmul_eq_mul,
    smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hC.card_pos.ne'), one_mul,
    sum_eig_pow h]
  congr 2
  rw [h.trace_eq_sum_eigenvalues]
  rfl

end cyctrace

end L56

namespace L56

open C57

section mean

variable {d : ℕ}

lemma cfc_smul_real {N : Type} [Fintype N] [DecidableEq N] {M : Matrix N N ℂ} (h : M.IsHermitian)
    (r : ℝ) (f : ℝ → ℝ) : ((r : ℝ) : ℂ) • h.cfc f = h.cfc (fun t => r * f t) := by
  ext i j
  rw [Matrix.smul_apply, cfc_apply', cfc_apply', smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  push_cast
  ring

/-- `Σ_y f(y) E_y = f(M)` over the spectral projectors of a Hermitian `M`. -/
lemma specProj_weighted {N : Type} [Fintype N] [DecidableEq N] {M : Matrix N N ℂ}
    (h : M.IsHermitian) (f : ℝ → ℝ) :
    ∑ y ∈ eigvals M, ((f y : ℝ) : ℂ) • specProj M y = h.cfc f := by
  rw [eigvals, dif_pos h]
  simp_rw [specProj_eq h, cfc_smul_real h]
  rw [cfc_sum']
  apply cfc_congr'
  intro l
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp

/-- The inner (conditional) first and second moments of the single-order moment law. -/
lemma inner_moment {m n k : ℕ} (T : Matrix (Fin m → Fin d) (Fin m → Fin d) ℂ) (j : ℕ)
    (hj : 1 ≤ j) :
    ∑ x ∈ Fintype.piFinset (fun _ : Fin 1 => eigvals (momentObs d m k)),
        rtr ((List.ofFn fun i : Fin 1 => specProj (momentObs d m k) (x i)).prod * T) *
          (if k ≤ m then x 0 * (m.descFactorial k : ℝ) / (n.descFactorial k : ℝ) else 0) ^ j =
      ((m.descFactorial k : ℝ) / (n.descFactorial k : ℝ)) ^ j *
        rtr (momentObs d m k ^ j * T) := by
  have hO := momentObs_herm d m k
  have hone : ∀ x : Fin 1 → ℝ,
      (List.ofFn fun i : Fin 1 => specProj (momentObs d m k) (x i)).prod =
        specProj (momentObs d m k) (x 0) := by
    intro x; simp
  simp_rw [hone]
  rw [sum_fin_one (eigvals (momentObs d m k))
    (fun y => rtr (specProj (momentObs d m k) y * T) *
      (if k ≤ m then y * (m.descFactorial k : ℝ) / (n.descFactorial k : ℝ) else 0) ^ j)]
  by_cases hkm : k ≤ m
  · simp only [if_pos hkm]
    have hsum := specProj_weighted hO (fun t => t ^ j)
    rw [← pow_eq_cfc hO] at hsum
    rw [← hsum, Finset.sum_mul, rtr, Matrix.trace_sum, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    unfold rtr
    ring
  · simp only [if_neg hkm]
    have h0 : m.descFactorial k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
    simp [h0, zero_pow (show j ≠ 0 by omega)]

end mean

end L56

namespace L56

open C57

section meanthm

variable {d : ℕ}

lemma tau_pow_facts {ρ P : Matrix (Fin d) (Fin d) ℂ} (hρ : QAlgorithms.IsDensityMatrix ρ)
    (hP : IsProjector P) (k : ℕ) (hk : 1 ≤ k) :
    rtr ((((((rtr (P * ρ * P) : ℝ) : ℂ)⁻¹) • (P * ρ * P))) ^ k) * rtr (P * ρ * P) ^ k =
      rtr ((P * ρ * P) ^ k) := by
  obtain ⟨h0, -, htr⟩ := trace_facts hρ hP
  by_cases ht : rtr (P * ρ * P) = 0
  · have hσ0 : P * ρ * P = 0 := by
      have hA := hρ.1.conjTranspose_mul_mul_same P
      rw [show Pᴴ = P from hP.1] at hA
      apply (hA.trace_eq_zero_iff).mp
      rw [htr, ht]; simp
    rw [hσ0]
    simp [rtr, zero_pow (show k ≠ 0 by omega)]
  · have ht' : (P * ρ * P).trace.re ≠ 0 := ht
    rw [smul_pow, rtr, Matrix.trace_smul, smul_eq_mul, ← Complex.ofReal_inv, ← Complex.ofReal_pow,
      Complex.re_ofReal_mul]
    simp only [rtr]
    rw [inv_pow, mul_comm, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ht'), one_mul]

/-- For `m ≥ k`, the trace of the moment observable against `τ^{⊗m}` is `tr(τ^k)`. -/
lemma rtr_momentObs_tau {ρ P : Matrix (Fin d) (Fin d) ℂ} (hρ : QAlgorithms.IsDensityMatrix ρ)
    (hP : IsProjector P) {m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) :
    rtr (momentObs d m k * tensorPower m ((((rtr (P * ρ * P) : ℝ) : ℂ)⁻¹) • (P * ρ * P))) =
      rtr ((((((rtr (P * ρ * P) : ℝ) : ℂ)⁻¹) • (P * ρ * P))) ^ k) := by
  obtain ⟨-, -, htr⟩ := trace_facts hρ hP
  have hτ : ((((rtr (P * ρ * P) : ℝ) : ℂ)⁻¹) • (P * ρ * P)).IsHermitian := (tau_psd hρ hP).isHermitian
  rw [rtr, trace_momentObs hk hkm hτ, Matrix.trace_smul, htr, smul_eq_mul]
  by_cases ht : rtr (P * ρ * P) = 0
  · rw [ht]
    simp [rtr, zero_pow (show k ≠ 0 by omega)]
  · rw [inv_mul_cancel₀ (by exact_mod_cast ht), one_pow, mul_one]
    rfl

/-- **Unbiasedness** (first part of Lemma 5.6). -/
theorem mean_eq (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) {ρ P : Matrix (Fin d) (Fin d) ℂ}
    (hρ : QAlgorithms.IsDensityMatrix ρ) (hP : IsProjector P) :
    ∫ p, p 0 ∂(momentLaw n (fun _ : Fin 1 => k) ρ P) = rtr ((P * ρ * P) ^ k) := by
  obtain ⟨h0, h1, -⟩ := trace_facts hρ hP
  set t := rtr (P * ρ * P) with htdef
  set τ := ((((rtr (P * ρ * P) : ℝ) : ℂ)⁻¹) • (P * ρ * P)) with hτdef
  have hc : ∀ p ∈ (Finset.range (n + 1)).sigma
      (fun m => Fintype.piFinset (fun i : Fin 1 => eigvals (momentObs d m ((fun _ => k) i)))),
      0 ≤ bw n p.1 t *
        rtr ((List.ofFn fun i => specProj (momentObs d p.1 ((fun _ => k) i)) (p.2 i)).prod *
          tensorPower p.1 τ) := by
    intro p _
    exact mul_nonneg (bw_nonneg n p.1 h0 h1)
      (weight_nonneg d p.1 1 (fun _ => k) p.2 (tensorPower_psd (tau_psd hρ hP)))
  rw [momentLaw_eq_atoms n _ ρ P h0 h1, atoms_integral _ _ hc, Finset.sum_sigma]
  have hterm : ∀ m ∈ Finset.range (n + 1),
      ∑ x ∈ Fintype.piFinset (fun i : Fin 1 => eigvals (momentObs d m ((fun _ => k) i))),
        bw n m t * rtr ((List.ofFn fun i => specProj (momentObs d m ((fun _ => k) i)) (x i)).prod *
          tensorPower m τ) *
          (if (fun _ => k) (0 : Fin 1) ≤ m then
            x 0 * (m.descFactorial ((fun _ => k) (0 : Fin 1)) : ℝ) /
              (n.descFactorial ((fun _ => k) (0 : Fin 1)) : ℝ) else 0) =
      bw n m t * (((m.descFactorial k : ℝ) / (n.descFactorial k : ℝ)) *
        rtr (momentObs d m k * tensorPower m τ)) := by
    intro m _
    have hin := inner_moment (n := n) (k := k) (tensorPower m τ) 1 le_rfl
    simp only [pow_one] at hin
    rw [← hin, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun x _ => ?_
      ring
  rw [Finset.sum_congr rfl hterm]
  have hterm2 : ∀ m ∈ Finset.range (n + 1),
      bw n m t * (((m.descFactorial k : ℝ) / (n.descFactorial k : ℝ)) *
        rtr (momentObs d m k * tensorPower m τ)) =
      (rtr (τ ^ k) / (n.descFactorial k : ℝ)) *
        ((n.choose m : ℝ) * t ^ m * (1 - t) ^ (n - m) * (m.descFactorial k : ℝ)) := by
    intro m _
    by_cases hkm : k ≤ m
    · rw [rtr_momentObs_tau hρ hP hk hkm, bw]
      ring
    · have h0' : m.descFactorial k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      rw [h0']
      simp
  rw [Finset.sum_congr rfl hterm2, ← Finset.mul_sum, SpecBeyondKW.lemma_3_7 n k t h0 h1]
  have hnk : (n.descFactorial k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr hkn).ne' |> fun h => h
  have e1 : rtr (τ ^ k) / (n.descFactorial k : ℝ) * ((n.descFactorial k : ℝ) * t ^ k) =
      rtr (τ ^ k) * t ^ k := by
    rw [div_mul_eq_mul_div, mul_comm ((n.descFactorial k : ℝ)) (t ^ k), ← mul_assoc, mul_div_assoc,
      div_self hnk, mul_one]
  rw [e1]
  exact tau_pow_facts hρ hP k hk

end meanthm

end L56

namespace L56

/-! ### Power sums: association and interpolation -/

section powersums

variable {d : ℕ}

/-- `s_a = Σ_i q_i^a`. -/
def ps (q : Fin d → ℝ) (a : ℕ) : ℝ := ∑ i, q i ^ a

lemma ps_nonneg {q : Fin d → ℝ} (hq : ∀ i, 0 ≤ q i) (a : ℕ) : 0 ≤ ps q a :=
  Finset.sum_nonneg fun i _ => pow_nonneg (hq i) a

lemma pair_ineq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (a b : ℕ) :
    x ^ (a + 1) * y ^ (b + 1) + y ^ (a + 1) * x ^ (b + 1) ≤
      x ^ (a + b + 1) * y + y ^ (a + b + 1) * x := by
  have h : 0 ≤ (x ^ a - y ^ a) * (x ^ b - y ^ b) := by
    rcases le_total x y with hxy | hxy
    · have h1 : x ^ a ≤ y ^ a := pow_le_pow_left₀ hx hxy a
      have h2 : x ^ b ≤ y ^ b := pow_le_pow_left₀ hx hxy b
      nlinarith
    · have h1 : y ^ a ≤ x ^ a := pow_le_pow_left₀ hy hxy a
      have h2 : y ^ b ≤ x ^ b := pow_le_pow_left₀ hy hxy b
      nlinarith
  have hxy0 : 0 ≤ x * y := mul_nonneg hx hy
  have := mul_nonneg hxy0 h
  have e : x ^ (a + b + 1) * y + y ^ (a + b + 1) * x - (x ^ (a + 1) * y ^ (b + 1) +
      y ^ (a + 1) * x ^ (b + 1)) = x * y * ((x ^ a - y ^ a) * (x ^ b - y ^ b)) := by ring
  linarith

/-- `s_a s_b ≤ s_{a+b-1}` (Chebyshev's sum inequality), for a probability vector. -/
lemma ps_mul_le {q : Fin d → ℝ} (hq : ∀ i, 0 ≤ q i) (hs : ∑ i, q i = 1) (a b : ℕ) :
    ps q (a + 1) * ps q (b + 1) ≤ ps q (a + b + 1) := by
  have h1 : ps q (a + 1) * ps q (b + 1) = ∑ i, ∑ l, q i ^ (a + 1) * q l ^ (b + 1) := by
    rw [ps, ps, Finset.sum_mul_sum]
  have h2 : ps q (a + b + 1) = ∑ i, ∑ l, q i ^ (a + b + 1) * q l := by
    rw [ps]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum, hs, mul_one]
  have h3 : ∑ i, ∑ l, q i ^ (a + 1) * q l ^ (b + 1) = ∑ i, ∑ l, q l ^ (a + 1) * q i ^ (b + 1) :=
    Finset.sum_comm
  have h4 : ∑ i, ∑ l, q i ^ (a + b + 1) * q l = ∑ i, ∑ l, q l ^ (a + b + 1) * q i :=
    Finset.sum_comm
  have h5 : ∑ i, ∑ l, (q i ^ (a + 1) * q l ^ (b + 1) + q l ^ (a + 1) * q i ^ (b + 1)) ≤
      ∑ i, ∑ l, (q i ^ (a + b + 1) * q l + q l ^ (a + b + 1) * q i) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun l _ => pair_ineq (hq i) (hq l) a b
  simp only [Finset.sum_add_distrib] at h5
  rw [h1, h2]
  linarith

/-- `∏_{q∈Q} s_{n_q} ≤ s_{Σ n_q - |Q| + 1}` when every `n_q ≥ 1`. -/
lemma prod_ps_le {ι : Type*} [DecidableEq ι] {q : Fin d → ℝ} (hq : ∀ i, 0 ≤ q i)
    (hs : ∑ i, q i = 1) (Q : Finset ι) (n : ι → ℕ) (hn : ∀ a ∈ Q, 1 ≤ n a) :
    ∏ a ∈ Q, ps q (n a) ≤ ps q (∑ a ∈ Q, n a - Q.card + 1) := by
  induction Q using Finset.induction_on with
  | empty => simp [ps, hs]
  | insert x Q hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx, Finset.card_insert_of_notMem hx]
    have hnx := hn x (Finset.mem_insert_self x Q)
    have ih' := ih (fun a ha => hn a (Finset.mem_insert_of_mem ha))
    have hsum : Q.card ≤ ∑ a ∈ Q, n a := by
      calc Q.card = ∑ _a ∈ Q, 1 := by simp
        _ ≤ ∑ a ∈ Q, n a := Finset.sum_le_sum fun a ha => hn a (Finset.mem_insert_of_mem ha)
    obtain ⟨a', ha'⟩ : ∃ a', n x = a' + 1 := ⟨n x - 1, by omega⟩
    obtain ⟨b', hb'⟩ : ∃ b', ∑ a ∈ Q, n a - Q.card + 1 = b' + 1 := ⟨_, rfl⟩
    calc ps q (n x) * ∏ a ∈ Q, ps q (n a) ≤ ps q (n x) * ps q (∑ a ∈ Q, n a - Q.card + 1) :=
          mul_le_mul_of_nonneg_left ih' (ps_nonneg hq _)
      _ = ps q (a' + 1) * ps q (b' + 1) := by rw [ha', hb']
      _ ≤ ps q (a' + b' + 1) := ps_mul_le hq hs a' b'
      _ = ps q (n x + ∑ a ∈ Q, n a - (Q.card + 1) + 1) := by
          congr 1
          omega

/-- Pointwise interpolation `M^{2k-j} p^{2k-2j+1} ≤ M^k p + M^{2k-1} p^{2k-1}`, `1 ≤ j ≤ k`. -/
lemma interp_point {M p : ℝ} (hM : 0 ≤ M) (hp : 0 ≤ p) (i e : ℕ) :
    M ^ (i + 1 + 2 * e) * p ^ (2 * e + 1) ≤
      M ^ (i + 1 + e) * p + M ^ (2 * i + 2 * e + 1) * p ^ (2 * i + 2 * e + 1) := by
  have hA : 0 ≤ M ^ (i + 1 + e) * p := by positivity
  have hB : 0 ≤ M ^ (2 * i + 2 * e + 1) * p ^ (2 * i + 2 * e + 1) := by positivity
  have e1 : M ^ (i + 1 + 2 * e) * p ^ (2 * e + 1) = M ^ (i + 1 + e) * p * (M * p ^ 2) ^ e := by
    rw [mul_pow, ← pow_mul]; ring
  have e2 : M ^ (2 * i + 2 * e + 1) * p ^ (2 * i + 2 * e + 1) =
      M ^ (i + 1 + 2 * e) * p ^ (2 * e + 1) * (M * p ^ 2) ^ i := by
    rw [mul_pow, ← pow_mul]; ring
  rcases le_total (M * p ^ 2) 1 with h | h
  · have : (M * p ^ 2) ^ e ≤ 1 := pow_le_one₀ (by positivity) h
    have := mul_le_mul_of_nonneg_left this hA
    rw [e1]; linarith
  · have : 1 ≤ (M * p ^ 2) ^ i := one_le_pow₀ h
    have h0 : 0 ≤ M ^ (i + 1 + 2 * e) * p ^ (2 * e + 1) := by positivity
    have := mul_le_mul_of_nonneg_left this h0
    rw [e2] at hB ⊢
    linarith

lemma interp_ps {q : Fin d → ℝ} (hq : ∀ i, 0 ≤ q i) (hs : ∑ i, q i = 1) {M : ℝ} (hM : 0 ≤ M)
    (i e : ℕ) :
    M ^ (i + 1 + 2 * e) * ps q (2 * e + 1) ≤
      M ^ (i + 1 + e) + M ^ (2 * i + 2 * e + 1) * ps q (2 * i + 2 * e + 1) := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun l _ => interp_point hM (hq l) i e
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hs,
    mul_one] at h
  exact h

end powersums

end L56

namespace L56

/-! ### Constrained sums through a retraction onto roots -/

section retract

variable {m d : ℕ}

lemma ite_prod_target (U : Finset (Fin m)) (q : Fin d → ℝ) (x : Fin m → Fin d)
    (c : Fin m → Fin d) :
    (if ∀ u ∈ U, x u = c u then ∏ t, q (x t) else 0) =
      ∏ t, (if t ∈ U then (if x t = c t then q (x t) else 0) else q (x t)) := by
  by_cases h : ∀ u ∈ U, x u = c u
  · rw [if_pos h]
    refine Finset.prod_congr rfl fun t _ => ?_
    by_cases ht : t ∈ U
    · rw [if_pos ht, if_pos (h t ht)]
    · rw [if_neg ht]
  · rw [if_neg h]
    push Not at h
    obtain ⟨s, hs, hne⟩ := h
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ s) (by rw [if_pos hs, if_neg hne])

lemma sum_target (U : Finset (Fin m)) (q : Fin d → ℝ) (hs : ∑ i, q i = 1) (c : Fin m → Fin d) :
    ∑ x : Fin m → Fin d, (if ∀ u ∈ U, x u = c u then ∏ t, q (x t) else 0) = ∏ t ∈ U, q (c t) := by
  simp_rw [ite_prod_target]
  rw [← Fintype.prod_sum (fun t y => if t ∈ U then (if y = c t then q y else 0) else q y)]
  have h3 : ∀ t : Fin m, ∑ y, (if t ∈ U then (if y = c t then q y else 0) else q y) =
      if t ∈ U then q (c t) else 1 := by
    intro t
    split_ifs with ht
    · rw [Finset.sum_ite_eq']; simp
    · exact hs
  simp_rw [h3]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
  congr 1
  ext t; simp

/-- **Retraction bound.** If every configuration in `E` is constant along `u ↦ R u` on `U`, with
`R(U) ⊆ Q`, then the `q^{⊗m}`-mass of `E` is at most `∏_{a∈Q} s_{|R^{-1}(a) ∩ U|}`. -/
lemma retract_bound (q : Fin d → ℝ) (hq : ∀ i, 0 ≤ q i) (hs : ∑ i, q i = 1) (i₀ : Fin d)
    (U Q : Finset (Fin m)) (R : Fin m → Fin m) (hR : ∀ u ∈ U, R u ∈ Q)
    (E : (Fin m → Fin d) → Prop) [DecidablePred E] (hE : ∀ x, E x → ∀ u ∈ U, x u = x (R u)) :
    ∑ x : Fin m → Fin d, (if E x then ∏ t, q (x t) else 0) ≤
      ∏ a ∈ Q, ps q (U.filter (fun u => R u = a)).card := by
  set Z := Fintype.piFinset (fun t : Fin m => if t ∈ Q then (Finset.univ : Finset (Fin d)) else {i₀})
  have hw : ∀ x : Fin m → Fin d, 0 ≤ ∏ t, q (x t) := fun x => Finset.prod_nonneg fun t _ => hq _
  have step1 : ∀ x : Fin m → Fin d, (if E x then ∏ t, q (x t) else 0) ≤
      ∑ z ∈ Z, (if ∀ u ∈ U, x u = z (R u) then ∏ t, q (x t) else 0) := by
    intro x
    by_cases hx : E x
    · rw [if_pos hx]
      let z₀ : Fin m → Fin d := fun t => if t ∈ Q then x t else i₀
      have hz₀ : z₀ ∈ Z := by
        simp only [Z, Fintype.mem_piFinset]
        intro t
        by_cases ht : t ∈ Q
        · simp [z₀, ht]
        · simp [z₀, ht]
      have hc : ∀ u ∈ U, x u = z₀ (R u) := by
        intro u hu
        simp only [z₀, if_pos (hR u hu)]
        exact hE x hx u hu
      calc ∏ t, q (x t) = (if ∀ u ∈ U, x u = z₀ (R u) then ∏ t, q (x t) else 0) := by
            rw [if_pos hc]
        _ ≤ _ := Finset.single_le_sum (f := fun z => if ∀ u ∈ U, x u = z (R u) then
              ∏ t, q (x t) else 0) (fun z _ => by split_ifs; exacts [hw x, le_rfl]) hz₀
    · rw [if_neg hx]
      exact Finset.sum_nonneg fun z _ => by split_ifs; exacts [hw x, le_rfl]
  calc ∑ x : Fin m → Fin d, (if E x then ∏ t, q (x t) else 0)
      ≤ ∑ x : Fin m → Fin d, ∑ z ∈ Z, (if ∀ u ∈ U, x u = z (R u) then ∏ t, q (x t) else 0) :=
        Finset.sum_le_sum fun x _ => step1 x
    _ = ∑ z ∈ Z, ∑ x : Fin m → Fin d, (if ∀ u ∈ U, x u = z (R u) then ∏ t, q (x t) else 0) :=
        Finset.sum_comm
    _ = ∑ z ∈ Z, ∏ t ∈ U, q (z (R t)) := by
        refine Finset.sum_congr rfl fun z _ => ?_
        exact sum_target U q hs (fun u => z (R u))
    _ = ∑ z ∈ Z, ∏ a ∈ Q, q (z a) ^ (U.filter (fun u => R u = a)).card := by
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [← Finset.prod_fiberwise_of_maps_to hR]
        refine Finset.prod_congr rfl fun a _ => ?_
        rw [Finset.prod_congr rfl (fun u hu => by rw [(Finset.mem_filter.mp hu).2]),
          Finset.prod_const]
    _ = ∏ a ∈ Q, ps q (U.filter (fun u => R u = a)).card := by
        have hprod : ∀ z : Fin m → Fin d, ∏ a ∈ Q, q (z a) ^ (U.filter (fun u => R u = a)).card =
            ∏ t, (if t ∈ Q then q (z t) ^ (U.filter (fun u => R u = t)).card else 1) := by
          intro z
          rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
          congr 1
          ext t; simp
        simp_rw [hprod]
        rw [show Z = Fintype.piFinset (fun t : Fin m =>
          if t ∈ Q then (Finset.univ : Finset (Fin d)) else {i₀}) from rfl,
          ← Finset.prod_univ_sum (fun t : Fin m => if t ∈ Q then (Finset.univ : Finset (Fin d))
            else {i₀}) (fun t y => if t ∈ Q then q y ^ (U.filter (fun u => R u = t)).card else 1)]
        rw [Finset.prod_congr rfl (fun t _ => show ∑ y ∈ (if t ∈ Q then (Finset.univ : Finset (Fin d))
            else {i₀}), (if t ∈ Q then q y ^ (U.filter (fun u => R u = t)).card else 1) =
            (if t ∈ Q then ps q (U.filter (fun u => R u = t)).card else 1) by
              split_ifs <;> simp [ps])]
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
        apply Finset.prod_congr _ (fun _ _ => rfl)
        ext t; simp

end retract

end L56

namespace L56

/-! ### Pairs of cycles -/

section pairs

variable {m d : ℕ}

/-- Following `σ` from `u` until the first hit of `B`, the value of `x` is unchanged. -/
lemma first_hit (σ : Equiv.Perm (Fin m)) (S B : Finset (Fin m)) (hS : ∀ v ∈ S, σ v ∈ S)
    (u : Fin m) (hu : u ∈ S) (huB : u ∉ B) (hex : ∃ i, (σ ^ (i + 1)) u ∈ B)
    (x : Fin m → Fin d) (hx : ∀ v ∈ S, v ∉ B → x (σ v) = x v) :
    x ((σ ^ (Nat.find hex + 1)) u) = x u ∧ (σ ^ (Nat.find hex + 1)) u ∈ S ∧
      (σ ^ (Nat.find hex + 1)) u ∈ B := by
  have hmemS : ∀ i : ℕ, (σ ^ i) u ∈ S := by
    intro i
    induction i with
    | zero => simpa using hu
    | succ i ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact hS _ ih
  have hnotB : ∀ i ≤ Nat.find hex, (σ ^ i) u ∉ B := by
    intro i hi hB
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0; exact huB (by simpa using hB)
    · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      have := Nat.find_min' hex hB
      omega
  have hval : ∀ i ≤ Nat.find hex + 1, x ((σ ^ i) u) = x u := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, hx _ (hmemS i) (hnotB i (by omega)), ih (by omega)]
  exact ⟨hval _ le_rfl, hmemS _, Nat.find_spec hex⟩

lemma exists_hit {σ : Equiv.Perm (Fin m)} (hσ : σ.IsCycle) (B : Finset (Fin m)) (u q : Fin m)
    (hu : u ∈ σ.support) (huB : u ∉ B) (hq : q ∈ σ.support) (hqB : q ∈ B) :
    ∃ i, (σ ^ (i + 1)) u ∈ B := by
  have hsc := hσ.sameCycle (Equiv.Perm.mem_support.mp hu) (Equiv.Perm.mem_support.mp hq)
  obtain ⟨i, -, hi⟩ := hsc.exists_pow_eq'
  rcases Nat.eq_zero_or_pos i with h0 | hpos
  · subst h0; simp at hi; subst hi; exact absurd hqB huB
  · exact ⟨i - 1, by rw [show i - 1 + 1 = i by omega, hi]; exact hqB⟩

lemma support_stable (σ : Equiv.Perm (Fin m)) : ∀ v ∈ σ.support, σ v ∈ σ.support :=
  fun v hv => Equiv.Perm.apply_mem_support.mpr hv

end pairs

end L56

namespace L56

section pairbounds

variable {m d : ℕ}

/-- The `q^{⊗m}`-mass of configurations fixed by `g`. -/
def Phi (q : Fin d → ℝ) (g : Equiv.Perm (Fin m)) : ℝ :=
  ∑ x : Fin m → Fin d, (if x ∘ g = x then ∏ t, q (x t) else 0)

lemma fixed_facts {π π' : Equiv.Perm (Fin m)} (x : Fin m → Fin d) (h : x ∘ (π * π') = x) :
    (∀ v ∈ π.support, v ∉ π'.support → x (π v) = x v) ∧
      (∀ v ∈ π'.support, v ∉ π.support → x (π'⁻¹ v) = x v) := by
  refine ⟨fun v _ hvB => ?_, fun v _ hvA => ?_⟩
  · have := congrFun h v
    simp only [Function.comp_apply, Equiv.Perm.mul_apply,
      Equiv.Perm.notMem_support.mp hvB] at this
    exact this
  · have := congrFun h (π'⁻¹ v)
    have e1 : π' (π'⁻¹ v) = v := by simp
    simp only [Function.comp_apply, Equiv.Perm.mul_apply, e1,
      Equiv.Perm.notMem_support.mp hvA] at this
    exact this.symm

/-- **Overlapping cycles.** If two `k`-cycles share `j ≥ 1` points, the mass of configurations
fixed by their product is at most `s_{2k-2j+1}`. -/
lemma overlap_bound {k : ℕ} (hk : 2 ≤ k) {π π' : Equiv.Perm (Fin m)} (hπ : π ∈ kCycles m k)
    (hπ' : π' ∈ kCycles m k) (hQ : (π.support ∩ π'.support).Nonempty) (q : Fin d → ℝ)
    (hq : ∀ i, 0 ≤ q i) (hs : ∑ i, q i = 1) (i₀ : Fin d) :
    Phi q (π * π') ≤ ps q (2 * k - 2 * (π.support ∩ π'.support).card + 1) := by
  obtain ⟨hc, hA⟩ := kCycles_isCycle hk hπ
  obtain ⟨hc', hB⟩ := kCycles_isCycle hk hπ'
  set A := π.support with hAdef
  set B := π'.support with hBdef
  obtain ⟨q₀, hq₀⟩ := hQ
  have hq₀A : q₀ ∈ A := (Finset.mem_inter.mp hq₀).1
  have hq₀B : q₀ ∈ B := (Finset.mem_inter.mp hq₀).2
  have hcinv : (π'⁻¹).IsCycle := hc'.inv
  have hBinv : (π'⁻¹).support = B := Equiv.Perm.support_inv π'
  have exA : ∀ u, u ∈ A ∧ u ∉ B → ∃ i, (π ^ (i + 1)) u ∈ B :=
    fun u hu => exists_hit hc B u q₀ hu.1 hu.2 hq₀A hq₀B
  have exB : ∀ u, u ∈ B ∧ u ∉ A → ∃ i, (π'⁻¹ ^ (i + 1)) u ∈ A :=
    fun u hu => exists_hit hcinv A u q₀ (hBinv ▸ hu.1) hu.2 (hBinv ▸ hq₀B) hq₀A
  let R : Fin m → Fin m := fun u =>
    if h1 : u ∈ A ∧ u ∉ B then (π ^ (Nat.find (exA u h1) + 1)) u
    else if h2 : u ∈ B ∧ u ∉ A then (π'⁻¹ ^ (Nat.find (exB u h2) + 1)) u else u
  set U := A ∪ B with hU
  set Q := A ∩ B with hQdef
  have hRA : ∀ u (h1 : u ∈ A ∧ u ∉ B), R u = (π ^ (Nat.find (exA u h1) + 1)) u := by
    intro u h1; simp only [R, dif_pos h1]
  have hRB : ∀ u (h2 : u ∈ B ∧ u ∉ A), R u = (π'⁻¹ ^ (Nat.find (exB u h2) + 1)) u := by
    intro u h2
    have h1 : ¬ (u ∈ A ∧ u ∉ B) := fun h => h2.2 h.1
    simp only [R, dif_neg h1, dif_pos h2]
  have hRQ : ∀ u, u ∈ A → u ∈ B → R u = u := by
    intro u hua hub
    have h1 : ¬ (u ∈ A ∧ u ∉ B) := fun h => h.2 hub
    have h2 : ¬ (u ∈ B ∧ u ∉ A) := fun h => h.2 hua
    simp only [R, dif_neg h1, dif_neg h2]
  -- the dummy configuration value used by the first-hit lemma
  have hR : ∀ u ∈ U, R u ∈ Q := by
    intro u hu
    rcases Finset.mem_union.mp hu with hua | hub
    · by_cases hub : u ∈ B
      · rw [hRQ u hua hub]; exact Finset.mem_inter.mpr ⟨hua, hub⟩
      · have h1 : u ∈ A ∧ u ∉ B := ⟨hua, hub⟩
        obtain ⟨-, hS, hBm⟩ := first_hit π A B (support_stable π) u hua hub (exA u h1)
          (fun _ => i₀) (fun _ _ _ => rfl)
        rw [hRA u h1]; exact Finset.mem_inter.mpr ⟨hS, hBm⟩
    · by_cases hua : u ∈ A
      · rw [hRQ u hua hub]; exact Finset.mem_inter.mpr ⟨hua, hub⟩
      · have h2 : u ∈ B ∧ u ∉ A := ⟨hub, hua⟩
        have hstab : ∀ v ∈ B, π'⁻¹ v ∈ B := fun v hv => by
          rw [← hBinv] at hv ⊢; exact support_stable _ v hv
        obtain ⟨-, hS, hAm⟩ := first_hit π'⁻¹ B A hstab u hub hua (exB u h2)
          (fun _ => i₀) (fun _ _ _ => rfl)
        rw [hRB u h2]; exact Finset.mem_inter.mpr ⟨hAm, hS⟩
  have hE : ∀ x : Fin m → Fin d, x ∘ (π * π') = x → ∀ u ∈ U, x u = x (R u) := by
    intro x hx u hu
    obtain ⟨hxA, hxB⟩ := fixed_facts x hx
    rcases Finset.mem_union.mp hu with hua | hub
    · by_cases hub : u ∈ B
      · rw [hRQ u hua hub]
      · have h1 : u ∈ A ∧ u ∉ B := ⟨hua, hub⟩
        obtain ⟨hv, -, -⟩ := first_hit π A B (support_stable π) u hua hub (exA u h1) x
          (fun v hv hvB => hxA v hv hvB)
        rw [hRA u h1]; exact hv.symm
    · by_cases hua : u ∈ A
      · rw [hRQ u hua hub]
      · have h2 : u ∈ B ∧ u ∉ A := ⟨hub, hua⟩
        have hstab : ∀ v ∈ B, π'⁻¹ v ∈ B := fun v hv => by
          rw [← hBinv] at hv ⊢; exact support_stable _ v hv
        obtain ⟨hv, -, -⟩ := first_hit π'⁻¹ B A hstab u hub hua (exB u h2) x
          (fun v hv hvA => hxB v hv hvA)
        rw [hRB u h2]; exact hv.symm
  have hbound := retract_bound q hq hs i₀ U Q R hR (fun x => x ∘ (π * π') = x) hE
  have hn : ∀ a ∈ Q, 1 ≤ (U.filter (fun u => R u = a)).card := by
    intro a ha
    have haA := (Finset.mem_inter.mp ha).1
    have haB := (Finset.mem_inter.mp ha).2
    apply Finset.card_pos.mpr
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_union_left _ haA, hRQ a haA haB⟩⟩
  have hprod := prod_ps_le hq hs Q (fun a => (U.filter (fun u => R u = a)).card) hn
  have hsum : ∑ a ∈ Q, (U.filter (fun u => R u = a)).card = U.card :=
    (Finset.card_eq_sum_card_fiberwise hR).symm
  have hU2 : U.card + Q.card = 2 * k := by
    rw [hU, hQdef, Finset.card_union_add_card_inter, hA, hB]; ring
  rw [hsum] at hprod
  calc Phi q (π * π') ≤ ∏ a ∈ Q, ps q (U.filter (fun u => R u = a)).card := hbound
    _ ≤ ps q (U.card - Q.card + 1) := hprod
    _ = ps q (2 * k - 2 * Q.card + 1) := by congr 1; omega

end pairbounds

end L56

namespace L56

/-! ### Counting `k`-cycles through a prescribed set -/

section counting

variable {m : ℕ}

lemma exists_perm_map (J J' : Finset (Fin m)) (h : J.card = J'.card) :
    ∃ g : Equiv.Perm (Fin m), J.map g.toEmbedding = J' := by
  classical
  have hc : Fintype.card {x // x ∈ J} = Fintype.card {x // x ∈ J'} := by simp [h]
  let e : {x // x ∈ J} ≃ {x // x ∈ J'} := Fintype.equivOfCardEq hc
  refine ⟨e.extendSubtype, ?_⟩
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
    exact Equiv.extendSubtype_mem e x hx
  · rw [Finset.card_map, h]

lemma count_conj (k : ℕ) (J : Finset (Fin m)) (g : Equiv.Perm (Fin m)) :
    ((kCycles m k).filter (fun π => J ⊆ π.support)).card =
      ((kCycles m k).filter (fun π => J.map g.toEmbedding ⊆ π.support)).card := by
  apply Finset.card_bij (fun π _ => g * π * g⁻¹)
  · intro π hπ
    simp only [Finset.mem_filter] at hπ ⊢
    refine ⟨(C57.kCycles_conj m k g π).mpr hπ.1, ?_⟩
    rw [Equiv.Perm.support_conj]
    exact Finset.map_subset_map.mpr hπ.2
  · intro a _ b _ hab
    have := congrArg (fun x => g⁻¹ * x * g) hab
    simpa [mul_assoc] using this
  · intro π' hπ'
    refine ⟨g⁻¹ * π' * g, ?_, by simp [mul_assoc]⟩
    simp only [Finset.mem_filter] at hπ' ⊢
    have h1 := (C57.kCycles_conj m k g⁻¹ π').mpr hπ'.1
    rw [inv_inv] at h1
    refine ⟨h1, ?_⟩
    have h2 : (g⁻¹ * π' * g).support = π'.support.map (g⁻¹).toEmbedding := by
      rw [show g⁻¹ * π' * g = g⁻¹ * π' * g⁻¹⁻¹ by rw [inv_inv], Equiv.Perm.support_conj]
    rw [h2]
    intro x hx
    rw [Finset.mem_map]
    exact ⟨g x, hπ'.2 (Finset.mem_map_of_mem _ hx), by simp⟩

lemma count_formula (k : ℕ) (hk : 2 ≤ k) (J : Finset (Fin m)) :
    ((kCycles m k).filter (fun π => J ⊆ π.support)).card * m.choose J.card =
      (kCycles m k).card * k.choose J.card := by
  set i := J.card with hi
  have hall : ∀ J' ∈ Finset.powersetCard i (Finset.univ : Finset (Fin m)),
      ((kCycles m k).filter (fun π => J' ⊆ π.support)).card =
        ((kCycles m k).filter (fun π => J ⊆ π.support)).card := by
    intro J' hJ'
    have hcard : J.card = J'.card := by
      rw [(Finset.mem_powersetCard.mp hJ').2]
    obtain ⟨g, hg⟩ := exists_perm_map J J' hcard
    rw [count_conj k J g, hg]
  have hsum1 : ∑ J' ∈ Finset.powersetCard i (Finset.univ : Finset (Fin m)),
      ((kCycles m k).filter (fun π => J' ⊆ π.support)).card =
        m.choose i * ((kCycles m k).filter (fun π => J ⊆ π.support)).card := by
    rw [Finset.sum_congr rfl hall, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  have hsum2 : ∑ J' ∈ Finset.powersetCard i (Finset.univ : Finset (Fin m)),
      ((kCycles m k).filter (fun π => J' ⊆ π.support)).card =
        (kCycles m k).card * k.choose i := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    have : ∀ π ∈ kCycles m k, ∑ J' ∈ Finset.powersetCard i (Finset.univ : Finset (Fin m)),
        (if J' ⊆ π.support then 1 else 0) = k.choose i := by
      intro π hπ
      rw [← Finset.card_filter]
      have hfil : (Finset.powersetCard i (Finset.univ : Finset (Fin m))).filter
          (fun J' => J' ⊆ π.support) = Finset.powersetCard i π.support := by
        ext J'
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
        tauto
      rw [hfil, Finset.card_powersetCard, (kCycles_isCycle hk hπ).2]
    rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul]
  rw [mul_comm]
  rw [← hsum1, hsum2]

lemma pow_le_fact_mul_desc (m i : ℕ) (hi : i ≤ m) : m ^ i ≤ i.factorial * m.descFactorial i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, Nat.factorial_succ, Nat.descFactorial_succ]
    have ih' := ih (by omega)
    have h2 : m ≤ (i + 1) * (m - i) := by
      have : i * (m - i - 1) + m = (i + 1) * (m - i) := by
        zify [show i ≤ m by omega, show 1 ≤ m - i by omega]
        ring
      omega
    calc m ^ i * m ≤ (i.factorial * m.descFactorial i) * ((i + 1) * (m - i)) :=
          Nat.mul_le_mul ih' h2
      _ = (i + 1) * i.factorial * ((m - i) * m.descFactorial i) := by ring

end counting

end L56

namespace L56

section secondmoment

variable {m d : ℕ}

/-- **Disjoint cycles.** -/
lemma disjoint_bound {k : ℕ} (hk : 2 ≤ k) {π π' : Equiv.Perm (Fin m)} (hπ : π ∈ kCycles m k)
    (hπ' : π' ∈ kCycles m k) (hD : π.support ∩ π'.support = ∅) (q : Fin d → ℝ)
    (hq : ∀ i, 0 ≤ q i) (hs : ∑ i, q i = 1) (i₀ : Fin d) :
    Phi q (π * π') ≤ ps q k * ps q k := by
  obtain ⟨hc, hA⟩ := kCycles_isCycle hk hπ
  obtain ⟨hc', hB⟩ := kCycles_isCycle hk hπ'
  set A := π.support
  set B := π'.support
  have hAne : A.Nonempty := by rw [← Finset.card_pos, hA]; omega
  have hBne : B.Nonempty := by rw [← Finset.card_pos, hB]; omega
  obtain ⟨a₀, ha₀⟩ := hAne
  obtain ⟨b₀, hb₀⟩ := hBne
  have hdisj : ∀ v, v ∈ A → v ∉ B := by
    intro v hvA hvB
    have : v ∈ A ∩ B := Finset.mem_inter.mpr ⟨hvA, hvB⟩
    rw [hD] at this; exact Finset.notMem_empty _ this
  have hb₀A : b₀ ∉ A := fun h => hdisj b₀ h hb₀
  let R : Fin m → Fin m := fun u => if u ∈ A then a₀ else b₀
  set U := A ∪ B
  set Q : Finset (Fin m) := {a₀, b₀}
  have hR : ∀ u ∈ U, R u ∈ Q := by
    intro u _
    simp only [R, Q]
    split_ifs <;> simp
  have hBinv : (π'⁻¹).support = B := Equiv.Perm.support_inv π'
  have hE : ∀ x : Fin m → Fin d, x ∘ (π * π') = x → ∀ u ∈ U, x u = x (R u) := by
    intro x hx u hu
    obtain ⟨hxA, hxB⟩ := fixed_facts x hx
    have hfixA : x ∘ π = x := by
      funext v
      simp only [Function.comp_apply]
      by_cases hv : v ∈ A
      · exact hxA v hv (hdisj v hv)
      · rw [Equiv.Perm.notMem_support.mp hv]
    have hfixB : x ∘ ⇑(π'⁻¹) = x := by
      funext v
      simp only [Function.comp_apply]
      by_cases hv : v ∈ B
      · exact hxB v hv (fun h => hdisj v h hv)
      · rw [← hBinv] at hv; rw [Equiv.Perm.notMem_support.mp hv]
    have cA := (comp_cycle_iff hc x).mp hfixA
    have cB := (comp_cycle_iff hc'.inv x).mp hfixB
    rw [hBinv] at cB
    simp only [R]
    split_ifs with huA
    · exact cA u huA a₀ ha₀
    · have huB : u ∈ B := by
        rcases Finset.mem_union.mp hu with h | h
        · exact absurd h huA
        · exact h
      exact cB u huB b₀ hb₀
  have hbound := retract_bound q hq hs i₀ U Q R hR (fun x => x ∘ (π * π') = x) hE
  have hne : a₀ ≠ b₀ := fun h => hb₀A (h ▸ ha₀)
  have hfa : U.filter (fun u => R u = a₀) = A := by
    ext u
    simp only [Finset.mem_filter, R, U, Finset.mem_union]
    constructor
    · rintro ⟨_, h⟩
      by_contra huA
      rw [if_neg huA] at h
      exact hne h.symm
    · intro huA
      exact ⟨Or.inl huA, if_pos huA⟩
  have hfb : U.filter (fun u => R u = b₀) = B := by
    ext u
    simp only [Finset.mem_filter, R, U, Finset.mem_union]
    constructor
    · rintro ⟨h1, h⟩
      by_cases huA : u ∈ A
      · rw [if_pos huA] at h; exact absurd h hne
      · rcases h1 with h1 | h1
        · exact absurd h1 huA
        · exact h1
    · intro huB
      have huA : u ∉ A := fun h => hdisj u h huB
      exact ⟨Or.inr huB, if_neg huA⟩
  calc Phi q (π * π') ≤ ∏ a ∈ Q, ps q (U.filter (fun u => R u = a)).card := hbound
    _ = ps q k * ps q k := by
      rw [Finset.prod_pair hne, hfa, hfb, hA, hB]

/-- **Overlap count.** For a fixed `k`-cycle support `S`, the `m^{|S ∩ supp π'|}`-weighted
number of `k`-cycles meeting `S` is at most `|C| (1+k²)^k`. -/
lemma overlap_count {k : ℕ} (hk : 2 ≤ k) (hkm : k ≤ m) (S : Finset (Fin m)) (hS : S.card = k) :
    ∑ π' ∈ kCycles m k, (if (S ∩ π'.support).Nonempty then
        ((m : ℝ) ^ (S ∩ π'.support).card) else 0) ≤
      (kCycles m k).card * ((k : ℝ) ^ 2 + 1) ^ k := by
  have hpt : ∀ π' ∈ kCycles m k, (if (S ∩ π'.support).Nonempty then
      ((m : ℝ) ^ (S ∩ π'.support).card) else 0) ≤
      ∑ J ∈ S.powerset, (if J ⊆ π'.support ∧ J.Nonempty then (m : ℝ) ^ J.card else 0) := by
    intro π' _
    split_ifs with hne
    · have hmem : S ∩ π'.support ∈ S.powerset := Finset.mem_powerset.mpr Finset.inter_subset_left
      calc (m : ℝ) ^ (S ∩ π'.support).card =
            (if S ∩ π'.support ⊆ π'.support ∧ (S ∩ π'.support).Nonempty then
              (m : ℝ) ^ (S ∩ π'.support).card else 0) := by
              rw [if_pos ⟨Finset.inter_subset_right, hne⟩]
        _ ≤ _ := Finset.single_le_sum (f := fun J => if J ⊆ π'.support ∧ J.Nonempty then
              (m : ℝ) ^ J.card else 0) (fun J _ => by split_ifs <;> positivity) hmem
    · exact Finset.sum_nonneg fun J _ => by split_ifs <;> positivity
  have hJ : ∀ J ∈ S.powerset, ∑ π' ∈ kCycles m k,
      (if J ⊆ π'.support ∧ J.Nonempty then (m : ℝ) ^ J.card else 0) ≤
        (kCycles m k).card * ((k : ℝ) ^ 2) ^ J.card := by
    intro J hJS
    have hJk : J.card ≤ k := hS ▸ Finset.card_le_card (Finset.mem_powerset.mp hJS)
    by_cases hJne : J.Nonempty
    · have hcount := count_formula k hk J
      have h1 : ∑ π' ∈ kCycles m k, (if J ⊆ π'.support ∧ J.Nonempty then (m : ℝ) ^ J.card else 0)
          = (m : ℝ) ^ J.card * ((kCycles m k).filter (fun π => J ⊆ π.support)).card := by
        rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun π' _ => ?_
        by_cases h : J ⊆ π'.support
        · simp [h, hJne]
        · simp [h]
      rw [h1]
      have hchoose : 0 < m.choose J.card := Nat.choose_pos (by omega)
      have hkey : (m : ℝ) ^ J.card * (k.choose J.card : ℝ) ≤
          (m.choose J.card : ℝ) * ((k : ℝ) ^ 2) ^ J.card := by
        have e1 : (m : ℝ) ^ J.card ≤ (J.card.factorial : ℝ) * (m.descFactorial J.card : ℝ) := by
          exact_mod_cast pow_le_fact_mul_desc m J.card (by omega)
        have e2 : (m.descFactorial J.card : ℝ) = (J.card.factorial : ℝ) * (m.choose J.card : ℝ) := by
          exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose m J.card
        have e3 : (J.card.factorial : ℝ) * (k.choose J.card : ℝ) ≤ (k : ℝ) ^ J.card := by
          have : J.card.factorial * k.choose J.card = k.descFactorial J.card :=
            (Nat.descFactorial_eq_factorial_mul_choose k J.card).symm
          rw [← Nat.cast_mul, this]
          exact_mod_cast Nat.descFactorial_le_pow k J.card
        have e4 : (J.card.factorial : ℝ) ≤ (k : ℝ) ^ J.card := by
          have := Nat.factorial_le_pow J.card
          calc (J.card.factorial : ℝ) ≤ (J.card : ℝ) ^ J.card := by exact_mod_cast this
            _ ≤ (k : ℝ) ^ J.card := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hJk) _
        have hc0 : (0 : ℝ) ≤ (k.choose J.card : ℝ) := by positivity
        calc (m : ℝ) ^ J.card * (k.choose J.card : ℝ)
            ≤ (J.card.factorial : ℝ) * (m.descFactorial J.card : ℝ) * (k.choose J.card : ℝ) :=
              mul_le_mul_of_nonneg_right e1 hc0
          _ = (m.choose J.card : ℝ) * (J.card.factorial : ℝ) *
                ((J.card.factorial : ℝ) * (k.choose J.card : ℝ)) := by rw [e2]; ring
          _ ≤ (m.choose J.card : ℝ) * (k : ℝ) ^ J.card * (k : ℝ) ^ J.card := by
              apply mul_le_mul (mul_le_mul_of_nonneg_left e4 (by positivity)) e3 (by positivity)
              positivity
          _ = (m.choose J.card : ℝ) * ((k : ℝ) ^ 2) ^ J.card := by rw [← pow_mul]; ring
      have hcountR : (((kCycles m k).filter (fun π => J ⊆ π.support)).card : ℝ) *
          (m.choose J.card : ℝ) = ((kCycles m k).card : ℝ) * (k.choose J.card : ℝ) := by
        exact_mod_cast hcount
      have hpos : (0 : ℝ) < (m.choose J.card : ℝ) := by exact_mod_cast hchoose
      rw [← mul_le_mul_iff_of_pos_right hpos]
      calc (m : ℝ) ^ J.card * (((kCycles m k).filter (fun π => J ⊆ π.support)).card : ℝ) *
            (m.choose J.card : ℝ)
          = ((kCycles m k).card : ℝ) * ((m : ℝ) ^ J.card * (k.choose J.card : ℝ)) := by
            rw [mul_assoc, hcountR]; ring
        _ ≤ ((kCycles m k).card : ℝ) * ((m.choose J.card : ℝ) * ((k : ℝ) ^ 2) ^ J.card) :=
            mul_le_mul_of_nonneg_left hkey (by positivity)
        _ = _ := by ring
    · simp only [hJne, and_false, if_false, Finset.sum_const_zero]
      positivity
  calc ∑ π' ∈ kCycles m k, (if (S ∩ π'.support).Nonempty then
        ((m : ℝ) ^ (S ∩ π'.support).card) else 0)
      ≤ ∑ π' ∈ kCycles m k, ∑ J ∈ S.powerset,
          (if J ⊆ π'.support ∧ J.Nonempty then (m : ℝ) ^ J.card else 0) :=
        Finset.sum_le_sum hpt
    _ = ∑ J ∈ S.powerset, ∑ π' ∈ kCycles m k,
          (if J ⊆ π'.support ∧ J.Nonempty then (m : ℝ) ^ J.card else 0) := Finset.sum_comm
    _ ≤ ∑ J ∈ S.powerset, (kCycles m k).card * ((k : ℝ) ^ 2) ^ J.card := Finset.sum_le_sum hJ
    _ = (kCycles m k).card * ((k : ℝ) ^ 2 + 1) ^ k := by
        rw [← Finset.mul_sum]
        congr 1
        have := Finset.sum_pow_mul_eq_add_pow ((k : ℝ) ^ 2) 1 S
        simp only [one_pow, mul_one] at this
        rw [this, hS]

end secondmoment

end L56

namespace L56

open C57

section condvar

variable {m d : ℕ}

lemma momentObs_sq_trace {k : ℕ} {τ : Matrix (Fin d) (Fin d) ℂ} (h : τ.IsHermitian) :
    rtr (momentObs d m k ^ 2 * tensorPower m τ) =
      (((kCycles m k).card : ℝ)⁻¹) ^ 2 * ∑ π ∈ kCycles m k, ∑ π' ∈ kCycles m k,
        Phi (fun i => h.eigenvalues i) (π * π') := by
  unfold momentObs
  rw [pow_two, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Finset.sum_mul_sum]
  simp_rw [C57.permMatrix_mul]
  rw [Matrix.smul_mul, rtr, Matrix.trace_smul, Finset.sum_mul, Matrix.trace_sum]
  simp_rw [Finset.sum_mul, Matrix.trace_sum]
  have hφ : ∀ g : Equiv.Perm (Fin m), (permMatrix (a := Fin d) m g * tensorPower m τ).trace =
      ((Phi (fun i => h.eigenvalues i) g : ℝ) : ℂ) := by
    intro g
    rw [trace_perm_diag m g h, trace_perm_diagonal, Phi, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> simp
  simp_rw [hφ]
  simp only [smul_eq_mul, ← Complex.ofReal_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  ring

/-- **The conditional variance bound** (in the role of [AISW20, Lemma 9]). -/
lemma cond_second {k : ℕ} (hk : 2 ≤ k) (hkm : k ≤ m) {τ : Matrix (Fin d) (Fin d) ℂ}
    (hτ : QAlgorithms.IsDensityMatrix τ) :
    ((m.descFactorial k : ℝ)) ^ 2 * (rtr (momentObs d m k ^ 2 * tensorPower m τ) -
        rtr (τ ^ k) ^ 2) ≤
      ((k : ℝ) ^ 2 + 1) ^ k * ((m : ℝ) ^ k + (m : ℝ) ^ (2 * k - 1) * rtr (τ ^ (2 * k - 1))) := by
  have h := hτ.1.isHermitian
  set q : Fin d → ℝ := fun i => h.eigenvalues i with hqdef
  have hq : ∀ i, 0 ≤ q i := fun i => hτ.1.eigenvalues_nonneg i
  have hs : ∑ i, q i = 1 := by
    have := h.trace_eq_sum_eigenvalues
    rw [hτ.2] at this
    have hre := congrArg Complex.re this
    simp only [Complex.one_re, Complex.re_sum] at hre
    simp only [hqdef]
    rw [hre]
    simp
  have hps : ∀ a : ℕ, rtr (τ ^ a) = ps q a := by
    intro a
    rw [rtr, ← sum_eig_pow h a, Complex.re_sum]
    simp only [hqdef, ps]
    push_cast
    simp [← Complex.ofReal_pow]
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with hd | hd
    · subst hd; simp at hs
    · exact hd
  set i₀ : Fin d := ⟨0, hd⟩
  set Cset := kCycles m k
  have hC : 0 < Cset.card := (kCycles_nonempty (by omega) hkm).card_pos
  have hCR : (0 : ℝ) < Cset.card := by exact_mod_cast hC
  have hM : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  set Λ : ℝ := (m : ℝ) ^ k + (m : ℝ) ^ (2 * k - 1) * ps q (2 * k - 1) with hΛ
  have hΛ0 : 0 ≤ Λ := by
    have := ps_nonneg hq (2 * k - 1)
    positivity
  -- pairwise bound
  have hpair : ∀ π ∈ Cset, ∀ π' ∈ Cset, Phi q (π * π') ≤ ps q k ^ 2 +
      (if (π.support ∩ π'.support).Nonempty then
        Λ / (m : ℝ) ^ (2 * k) * (m : ℝ) ^ (π.support ∩ π'.support).card else 0) := by
    intro π hπ π' hπ'
    by_cases hne : (π.support ∩ π'.support).Nonempty
    · rw [if_pos hne]
      set j := (π.support ∩ π'.support).card with hj
      have hj1 : 1 ≤ j := Finset.card_pos.mpr hne
      have hjk : j ≤ k := by
        rw [hj, ← (kCycles_isCycle hk hπ).2]
        exact Finset.card_le_card Finset.inter_subset_left
      have hov := overlap_bound hk hπ hπ' hne q hq hs i₀
      have hint := interp_ps hq hs hM.le (j - 1) (k - j)
      have e1 : j - 1 + 1 + 2 * (k - j) = 2 * k - j := by omega
      have e2 : 2 * (k - j) + 1 = 2 * k - 2 * j + 1 := by omega
      have e3 : j - 1 + 1 + (k - j) = k := by omega
      have e4 : 2 * (j - 1) + 2 * (k - j) + 1 = 2 * k - 1 := by omega
      rw [e1, e2, e3, e4] at hint
      have hpos : (0 : ℝ) < (m : ℝ) ^ (2 * k - j) := by positivity
      have h5 : ps q (2 * k - 2 * j + 1) ≤ Λ / (m : ℝ) ^ (2 * k - j) := by
        rw [le_div_iff₀ hpos, mul_comm]; exact hint
      have h6 : Λ / (m : ℝ) ^ (2 * k - j) = Λ / (m : ℝ) ^ (2 * k) * (m : ℝ) ^ j := by
        have : (m : ℝ) ^ (2 * k) = (m : ℝ) ^ (2 * k - j) * (m : ℝ) ^ j := by
          rw [← pow_add]; congr 1; omega
        rw [this]
        field_simp
      have h7 := sq_nonneg (ps q k)
      linarith
    · rw [if_neg hne, add_zero]
      have hD : π.support ∩ π'.support = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      have := disjoint_bound hk hπ hπ' hD q hq hs i₀
      rw [pow_two]; exact this
  have hsum : ∑ π ∈ Cset, ∑ π' ∈ Cset, Phi q (π * π') ≤
      (Cset.card : ℝ) ^ 2 * (ps q k ^ 2 + ((k : ℝ) ^ 2 + 1) ^ k * Λ / (m : ℝ) ^ (2 * k)) := by
    calc ∑ π ∈ Cset, ∑ π' ∈ Cset, Phi q (π * π')
        ≤ ∑ π ∈ Cset, ∑ π' ∈ Cset, (ps q k ^ 2 + (if (π.support ∩ π'.support).Nonempty then
            Λ / (m : ℝ) ^ (2 * k) * (m : ℝ) ^ (π.support ∩ π'.support).card else 0)) :=
          Finset.sum_le_sum fun π hπ => Finset.sum_le_sum fun π' hπ' => hpair π hπ π' hπ'
      _ = ∑ π ∈ Cset, ((Cset.card : ℝ) * ps q k ^ 2 + Λ / (m : ℝ) ^ (2 * k) *
            ∑ π' ∈ Cset, (if (π.support ∩ π'.support).Nonempty then
              (m : ℝ) ^ (π.support ∩ π'.support).card else 0)) := by
          refine Finset.sum_congr rfl fun π _ => ?_
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun π' _ => ?_
          split_ifs <;> simp
      _ ≤ ∑ π ∈ Cset, ((Cset.card : ℝ) * ps q k ^ 2 + Λ / (m : ℝ) ^ (2 * k) *
            ((Cset.card : ℝ) * ((k : ℝ) ^ 2 + 1) ^ k)) := by
          refine Finset.sum_le_sum fun π hπ => ?_
          have hcnt := overlap_count hk hkm π.support (kCycles_isCycle hk hπ).2
          have : 0 ≤ Λ / (m : ℝ) ^ (2 * k) := by positivity
          linarith [mul_le_mul_of_nonneg_left hcnt this]
      _ = _ := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
  have hO := momentObs_sq_trace (m := m) (k := k) h
  have hO' : rtr (momentObs d m k ^ 2 * tensorPower m τ) ≤
      ps q k ^ 2 + ((k : ℝ) ^ 2 + 1) ^ k * Λ / (m : ℝ) ^ (2 * k) := by
    rw [hO]
    have hC2 : (0 : ℝ) < (Cset.card : ℝ) ^ 2 := by positivity
    calc ((Cset.card : ℝ)⁻¹) ^ 2 * ∑ π ∈ Cset, ∑ π' ∈ Cset, Phi q (π * π')
        ≤ ((Cset.card : ℝ)⁻¹) ^ 2 * ((Cset.card : ℝ) ^ 2 *
            (ps q k ^ 2 + ((k : ℝ) ^ 2 + 1) ^ k * Λ / (m : ℝ) ^ (2 * k))) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = _ := by field_simp
  rw [hps k, hps (2 * k - 1)]
  have hdesc : (m.descFactorial k : ℝ) ^ 2 ≤ (m : ℝ) ^ (2 * k) := by
    have : (m.descFactorial k : ℝ) ≤ (m : ℝ) ^ k := by exact_mod_cast Nat.descFactorial_le_pow m k
    rw [show (m : ℝ) ^ (2 * k) = ((m : ℝ) ^ k) ^ 2 by rw [← pow_mul, mul_comm]]
    exact pow_le_pow_left₀ (by positivity) this 2
  have hfin : ((k : ℝ) ^ 2 + 1) ^ k * Λ / (m : ℝ) ^ (2 * k) * (m.descFactorial k : ℝ) ^ 2 ≤
      ((k : ℝ) ^ 2 + 1) ^ k * Λ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left hdesc (by positivity)
  have hgap : rtr (momentObs d m k ^ 2 * tensorPower m τ) - ps q k ^ 2 ≤
      ((k : ℝ) ^ 2 + 1) ^ k * Λ / (m : ℝ) ^ (2 * k) := by linarith
  calc (m.descFactorial k : ℝ) ^ 2 * (rtr (momentObs d m k ^ 2 * tensorPower m τ) - ps q k ^ 2)
      ≤ (m.descFactorial k : ℝ) ^ 2 * (((k : ℝ) ^ 2 + 1) ^ k * Λ / (m : ℝ) ^ (2 * k)) :=
        mul_le_mul_of_nonneg_left hgap (by positivity)
    _ ≤ ((k : ℝ) ^ 2 + 1) ^ k * Λ := by linarith [hfin]
    _ = _ := rfl

end condvar

end L56

namespace L56

open C57

section perm_bound

variable {d : ℕ}

lemma momentObs_one (m : ℕ) : momentObs d m 1 = 1 := by
  unfold momentObs
  rw [kCycles_one, Finset.card_singleton, Finset.sum_singleton, permMatrix_one_eq]
  simp

/-- The conditional second-moment bound for the state `τ = σ / tr σ`, in all cases. -/
lemma cond_bound_any {ρ P : Matrix (Fin d) (Fin d) ℂ} (hρ : QAlgorithms.IsDensityMatrix ρ)
    (hP : IsProjector P) {m k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) :
    let τ := ((((rtr (P * ρ * P) : ℝ) : ℂ)⁻¹) • (P * ρ * P))
    ((m.descFactorial k : ℝ)) ^ 2 * rtr (momentObs d m k ^ 2 * tensorPower m τ) ≤
      ((m.descFactorial k : ℝ)) ^ 2 * rtr (τ ^ k) ^ 2 +
        ((k : ℝ) ^ 2 + 1) ^ k * ((m : ℝ) ^ k + (m : ℝ) ^ (2 * k - 1) * rtr (τ ^ (2 * k - 1))) := by
  intro τ
  obtain ⟨h0, h1, htr⟩ := trace_facts hρ hP
  have hτpsd : τ.PosSemidef := tau_psd hρ hP
  have hnn : ∀ a, 0 ≤ rtr (τ ^ a) := by
    intro a
    have : (τ ^ a).PosSemidef := hτpsd.pow a
    exact (Complex.nonneg_iff.mp this.trace_nonneg).1
  have hK : 0 ≤ ((k : ℝ) ^ 2 + 1) ^ k * ((m : ℝ) ^ k + (m : ℝ) ^ (2 * k - 1) * rtr (τ ^ (2 * k - 1))) := by
    have := hnn (2 * k - 1)
    positivity
  by_cases ht : rtr (P * ρ * P) = 0
  · -- `τ = 0`
    have hτ0 : τ = 0 := by
      simp only [τ, ht, Complex.ofReal_zero, _root_.inv_zero, zero_smul]
    have hT0 : tensorPower m τ = 0 := by
      rw [hτ0]
      ext i j
      simp only [tensorPower, Matrix.zero_apply]
      exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, by omega⟩) rfl
    rw [hT0, Matrix.mul_zero]
    have hz : rtr (0 : Matrix (Fin m → Fin d) (Fin m → Fin d) ℂ) = 0 := by simp [rtr]
    rw [hz, mul_zero]
    have := mul_nonneg (sq_nonneg ((m.descFactorial k : ℝ))) (sq_nonneg (rtr (τ ^ k)))
    linarith [hK]
  · have hτd : QAlgorithms.IsDensityMatrix τ := by
      refine ⟨hτpsd, ?_⟩
      simp only [τ, Matrix.trace_smul, htr, smul_eq_mul]
      rw [inv_mul_cancel₀]
      exact_mod_cast ht
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · have hk1 : k = 1 := by omega
      subst hk1
      have h1' : rtr (tensorPower m τ) = 1 := by
        rw [rtr, tensorPower_trace, hτd.2, one_pow, Complex.one_re]
      have h2' : rtr (τ ^ 1) = 1 := by rw [pow_one, rtr, hτd.2, Complex.one_re]
      rw [momentObs_one, one_pow, Matrix.one_mul, h1', h2']
      have hK' : (0 : ℝ) ≤ (((1 : ℕ) : ℝ) ^ 2 + 1) ^ 1 * ((m : ℝ) ^ 1 + (m : ℝ) ^ (2 * 1 - 1) * 1) := by
        positivity
      nlinarith [hK']
    · have := cond_second hk2 hkm hτd
      nlinarith [this]

end perm_bound

end L56

namespace L56

section arith

lemma desc_ge_aux (n : ℕ) : ∀ j : ℕ, j ≤ n →
    (n : ℝ) ^ j * ((n : ℝ) - (j : ℝ) * ((j : ℝ) - 1) / 2) ≤ (n : ℝ) * (n.descFactorial j : ℝ) := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have ih' := ih (by omega)
    have hnj : (0 : ℝ) ≤ (n : ℝ) - j := by
      have : (j : ℝ) ≤ n := by exact_mod_cast (show j ≤ n by omega)
      linarith
    rw [Nat.descFactorial_succ]
    push_cast [show j ≤ n by omega]
    have hj0 : (0 : ℝ) ≤ j := by positivity
    have hnn : (0 : ℝ) ≤ (n : ℝ) ^ j := by positivity
    have key : (n : ℝ) ^ (j + 1) * ((n : ℝ) - ((j : ℝ) + 1) * ((j : ℝ) + 1 - 1) / 2) ≤
        ((n : ℝ) - j) * ((n : ℝ) ^ j * ((n : ℝ) - (j : ℝ) * ((j : ℝ) - 1) / 2)) := by
      rw [pow_succ]
      have hjj : 0 ≤ (j : ℝ) * ((j : ℝ) - 1) := by
        rcases Nat.eq_zero_or_pos j with h0 | h0
        · simp [h0]
        · have : (1 : ℝ) ≤ j := by exact_mod_cast h0
          nlinarith
      have : (n : ℝ) * ((n : ℝ) - ((j : ℝ) + 1) * ((j : ℝ) + 1 - 1) / 2) ≤
          ((n : ℝ) - j) * ((n : ℝ) - (j : ℝ) * ((j : ℝ) - 1) / 2) := by
        nlinarith [mul_nonneg hj0 hjj]
      nlinarith [mul_le_mul_of_nonneg_left this hnn]
    calc (n : ℝ) ^ (j + 1) * ((n : ℝ) - ((j : ℝ) + 1) * ((j : ℝ) + 1 - 1) / 2)
        ≤ ((n : ℝ) - j) * ((n : ℝ) ^ j * ((n : ℝ) - (j : ℝ) * ((j : ℝ) - 1) / 2)) := key
      _ ≤ ((n : ℝ) - j) * ((n : ℝ) * (n.descFactorial j : ℝ)) :=
          mul_le_mul_of_nonneg_left ih' hnj
      _ = (n : ℝ) * (((n : ℝ) - j) * (n.descFactorial j : ℝ)) := by ring

/-- `n^k ≤ 2 n^{↓k}` when `k² ≤ n`. -/
lemma pow_le_two_desc (n k : ℕ) (hkn : k * k ≤ n) (hn : 0 < n) :
    (n : ℝ) ^ k ≤ 2 * (n.descFactorial k : ℝ) := by
  have hk : k ≤ n := le_trans (Nat.le_mul_self k) hkn
  have h := desc_ge_aux n k hk
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  have hkk : (k : ℝ) * (k : ℝ) ≤ n := by exact_mod_cast hkn
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have h2 : (n : ℝ) / 2 ≤ (n : ℝ) - (k : ℝ) * ((k : ℝ) - 1) / 2 := by nlinarith
  have hnk : (0 : ℝ) ≤ (n : ℝ) ^ k := by positivity
  have h3 : (n : ℝ) ^ k * ((n : ℝ) / 2) ≤ (n : ℝ) * (n.descFactorial k : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_left h2 hnk) h
  nlinarith

lemma K_le (k : ℕ) (hk : 1 ≤ k) : ((k : ℝ) ^ 2 + 1) ^ k ≤ 2 ^ k * (k : ℝ) ^ (2 * k) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have : (k : ℝ) ^ 2 + 1 ≤ 2 * (k : ℝ) ^ 2 := by nlinarith
  calc ((k : ℝ) ^ 2 + 1) ^ k ≤ (2 * (k : ℝ) ^ 2) ^ k := pow_le_pow_left₀ (by positivity) this k
    _ = 2 ^ k * (k : ℝ) ^ (2 * k) := by rw [mul_pow, ← pow_mul]

lemma fact_le_pow' (k : ℕ) : (k.factorial : ℝ) ≤ (k : ℝ) ^ k := by
  exact_mod_cast Nat.factorial_le_pow k

lemma fa_t1 (B X Y Tk T2 sk s2 f c1 VB : ℝ) (hB : 1 ≤ B) (hX : 1 ≤ X) (hY : 0 ≤ Y)
    (hTk0 : 0 ≤ Tk) (hTk1 : Tk ≤ 1) (hT20 : 0 ≤ T2) (hsk1 : sk ^ 2 ≤ 1) (hsk2 : sk ^ 2 ≤ s2)
    (hf0 : 0 ≤ f) (hf : f ≤ B) (hc10 : 0 ≤ c1) (hc1 : c1 ≤ B)
    (hVB : VB ≤ c1 * f * (X * Tk + Y * T2)) :
    sk ^ 2 * VB ≤ B ^ 2 * X + B ^ 2 * (Y * (s2 * T2)) := by
  have hsk0 : 0 ≤ sk ^ 2 := sq_nonneg sk
  have hcf : c1 * f ≤ B ^ 2 := by
    rw [pow_two]; exact mul_le_mul hc1 hf hf0 (by linarith)
  have hcf0 : 0 ≤ c1 * f := mul_nonneg hc10 hf0
  have e1 : sk ^ 2 * Tk ≤ 1 := mul_le_one₀ hsk1 hTk0 hTk1
  have e2 : sk ^ 2 * (X * Tk) ≤ X := by
    have : sk ^ 2 * (X * Tk) = X * (sk ^ 2 * Tk) := by ring
    rw [this]
    calc X * (sk ^ 2 * Tk) ≤ X * 1 := mul_le_mul_of_nonneg_left e1 (by linarith)
      _ = X := mul_one X
  have e3 : sk ^ 2 * (Y * T2) ≤ Y * (s2 * T2) := by
    have : Y * (s2 * T2) = s2 * (Y * T2) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hsk2 (mul_nonneg hY hT20)
  have e4 : 0 ≤ sk ^ 2 * (X * Tk) := mul_nonneg hsk0 (mul_nonneg (by linarith) hTk0)
  have e5 : 0 ≤ sk ^ 2 * (Y * T2) := mul_nonneg hsk0 (mul_nonneg hY hT20)
  calc sk ^ 2 * VB ≤ sk ^ 2 * (c1 * f * (X * Tk + Y * T2)) := mul_le_mul_of_nonneg_left hVB hsk0
    _ = c1 * f * (sk ^ 2 * (X * Tk)) + c1 * f * (sk ^ 2 * (Y * T2)) := by ring
    _ ≤ B ^ 2 * X + B ^ 2 * (Y * (s2 * T2)) :=
        add_le_add (mul_le_mul hcf e2 e4 (by positivity)) (mul_le_mul hcf e3 e5 (by positivity))

lemma fa_t2 (B X Tk K c1 p S1 : ℝ) (hB : 1 ≤ B) (hX : 1 ≤ X) (hTk0 : 0 ≤ Tk) (hTk1 : Tk ≤ 1)
    (hK0 : 0 ≤ K) (hK : K ≤ B ^ 2) (hc10 : 0 ≤ c1) (hc1 : c1 ≤ B) (hp0 : 0 ≤ p) (hp : p ≤ B)
    (hS1 : S1 ≤ c1 * (p + X * Tk)) :
    K * S1 ≤ 2 * B ^ 4 * X := by
  have h1 : p + X * Tk ≤ 2 * B * X := by
    have : X * Tk ≤ X := by
      calc X * Tk ≤ X * 1 := mul_le_mul_of_nonneg_left hTk1 (by linarith)
        _ = X := mul_one X
    have : p ≤ B * X := by
      calc p ≤ B := hp
        _ = B * 1 := (mul_one B).symm
        _ ≤ B * X := mul_le_mul_of_nonneg_left hX (by linarith)
    nlinarith
  have h2 : S1 ≤ 2 * B ^ 2 * X := by
    have h0 : 0 ≤ p + X * Tk := by nlinarith
    calc S1 ≤ c1 * (p + X * Tk) := hS1
      _ ≤ B * (2 * B * X) := mul_le_mul hc1 h1 h0 (by linarith)
      _ = 2 * B ^ 2 * X := by ring
  by_cases hS : 0 ≤ S1
  · calc K * S1 ≤ B ^ 2 * (2 * B ^ 2 * X) := mul_le_mul hK h2 hS (by positivity)
      _ = 2 * B ^ 4 * X := by ring
  · push Not at hS
    have : K * S1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hK0 hS.le
    have : 0 ≤ 2 * B ^ 4 * X := by positivity
    linarith

lemma fa_t3 (B X Y T2 s2 K c2 c3 S2 : ℝ) (hB : 1 ≤ B) (hX : 1 ≤ X) (hY : 0 ≤ Y) (hT20 : 0 ≤ T2)
    (hs20 : 0 ≤ s2) (hs21 : s2 ≤ 1) (hK0 : 0 ≤ K) (hK : K ≤ B ^ 2) (hc20 : 0 ≤ c2)
    (hc2 : c2 ≤ B ^ 2) (hc30 : 0 ≤ c3) (hc3 : c3 ≤ B ^ 2) (hS2 : S2 ≤ c2 * (c3 + Y * T2)) :
    K * s2 * S2 ≤ B ^ 6 * X + B ^ 4 * (Y * (s2 * T2)) := by
  have hR0 : 0 ≤ Y * (s2 * T2) := mul_nonneg hY (mul_nonneg hs20 hT20)
  have h1 : s2 * (c2 * c3) ≤ B ^ 4 * X := by
    have e1 : c2 * c3 ≤ B ^ 2 * B ^ 2 := mul_le_mul hc2 hc3 hc30 (by positivity)
    have e2 : s2 * (c2 * c3) ≤ 1 * (B ^ 2 * B ^ 2) := mul_le_mul hs21 e1 (mul_nonneg hc20 hc30)
      (by norm_num)
    have e3 : B ^ 4 ≤ B ^ 4 * X := le_mul_of_one_le_right (by positivity) hX
    calc s2 * (c2 * c3) ≤ 1 * (B ^ 2 * B ^ 2) := e2
      _ = B ^ 4 := by ring
      _ ≤ B ^ 4 * X := e3
  have h2 : s2 * (c2 * (Y * T2)) ≤ B ^ 2 * (Y * (s2 * T2)) := by
    have : s2 * (c2 * (Y * T2)) = c2 * (Y * (s2 * T2)) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hc2 hR0
  have h3 : s2 * S2 ≤ B ^ 4 * X + B ^ 2 * (Y * (s2 * T2)) := by
    calc s2 * S2 ≤ s2 * (c2 * (c3 + Y * T2)) := mul_le_mul_of_nonneg_left hS2 hs20
      _ = s2 * (c2 * c3) + s2 * (c2 * (Y * T2)) := by ring
      _ ≤ _ := add_le_add h1 h2
  by_cases hS : 0 ≤ s2 * S2
  · calc K * s2 * S2 = K * (s2 * S2) := by ring
      _ ≤ B ^ 2 * (B ^ 4 * X + B ^ 2 * (Y * (s2 * T2))) := mul_le_mul hK h3 hS (by positivity)
      _ = B ^ 6 * X + B ^ 4 * (Y * (s2 * T2)) := by ring
  · push Not at hS
    have : K * s2 * S2 ≤ 0 := by
      rw [mul_assoc]; exact mul_nonpos_of_nonneg_of_nonpos hK0 hS.le
    have : 0 ≤ B ^ 6 * X + B ^ 4 * (Y * (s2 * T2)) := by positivity
    linarith

lemma fa_div (B G N X Y D R num : ℝ) (hB : 1 ≤ B) (hN : 1 ≤ N) (hX : 1 ≤ X) (hY : 0 ≤ Y)
    (hYN : Y * N = X ^ 2) (hD : X ≤ 2 * D) (hR : 0 ≤ R)
    (hnum : num ≤ 4 * B ^ 6 * X + 2 * B ^ 6 * (Y * R)) (hG : B ^ 6 ≤ G) :
    num / D ^ 2 ≤ 100 * G / X + 100 * G / N * R := by
  have hX0 : 0 < X := by linarith
  have hN0 : 0 < N := by linarith
  have hD0 : 0 < D := by linarith
  have hB6 : 0 ≤ B ^ 6 := by positivity
  have hpos : 0 ≤ 4 * B ^ 6 * X + 2 * B ^ 6 * (Y * R) := by positivity
  have hD2 : X ^ 2 ≤ 4 * D ^ 2 := by nlinarith
  have h1 : num / D ^ 2 ≤ (4 * B ^ 6 * X + 2 * B ^ 6 * (Y * R)) / D ^ 2 :=
    div_le_div_of_nonneg_right hnum (by positivity)
  have h2 : (4 * B ^ 6 * X + 2 * B ^ 6 * (Y * R)) / D ^ 2 ≤
      4 * (4 * B ^ 6 * X + 2 * B ^ 6 * (Y * R)) / X ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hD2 hpos]
  have h3 : 4 * (4 * B ^ 6 * X + 2 * B ^ 6 * (Y * R)) / X ^ 2 = 16 * B ^ 6 / X + 8 * B ^ 6 / N * R := by
    have hYX : Y = X ^ 2 / N := by rw [eq_div_iff hN0.ne']; exact hYN
    rw [hYX]
    field_simp
    ring
  have h4 : 16 * B ^ 6 / X ≤ 100 * G / X := div_le_div_of_nonneg_right (by linarith) hX0.le
  have h5 : 8 * B ^ 6 / N ≤ 100 * G / N := div_le_div_of_nonneg_right (by linarith) hN0.le
  have h6 : 8 * B ^ 6 / N * R ≤ 100 * G / N * R := mul_le_mul_of_nonneg_right h5 hR
  linarith

lemma fa_num (B X Y Tk T2 sk s2 K f c1 p c2 c3 VB S1 S2 : ℝ) (hB : 1 ≤ B) (hX : 1 ≤ X)
    (hY : 0 ≤ Y) (hTk0 : 0 ≤ Tk) (hTk1 : Tk ≤ 1) (hT20 : 0 ≤ T2) (hsk1 : sk ^ 2 ≤ 1)
    (hsk2 : sk ^ 2 ≤ s2) (hs20 : 0 ≤ s2) (hs21 : s2 ≤ 1) (hK0 : 0 ≤ K) (hK : K ≤ B ^ 2)
    (hf0 : 0 ≤ f) (hf : f ≤ B) (hc10 : 0 ≤ c1) (hc1 : c1 ≤ B) (hp0 : 0 ≤ p) (hp : p ≤ B)
    (hc20 : 0 ≤ c2) (hc2 : c2 ≤ B ^ 2) (hc30 : 0 ≤ c3) (hc3 : c3 ≤ B ^ 2)
    (hVB : VB ≤ c1 * f * (X * Tk + Y * T2)) (hS1 : S1 ≤ c1 * (p + X * Tk))
    (hS2 : S2 ≤ c2 * (c3 + Y * T2)) :
    sk ^ 2 * VB + K * S1 + K * s2 * S2 ≤ 4 * B ^ 6 * X + 2 * B ^ 6 * (Y * (s2 * T2)) := by
  have t1 := fa_t1 B X Y Tk T2 sk s2 f c1 VB hB hX hY hTk0 hTk1 hT20 hsk1 hsk2 hf0 hf hc10 hc1 hVB
  have t2 := fa_t2 B X Tk K c1 p S1 hB hX hTk0 hTk1 hK0 hK hc10 hc1 hp0 hp hS1
  have t3 := fa_t3 B X Y T2 s2 K c2 c3 S2 hB hX hY hT20 hs20 hs21 hK0 hK hc20 hc2 hc30 hc3 hS2
  have hR0 : 0 ≤ Y * (s2 * T2) := mul_nonneg hY (mul_nonneg hs20 hT20)
  have b2 : B ^ 2 ≤ B ^ 6 := pow_le_pow_right₀ hB (by norm_num)
  have b4 : B ^ 4 ≤ B ^ 6 := pow_le_pow_right₀ hB (by norm_num)
  have hX0 : 0 ≤ X := by linarith
  nlinarith [mul_le_mul_of_nonneg_right b2 hX0, mul_le_mul_of_nonneg_right b4 hX0,
    mul_le_mul_of_nonneg_right b2 hR0, mul_le_mul_of_nonneg_right b4 hR0]

end arith

end L56

namespace L56

open C57

section varhelpers

variable {d : ℕ}

/-- Power-sum facts for the normalized state `τ = σ / tr σ` (including the degenerate case). -/
lemma tau_ps_facts {ρ P : Matrix (Fin d) (Fin d) ℂ} (hρ : QAlgorithms.IsDensityMatrix ρ)
    (hP : IsProjector P) (k : ℕ) (hk : 1 ≤ k) :
    let τ := ((((rtr (P * ρ * P) : ℝ) : ℂ)⁻¹) • (P * ρ * P))
    (∀ a : ℕ, 1 ≤ a → 0 ≤ rtr (τ ^ a) ∧ rtr (τ ^ a) ≤ 1) ∧
      rtr (τ ^ k) ^ 2 ≤ rtr (τ ^ (2 * k - 1)) := by
  intro τ
  obtain ⟨h0, h1, htr⟩ := trace_facts hρ hP
  have hτpsd : τ.PosSemidef := tau_psd hρ hP
  by_cases ht : rtr (P * ρ * P) = 0
  · have hτ0 : τ = 0 := by
      simp only [τ, ht, Complex.ofReal_zero, _root_.inv_zero, zero_smul]
    have hz : ∀ a : ℕ, 1 ≤ a → rtr (τ ^ a) = 0 := by
      intro a ha
      rw [hτ0, zero_pow (by omega)]
      simp [rtr]
    refine ⟨fun a ha => ?_, ?_⟩
    · rw [hz a ha]; norm_num
    · rw [hz k hk, hz (2 * k - 1) (by omega)]; norm_num
  · have hτd : QAlgorithms.IsDensityMatrix τ := by
      refine ⟨hτpsd, ?_⟩
      simp only [τ, Matrix.trace_smul, htr, smul_eq_mul]
      rw [inv_mul_cancel₀]
      exact_mod_cast ht
    have h := hτd.1.isHermitian
    set q : Fin d → ℝ := fun i => h.eigenvalues i with hqdef
    have hq : ∀ i, 0 ≤ q i := fun i => hτd.1.eigenvalues_nonneg i
    have hs : ∑ i, q i = 1 := by
      have := h.trace_eq_sum_eigenvalues
      rw [hτd.2] at this
      have hre := congrArg Complex.re this
      simp only [Complex.one_re, Complex.re_sum] at hre
      simp only [hqdef]
      rw [hre]
      simp
    have hps : ∀ a : ℕ, rtr (τ ^ a) = ps q a := by
      intro a
      rw [rtr, ← sum_eig_pow h a, Complex.re_sum]
      simp only [hqdef, ps]
      push_cast
      simp [← Complex.ofReal_pow]
    have hq1 : ∀ i, q i ≤ 1 := by
      intro i
      rw [← hs]
      exact Finset.single_le_sum (fun j _ => hq j) (Finset.mem_univ i)
    refine ⟨fun a ha => ?_, ?_⟩
    · rw [hps a]
      refine ⟨ps_nonneg hq a, ?_⟩
      rw [ps, ← hs]
      refine Finset.sum_le_sum fun i _ => ?_
      calc q i ^ a ≤ q i ^ 1 := pow_le_pow_of_le_one (hq i) (hq1 i) ha
        _ = q i := pow_one _
    · rw [hps, hps]
      have := ps_mul_le hq hs (k - 1) (k - 1)
      rw [show k - 1 + 1 = k by omega, show k - 1 + (k - 1) + 1 = 2 * k - 1 by omega] at this
      rw [pow_two]; exact this

/-- The second moment of `x^{↓k}` under `Bin(n, t)`. -/
lemma binom_second (n k : ℕ) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) (hk : 1 ≤ k) :
    ∑ m ∈ Finset.range (n + 1), bw n m t * ((m.descFactorial k : ℝ)) ^ 2 ≤
      2 ^ k * (k.factorial : ℝ) * ((n : ℝ) ^ k * t ^ k + (n : ℝ) ^ (2 * k - 1) * t ^ (2 * k - 1)) +
        ((n.descFactorial k : ℝ) * t ^ k) ^ 2 := by
  have h39 := SpecBeyondKW.lemma_3_9 n k t h0 h1
  have h37 := SpecBeyondKW.lemma_3_7 n k t h0 h1
  have hz : (2 * (k : ℤ) - 1) = ((2 * k - 1 : ℕ) : ℤ) := by omega
  simp only [hz, zpow_natCast] at h39
  rw [h37] at h39
  set μ := (n.descFactorial k : ℝ) * t ^ k with hμ
  have hsum1 : ∑ m ∈ Finset.range (n + 1), bw n m t = 1 := bw_sum n t
  have hsum2 : ∑ m ∈ Finset.range (n + 1), bw n m t * (m.descFactorial k : ℝ) = μ := by
    rw [← h37]; rfl
  have hexp : ∑ x ∈ Finset.range (n + 1), (n.choose x : ℝ) * t ^ x * (1 - t) ^ (n - x) *
      ((x.descFactorial k : ℝ) - μ) ^ 2 =
      ∑ m ∈ Finset.range (n + 1), bw n m t * ((m.descFactorial k : ℝ)) ^ 2 - μ ^ 2 := by
    have e : ∀ m ∈ Finset.range (n + 1), (n.choose m : ℝ) * t ^ m * (1 - t) ^ (n - m) *
        ((m.descFactorial k : ℝ) - μ) ^ 2 =
        bw n m t * ((m.descFactorial k : ℝ)) ^ 2 - 2 * μ * (bw n m t * (m.descFactorial k : ℝ)) +
          μ ^ 2 * bw n m t := by
      intro m _; unfold bw; ring
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, hsum1, hsum2]
    ring
  rw [hexp] at h39
  linarith

end varhelpers

end L56

namespace L56

open C57

section varthm

variable {d : ℕ}

lemma consts (k : ℕ) (hk : 1 ≤ k) :
    let B : ℝ := 2 ^ k * (k : ℝ) ^ k
    1 ≤ B ∧ ((k : ℝ) ^ 2 + 1) ^ k ≤ B ^ 2 ∧ (k.factorial : ℝ) ≤ B ∧ (2 : ℝ) ^ k ≤ B ∧
      (k : ℝ) ^ k ≤ B ∧ (2 : ℝ) ^ (2 * k - 1) ≤ B ^ 2 ∧
      ((2 * k - 1 : ℕ) : ℝ) ^ (2 * k - 1) ≤ B ^ 2 ∧
      B ^ 6 ≤ 2 ^ (6 * k) * (k : ℝ) ^ (8 * k) := by
  intro B
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2k : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have hkk : (1 : ℝ) ≤ (k : ℝ) ^ k := one_le_pow₀ hk1
  have hB2 : B ^ 2 = 2 ^ (2 * k) * (k : ℝ) ^ (2 * k) := by
    simp only [B]; rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm k 2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [B]; nlinarith
  · rw [hB2]
    calc ((k : ℝ) ^ 2 + 1) ^ k ≤ 2 ^ k * (k : ℝ) ^ (2 * k) := K_le k hk
      _ ≤ 2 ^ (2 * k) * (k : ℝ) ^ (2 * k) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
  · simp only [B]
    calc (k.factorial : ℝ) ≤ (k : ℝ) ^ k := fact_le_pow' k
      _ = 1 * (k : ℝ) ^ k := (one_mul _).symm
      _ ≤ 2 ^ k * (k : ℝ) ^ k := mul_le_mul_of_nonneg_right h2k (by positivity)
  · simp only [B]
    calc (2 : ℝ) ^ k = 2 ^ k * 1 := (mul_one _).symm
      _ ≤ 2 ^ k * (k : ℝ) ^ k := mul_le_mul_of_nonneg_left hkk (by positivity)
  · simp only [B]
    calc (k : ℝ) ^ k = 1 * (k : ℝ) ^ k := (one_mul _).symm
      _ ≤ 2 ^ k * (k : ℝ) ^ k := mul_le_mul_of_nonneg_right h2k (by positivity)
  · rw [hB2]
    have : (1 : ℝ) ≤ (k : ℝ) ^ (2 * k) := one_le_pow₀ hk1
    calc (2 : ℝ) ^ (2 * k - 1) ≤ 2 ^ (2 * k) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ = 2 ^ (2 * k) * 1 := (mul_one _).symm
      _ ≤ 2 ^ (2 * k) * (k : ℝ) ^ (2 * k) := mul_le_mul_of_nonneg_left this (by positivity)
  · rw [hB2]
    have e1 : ((2 * k - 1 : ℕ) : ℝ) ≤ 2 * k := by
      have : 2 * k - 1 ≤ 2 * k := Nat.sub_le _ _
      exact_mod_cast this
    have e2 : (1 : ℝ) ≤ 2 * k := by linarith
    calc ((2 * k - 1 : ℕ) : ℝ) ^ (2 * k - 1) ≤ (2 * (k : ℝ)) ^ (2 * k - 1) :=
          pow_le_pow_left₀ (by positivity) e1 _
      _ ≤ (2 * (k : ℝ)) ^ (2 * k) := pow_le_pow_right₀ e2 (by omega)
      _ = 2 ^ (2 * k) * (k : ℝ) ^ (2 * k) := by rw [mul_pow]
  · simp only [B]
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm k 6]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hk1 (by omega)) (by positivity)

lemma sum_var_identity {ι : Type*} (s : Finset ι) (c w : ι → ℝ) (E : ℝ)
    (h1 : ∑ p ∈ s, c p = 1) (h2 : ∑ p ∈ s, c p * w p = E) :
    ∑ p ∈ s, c p * (w p - E) ^ 2 = ∑ p ∈ s, c p * w p ^ 2 - E ^ 2 := by
  have e : ∀ p ∈ s, c p * (w p - E) ^ 2 = c p * w p ^ 2 - 2 * E * (c p * w p) + E ^ 2 * c p := by
    intro p _; ring
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, h1, h2]
  ring

end varthm

end L56

namespace L56

open C57

section varthm2

variable {d : ℕ}

lemma var_arith (n k : ℕ) (hk : 1 ≤ k) (hkkN : k * k ≤ n) (hn : 0 < n) (t sk s2 S1 S2 : ℝ)
    (h0 : 0 ≤ t) (h1 : t ≤ 1) (hsk0 : 0 ≤ sk) (hsk1 : sk ≤ 1) (hsk2 : sk ^ 2 ≤ s2)
    (hs20 : 0 ≤ s2) (hs21 : s2 ≤ 1)
    (hS1' : S1 ≤ 2 ^ k * ((k : ℝ) ^ k + (n : ℝ) ^ k * t ^ k))
    (hS2' : S2 ≤ 2 ^ (2 * k - 1) * (((2 * k - 1 : ℕ) : ℝ) ^ (2 * k - 1) +
      (n : ℝ) ^ (2 * k - 1) * t ^ (2 * k - 1))) :
    (sk ^ 2 * (2 ^ k * (k.factorial : ℝ) * ((n : ℝ) ^ k * t ^ k +
        (n : ℝ) ^ (2 * k - 1) * t ^ (2 * k - 1))) + ((k : ℝ) ^ 2 + 1) ^ k * S1 +
        ((k : ℝ) ^ 2 + 1) ^ k * s2 * S2) / ((n.descFactorial k : ℝ)) ^ 2 ≤
      100 * 2 ^ (6 * k) * (k : ℝ) ^ (8 * k) / (n : ℝ) ^ k +
        100 * 2 ^ (6 * k) * (k : ℝ) ^ (8 * k) / n * (s2 * t ^ (2 * k - 1)) := by
  have hN1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨cB, cK, cf, c1, cp, c2, c3, cG⟩ := consts k hk
  have hX : (1 : ℝ) ≤ (n : ℝ) ^ k := one_le_pow₀ hN1
  have hY : (0 : ℝ) ≤ (n : ℝ) ^ (2 * k - 1) := by positivity
  have hTk0 : 0 ≤ t ^ k := pow_nonneg h0 k
  have hTk1 : t ^ k ≤ 1 := pow_le_one₀ h0 h1
  have hT20 : 0 ≤ t ^ (2 * k - 1) := pow_nonneg h0 _
  have hsk1' : sk ^ 2 ≤ 1 := pow_le_one₀ hsk0 hsk1
  have hK0 : (0 : ℝ) ≤ ((k : ℝ) ^ 2 + 1) ^ k := by positivity
  have hnum := fa_num (2 ^ k * (k : ℝ) ^ k) ((n : ℝ) ^ k) ((n : ℝ) ^ (2 * k - 1)) (t ^ k)
    (t ^ (2 * k - 1)) sk s2 (((k : ℝ) ^ 2 + 1) ^ k)
    (k.factorial : ℝ) (2 ^ k) ((k : ℝ) ^ k) (2 ^ (2 * k - 1)) (((2 * k - 1 : ℕ) : ℝ) ^ (2 * k - 1))
    _ S1 S2 cB hX hY hTk0 hTk1 hT20 hsk1' hsk2 hs20 hs21 hK0 cK (by positivity) cf
    (by positivity) c1 (by positivity) cp (by positivity) c2 (by positivity) c3 le_rfl hS1' hS2'
  have hYN : (n : ℝ) ^ (2 * k - 1) * n = ((n : ℝ) ^ k) ^ 2 := by
    rw [← pow_succ, ← pow_mul]; congr 1; omega
  have hDk : (n : ℝ) ^ k ≤ 2 * (n.descFactorial k : ℝ) := pow_le_two_desc n k hkkN hn
  have hR : 0 ≤ s2 * t ^ (2 * k - 1) := mul_nonneg hs20 hT20
  have hdiv := fa_div (2 ^ k * (k : ℝ) ^ k) (2 ^ (6 * k) * (k : ℝ) ^ (8 * k)) n ((n : ℝ) ^ k)
    ((n : ℝ) ^ (2 * k - 1)) (n.descFactorial k : ℝ) (s2 * t ^ (2 * k - 1)) _ cB hN1 hX hY hYN hDk
    hR hnum cG
  calc _ ≤ 100 * (2 ^ (6 * k) * (k : ℝ) ^ (8 * k)) / (n : ℝ) ^ k +
        100 * (2 ^ (6 * k) * (k : ℝ) ^ (8 * k)) / n * (s2 * t ^ (2 * k - 1)) := hdiv
    _ = _ := by ring

theorem var_le (n k : ℕ) (hk : 1 ≤ k) (hkn : (k : ℝ) ≤ Real.sqrt n)
    {ρ P : Matrix (Fin d) (Fin d) ℂ}
    (hρ : QAlgorithms.IsDensityMatrix ρ) (hP : IsProjector P) :
    ProbabilityTheory.variance (fun p : Fin 1 → ℝ => p 0) (momentLaw n (fun _ : Fin 1 => k) ρ P) ≤
      100 * 2 ^ (6 * k) * (k : ℝ) ^ (8 * k) / (n : ℝ) ^ k +
        100 * 2 ^ (6 * k) * (k : ℝ) ^ (8 * k) / n * rtr ((P * ρ * P) ^ (2 * k - 1)) := by
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have hkk : (k : ℝ) ^ 2 ≤ n := by
    have h := pow_le_pow_left₀ hk0 hkn 2
    rwa [Real.sq_sqrt (Nat.cast_nonneg n)] at h
  have hkkN : k * k ≤ n := by
    have : ((k * k : ℕ) : ℝ) ≤ n := by push_cast; nlinarith
    exact_mod_cast this
  have hkn' : k ≤ n := le_trans (Nat.le_mul_self k) hkkN
  have hn : 0 < n := by omega
  have hN1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨h0, h1, -⟩ := trace_facts hρ hP
  have hmean := mean_eq n k hk hkn' hρ hP
  have hmass : ∫ _y, (1 : ℝ) ∂(momentLaw n (fun _ : Fin 1 => k) ρ P) = 1 := by
    haveI := momentLaw_prob n (fun _ : Fin 1 => k) hρ hP
    simp
  have hE := tau_pow_facts hρ hP k hk
  have hE2 := tau_pow_facts hρ hP (2 * k - 1) (by omega)
  have hfacts := tau_ps_facts hρ hP k hk
  simp only at hfacts
  set t := rtr (P * ρ * P) with htdef
  set τ := ((((rtr (P * ρ * P) : ℝ) : ℂ)⁻¹) • (P * ρ * P)) with hτdef
  set sk := rtr (τ ^ k) with hsk
  set s2 := rtr (τ ^ (2 * k - 1)) with hs2
  set D : ℝ := (n.descFactorial k : ℝ) with hD
  set K : ℝ := ((k : ℝ) ^ 2 + 1) ^ k with hK
  have hD0 : 0 < D := by
    rw [hD]; exact_mod_cast Nat.descFactorial_pos.mpr hkn'
  obtain ⟨hsa, hsk2⟩ := hfacts
  have hsk01 := hsa k hk
  have hs201 := hsa (2 * k - 1) (by omega)
  have hK0 : 0 ≤ K := by positivity
  have hc : ∀ p ∈ (Finset.range (n + 1)).sigma
      (fun m => Fintype.piFinset (fun i : Fin 1 => eigvals (momentObs d m ((fun _ => k) i)))),
      0 ≤ bw n p.1 t *
        rtr ((List.ofFn fun i => specProj (momentObs d p.1 ((fun _ => k) i)) (p.2 i)).prod *
          tensorPower p.1 τ) := by
    intro p _
    exact mul_nonneg (bw_nonneg n p.1 h0 h1)
      (weight_nonneg d p.1 1 (fun _ => k) p.2 (tensorPower_psd (tau_psd hρ hP)))
  rw [momentLaw_eq_atoms n _ ρ P h0 h1] at hmean hmass ⊢
  rw [atoms_integral _ _ hc] at hmean hmass
  rw [atoms_variance _ _ hc, atoms_integral _ _ hc, hmean]
  simp only [mul_one] at hmass
  rw [sum_var_identity _ _ _ _ hmass hmean, Finset.sum_sigma]
  have hterm : ∀ m ∈ Finset.range (n + 1),
      ∑ x ∈ Fintype.piFinset (fun i : Fin 1 => eigvals (momentObs d m ((fun _ => k) i))),
        bw n m t * rtr ((List.ofFn fun i => specProj (momentObs d m ((fun _ => k) i)) (x i)).prod *
          tensorPower m τ) *
          (if (fun _ => k) (0 : Fin 1) ≤ m then
            x 0 * (m.descFactorial ((fun _ => k) (0 : Fin 1)) : ℝ) /
              (n.descFactorial ((fun _ => k) (0 : Fin 1)) : ℝ) else 0) ^ 2 =
      bw n m t * (((m.descFactorial k : ℝ) / D) ^ 2 *
        rtr (momentObs d m k ^ 2 * tensorPower m τ)) := by
    intro m _
    have hin := inner_moment (n := n) (k := k) (tensorPower m τ) 2 (by norm_num)
    rw [← hin, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  rw [Finset.sum_congr rfl hterm]
  -- per-`m` bound
  have hper : ∀ m ∈ Finset.range (n + 1),
      bw n m t * (((m.descFactorial k : ℝ) / D) ^ 2 * rtr (momentObs d m k ^ 2 * tensorPower m τ)) ≤
        (sk ^ 2 * (bw n m t * ((m.descFactorial k : ℝ)) ^ 2) + K * (bw n m t * (m : ℝ) ^ k) +
          K * s2 * (bw n m t * (m : ℝ) ^ (2 * k - 1))) / D ^ 2 := by
    intro m _
    have hbw := bw_nonneg n m h0 h1
    by_cases hkm : k ≤ m
    · have hb : ((m.descFactorial k : ℝ)) ^ 2 * rtr (momentObs d m k ^ 2 * tensorPower m τ) ≤
          ((m.descFactorial k : ℝ)) ^ 2 * sk ^ 2 +
            K * ((m : ℝ) ^ k + (m : ℝ) ^ (2 * k - 1) * s2) := cond_bound_any hρ hP hk hkm
      have hpos : 0 ≤ bw n m t / D ^ 2 := by positivity
      calc bw n m t * (((m.descFactorial k : ℝ) / D) ^ 2 *
            rtr (momentObs d m k ^ 2 * tensorPower m τ))
          = bw n m t / D ^ 2 * (((m.descFactorial k : ℝ)) ^ 2 *
              rtr (momentObs d m k ^ 2 * tensorPower m τ)) := by rw [div_pow]; ring
        _ ≤ bw n m t / D ^ 2 * (((m.descFactorial k : ℝ)) ^ 2 * sk ^ 2 +
              K * ((m : ℝ) ^ k + (m : ℝ) ^ (2 * k - 1) * s2)) :=
            mul_le_mul_of_nonneg_left hb hpos
        _ = _ := by ring
    · have h0' : m.descFactorial k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      rw [h0']
      simp only [Nat.cast_zero, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_mul, mul_zero, zero_add]
      have : 0 ≤ K * (bw n m t * (m : ℝ) ^ k) + K * s2 * (bw n m t * (m : ℝ) ^ (2 * k - 1)) := by
        have := hs201.1
        positivity
      positivity
  have hsum := Finset.sum_le_sum hper
  rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  set M2 := ∑ m ∈ Finset.range (n + 1), bw n m t * ((m.descFactorial k : ℝ)) ^ 2 with hM2
  set S1 := ∑ m ∈ Finset.range (n + 1), bw n m t * (m : ℝ) ^ k with hS1
  set S2 := ∑ m ∈ Finset.range (n + 1), bw n m t * (m : ℝ) ^ (2 * k - 1) with hS2
  have hB2 : M2 ≤ 2 ^ k * (k.factorial : ℝ) * ((n : ℝ) ^ k * t ^ k +
      (n : ℝ) ^ (2 * k - 1) * t ^ (2 * k - 1)) + (D * t ^ k) ^ 2 := binom_second n k t h0 h1 hk
  have hS1' : S1 ≤ 2 ^ k * ((k : ℝ) ^ k + (n : ℝ) ^ k * t ^ k) := SpecBeyondKW.lemma_3_8 n k t h0 h1
  have hS2' : S2 ≤ 2 ^ (2 * k - 1) * (((2 * k - 1 : ℕ) : ℝ) ^ (2 * k - 1) +
      (n : ℝ) ^ (2 * k - 1) * t ^ (2 * k - 1)) := SpecBeyondKW.lemma_3_8 n (2 * k - 1) t h0 h1
  set VB : ℝ := 2 ^ k * (k.factorial : ℝ) * ((n : ℝ) ^ k * t ^ k +
    (n : ℝ) ^ (2 * k - 1) * t ^ (2 * k - 1)) with hVB
  -- remove the squared mean
  have hstep : (sk ^ 2 * M2 + K * S1 + K * s2 * S2) / D ^ 2 - rtr ((P * ρ * P) ^ k) ^ 2 ≤
      (sk ^ 2 * VB + K * S1 + K * s2 * S2) / D ^ 2 := by
    rw [← hE]
    have e1 : sk ^ 2 * (D * t ^ k) ^ 2 / D ^ 2 = (sk * t ^ k) ^ 2 := by
      field_simp
    have e2 : (sk ^ 2 * M2 + K * S1 + K * s2 * S2) / D ^ 2 ≤
        (sk ^ 2 * VB + K * S1 + K * s2 * S2) / D ^ 2 + sk ^ 2 * (D * t ^ k) ^ 2 / D ^ 2 := by
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have := mul_le_mul_of_nonneg_left hB2 (sq_nonneg sk)
      rw [mul_add] at this
      linarith only [this]
    linarith [e1, e2]
  have hfin : (sk ^ 2 * VB + K * S1 + K * s2 * S2) / D ^ 2 ≤
      100 * 2 ^ (6 * k) * (k : ℝ) ^ (8 * k) / (n : ℝ) ^ k +
        100 * 2 ^ (6 * k) * (k : ℝ) ^ (8 * k) / n * (s2 * t ^ (2 * k - 1)) :=
    var_arith n k hk hkkN hn t sk s2 S1 S2 h0 h1 hsk01.1 hsk01.2 hsk2 hs201.1 hs201.2 hS1' hS2'
  have hfinal : 100 * 2 ^ (6 * k) * (k : ℝ) ^ (8 * k) / (n : ℝ) ^ k +
      100 * 2 ^ (6 * k) * (k : ℝ) ^ (8 * k) / n * (s2 * t ^ (2 * k - 1)) =
      100 * 2 ^ (6 * k) * (k : ℝ) ^ (8 * k) / (n : ℝ) ^ k +
        100 * 2 ^ (6 * k) * (k : ℝ) ^ (8 * k) / n * rtr ((P * ρ * P) ^ (2 * k - 1)) := by
    rw [← hE2]
  rw [← hfinal]
  linarith only [hsum, hstep, hfin]

end varthm2

end L56

/-- **Lemma 5.6** (bounds on the moment estimator). -/
theorem solution (d n k : ℕ) (ρ P : Matrix (Fin d) (Fin d) ℂ)
    (hρ : QAlgorithms.IsDensityMatrix ρ) (hP : IsProjector P) (hk : 1 ≤ k) :
    (k ≤ n → ∫ p, p 0 ∂(momentLaw n (fun _ : Fin 1 => k) ρ P) = rtr ((P * ρ * P) ^ k)) ∧
      ((k : ℝ) ≤ Real.sqrt n →
        ProbabilityTheory.variance (fun p : Fin 1 → ℝ => p 0) (momentLaw n (fun _ : Fin 1 => k) ρ P) ≤
          100 * 2 ^ (6 * k) * (k : ℝ) ^ (8 * k) / (n : ℝ) ^ k +
            100 * 2 ^ (6 * k) * (k : ℝ) ^ (8 * k) / n * rtr ((P * ρ * P) ^ (2 * k - 1))) :=
  ⟨fun hkn => L56.mean_eq n k hk hkn hρ hP, fun hkn => L56.var_le n k hk hkn hρ hP⟩
