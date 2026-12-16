-- Prove2me | solution 1 for XYSort.RAM.Request.buildPlan_run
-- status  : ACCEPTED   (prove)
-- author  : @orz
-- created : 2026-12-16T10:02:12.256584+00:00
-- url     : https://prove2.me/submissions/2e87d16e-f4a5-47a4-8d5c-b6557cec2d1f

import Definitions.hex_5f.hex_c9.Def_XYSortInterfaces
import Theorems.hex_a4.hex_5a.Thm_XYSort_RAM_FP_GB_splitRank_run

-- Solutions.Pivots
section
namespace XYSort
open Finset Module
variable {m q : ℕ}
namespace PivotBasis
variable {g : Fin m → Fin q → ℚ} {good P : Finset (Fin m)} {α : Fin m → Fin m → ℚ}
/-- The original real assignment obeys exactly the same change of variables. -/
theorem real_identity (h : PivotBasis g good P α) (u : Fin q → ℝ)
    (t : Fin m) (ht : t ∈ good) :
    ∑ i, (g t i : ℝ) * u i =
      ∑ j ∈ P, (α t j : ℝ) * (∑ i, (g j i : ℝ) * u i) := by
  have eq (i : Fin q) : (g t i : ℝ) = ∑ j ∈ P, (α t j : ℝ) * (g j i : ℝ) := by
    have hr : g t i = ∑ j ∈ P, α t j * g j i := by
      simpa [Finset.sum_apply] using congrFun (h.expansion _ ht).symm i
    exact_mod_cast hr
  simp_rw [eq, sum_mul, mul_assoc, mul_sum]
  rw [sum_comm]

end PivotBasis
end XYSort
end

-- Solutions.PivotGram
section
namespace XYSort.PivotBasis
open Finset
local notation "⟪" x ", " y "⟫" => inner ℝ x y
variable {m q n : ℕ} {g : Fin m → Fin q → ℚ} {good P : Finset (Fin m)}
  {α : Fin m → Fin m → ℚ}
theorem euclid_inner (x y : Fin q → ℚ) :
    ⟪euclid q x, euclid q y⟫ = ((∑ i, x i * y i : ℚ) : ℝ) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct,euclid,mul_comm]

/-- Rational dual vectors provided by the pivot system also separate
the real rows, hence linear independence survives the field extension. -/
theorem real_independent (h : PivotBasis g good P α) :
    LinearIndependent ℝ (fun i : P => euclid q (g i)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  obtain ⟨u,hu⟩ := h.realize (fun i => if i = j.val then 1 else 0)
  have dual (i : P) : ⟪euclid q (g i), euclid q u⟫ = if i = j then 1 else 0 := by
    rw [euclid_inner,hu i i.property]
    by_cases he : i = j <;> simp [he]
  have h0 := congrArg (fun x => ⟪x, euclid q u⟫) hc
  simpa [sum_inner,real_inner_smul_left,dual,mul_ite] using h0

theorem euclid_integral {x y : Fin q → ℚ} {z w : Fin q → ℤ}
    (hx : ∀ i, x i = (z i : ℚ)) (hy : ∀ i, y i = (w i : ℚ)) :
    ∃ t : ℤ, ⟪euclid q x, euclid q y⟫ = (t : ℝ) := by
  refine ⟨∑ i, z i * w i, ?_⟩
  rw [euclid_inner]
  simp [hx,hy]

theorem euclid_norm {x : Fin q → ℚ} {z : Fin q → ℤ} (hx : ∀ i, x i = (z i : ℚ)) :
    ‖euclid q x‖ ≤ (Forest.mass z : ℝ) := by
  apply (sq_le_sq₀ (norm_nonneg _) (Nat.cast_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq]
  refine (sum_sq_le_sq_sum_of_nonneg (fun i _ => norm_nonneg _)).trans ?_
  have eq : (∑ i, ‖(euclid q x).ofLp i‖) = (Forest.mass z : ℝ) := by
    unfold Forest.mass
    rw [Nat.cast_sum]
    apply sum_congr rfl
    intro i _
    change ‖(x i : ℝ)‖ = ((z i).natAbs : ℝ)
    rw [hx,Real.norm_eq_abs,Rat.cast_intCast,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  rw [eq]

/-- The full-dimensional Euclidean rows satisfy all three hypotheses
of the Gram determinant and weight argument in Section 5.3. -/
theorem euclid_data (h : PivotBasis g good P α) (hn : 0 < n)
    (hg : ∀ t ∈ good, ∃ z : Fin q → ℤ, (∀ i, g t i = (z i : ℚ)) ∧ Forest.mass z ≤ n^4) :
    (∀ i ∈ good, ‖euclid q (g i)‖ ≤ (n:ℝ)^5) ∧
    LinearIndependent ℝ (fun j : P => euclid q (g j)) ∧
    (∀ i j : P, ∃ z : ℤ, ⟪euclid q (g i), euclid q (g j)⟫ = (z:ℝ)) := by
  let f := fun i : P => euclid q (g i)
  have hint (i j : P) : ∃ t : ℤ, ⟪f i,f j⟫ = (t : ℝ) := by
    obtain ⟨z,hz,_⟩ := hg _ (h.subset i.property)
    obtain ⟨w,hw,_⟩ := hg _ (h.subset j.property)
    exact euclid_integral hz hw
  have hnorm (i : Fin m) (hi : i ∈ good) : ‖euclid q (g i)‖ ≤ (n:ℝ)^5 := by
    obtain ⟨z,hz,hm⟩ := hg i hi
    refine (euclid_norm hz).trans ?_
    exact_mod_cast hm.trans (Nat.pow_le_pow_right hn (by decide : 4 ≤ 5))
  exact ⟨hnorm,h.real_independent,hint⟩

end XYSort.PivotBasis
end

-- Solutions.GramWeights
section
namespace XYSort
open Finset Matrix InnerProductSpace
variable {ι E : Type*} [Fintype ι] [LinearOrder ι] [LocallyFiniteOrderBot ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "⟪" x ", " y "⟫" => inner ℝ x y
private theorem gs_diag (f : ι → E) (i : ι) :
    ⟪gramSchmidt ℝ f i, f i⟫ = ‖gramSchmidt ℝ f i‖^2 := by
  rw [gramSchmidt_def'' ℝ f i,inner_add_right,real_inner_self_eq_norm_sq,inner_sum]
  refine add_eq_left.mpr (sum_eq_zero ?_)
  intro j hj
  rw [inner_smul_right,gramSchmidt_orthogonal ℝ f (mem_Iio.mp hj).ne',mul_zero]

/-- Factor the Gram matrix into a unit lower triangular matrix and an
upper triangular matrix whose diagonal consists of squared residual norms. -/
theorem gram_det_product (f : ι → E) :
    (gram ℝ f).det = (∏ i, ‖gramSchmidt ℝ f i‖)^2 := by
  let G := gramSchmidt ℝ f
  let B : Matrix ι ι ℝ := Matrix.of fun i j => ⟪G i, f j⟫
  let c := fun i j => ⟪G j, f i⟫ / ‖G j‖^2
  let A : Matrix ι ι ℝ := Matrix.of fun i j =>
    (if i = j then 1 else 0) + (if j < i then c i j else 0)
  have ha : A.IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    simp [A,hij.ne,hij.not_gt]
  have hb : B.IsUpperTriangular := by
    intro i j hij
    exact gramSchmidt_inv_triangular ℝ f (show j < i from hij)
  have factor : gram ℝ f = A * B := by
    ext i j
    rw [gram_apply,mul_apply]
    have eq := congrArg (fun v => ⟪v, f j⟫) (gramSchmidt_def'' ℝ f i)
    rw [inner_add_left,sum_inner] at eq
    simp_rw [real_inner_smul_left] at eq
    rw [eq]
    have flt : univ.filter (fun k => k < i) = Finset.Iio i := by ext; simp
    simp only [A,of_apply,add_mul,ite_mul,zero_mul,one_mul,sum_add_distrib,
      sum_ite_eq,mem_univ,if_true,← sum_filter,flt]
    rfl
  rw [factor,det_mul,det_of_isLowerTriangular A ha,det_of_isUpperTriangular hb]
  have diag : ∀ i, B i i = ‖G i‖^2 := gs_diag f
  have unit : ∀ i, A i i = 1 := by simp [A]
  simp_rw [diag,unit,prod_const_one,one_mul,prod_pow]
  rfl

theorem gs_distance (f : ι → E) (hf : LinearIndependent ℝ f) (i : ι)
    (y : E) (hy : y ∈ Submodule.span ℝ (f '' Set.Iio i)) :
    ‖gramSchmidt ℝ f i‖ ≤ ‖f i - y‖ := by
  have orth : ⟪gramSchmidt ℝ f i, y⟫ = 0 := by
    induction hy using Submodule.span_induction with
    | mem v h =>
      obtain ⟨j,hj,rfl⟩ := h
      exact gramSchmidt_inv_triangular ℝ f hj
    | zero => exact inner_zero_right _
    | add x z _ _ hx hz => rw [inner_add_right,hx,hz,add_zero]
    | smul a x _ hx => rw [inner_smul_right,hx,mul_zero]
  have h := real_inner_le_norm (gramSchmidt ℝ f i) (f i - y)
  rw [inner_sub_right,orth,sub_zero,gs_diag,pow_two] at h
  exact le_of_mul_le_mul_left h (norm_pos_iff.mpr (gramSchmidt_ne_zero i hf))

end XYSort
end

-- Solutions.CoeffBound
section
namespace XYSort.CoeffBound
open Finset
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Prefix sums are the residual vectors in the reverse scan of Claim 5.2. -/
noncomputable def partialRow (P : ℕ → E) (a : ℕ → ℝ) (i : ℕ) :=
  ∑ j ∈ range i, a j • P j

/-- The distance of the new pivot from the old span lower bounds the
norm of any combination with a specified coefficient at this pivot. -/
theorem project (P : ℕ → E) (a : ℕ → ℝ) {ρ : ℝ} {i : ℕ}
    (hρ : ∀ y ∈ Submodule.span ℝ (P '' Set.Iio i), ρ ≤ ‖P i - y‖) :
    |a i| * ρ ≤ ‖partialRow P a (i+1)‖ := by
  by_cases ha : a i = 0
  · simp [ha]
  let S := Submodule.span ℝ (P '' Set.Iio i)
  have hy : partialRow P a i ∈ S := by
    apply S.sum_mem
    intro j hj
    apply S.smul_mem
    apply Submodule.subset_span
    exact Set.mem_image_of_mem P (show j ∈ Set.Iio i from mem_range.mp hj)
  have hh := hρ _ (S.neg_mem (S.smul_mem (a i)⁻¹ hy))
  apply (mul_le_mul_of_nonneg_left hh (abs_nonneg (a i))).trans
  rw [← Real.norm_eq_abs,← norm_smul,sub_neg_eq_add,smul_add,smul_inv_smul₀ ha,add_comm]
  simp only [partialRow,sum_range_succ,le_refl]

/-- One subtraction bounds both the coefficient times the row length
budget and the length of the new residual. -/
theorem reverse_step (P : ℕ → E) (a : ℕ → ℝ) {ρ U : ℝ} {w i : ℕ}
    (hu : 0 < U) (hp : ‖P i‖ ≤ U)
    (hρ : ∀ y ∈ Submodule.span ℝ (P '' Set.Iio i), ρ ≤ ‖P i - y‖)
    (hw : 4 * U ≤ ρ * 2^w) :
    |a i| * U ≤ ‖partialRow P a (i+1)‖ * 2^w ∧
     ‖partialRow P a i‖ ≤ ‖partialRow P a (i+1)‖ * 2^w := by
  have hr : ρ ≤ U := by
    have h := hρ 0 (Submodule.zero_mem _)
    rw [sub_zero] at h
    exact h.trans hp
  have pow : (4 : ℝ) ≤ 2^w := by
    apply (mul_le_mul_iff_left₀ hu).mp
    rw [mul_comm ((2 : ℝ)^_) U]
    exact hw.trans (mul_le_mul_of_nonneg_right hr (by positivity))
  have coeff : 4 * (|a i| * U) ≤ ‖partialRow P a (i+1)‖ * 2^w := by
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left hw (abs_nonneg (a i))).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (project P a hρ) (by positivity))
  have haux := mul_le_mul_of_nonneg_left pow (norm_nonneg (partialRow P a (i+1)))
  constructor
  · linarith only [coeff,haux,norm_nonneg (partialRow P a (i+1))]
  · have htri : ‖partialRow P a i‖ ≤ ‖partialRow P a (i+1)‖ + |a i| * U := by
      calc
        _ = ‖partialRow P a (i+1) - a i • P i‖ := by
          simp [partialRow,sum_range_succ]
        _ ≤ _ := (norm_sub_le _ _).trans (add_le_add le_rfl
          (by rw [norm_smul,Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left hp (abs_nonneg _)))
    linarith only [htri,coeff,haux,norm_nonneg (partialRow P a (i+1))]

/-- Claim 5.2, indexed from zero. No weight before j enters the bound. -/
theorem coefficient_bound (P : ℕ → E) (a ρ : ℕ → ℝ) (w : ℕ → ℕ) {r j : ℕ} {U : ℝ}
    (hu : 0 < U) (hp : ∀ i < r, ‖P i‖ ≤ U)
    (hρ : ∀ i < r, ∀ y ∈ Submodule.span ℝ (P '' Set.Iio i), ρ i ≤ ‖P i - y‖)
    (hw : ∀ i < r, 4 * U ≤ ρ i * 2^(w i))
    (hrow : ‖∑ i ∈ range r, a i • P i‖ ≤ U) (hj : j < r) :
    |a j| ≤ 2^(∑ i ∈ Ico j r, w i) := by
  have extend (i : ℕ) (hi : i < r)
      (h : ‖partialRow P a (i+1)‖ ≤ U * 2^(∑ k ∈ Ico (i+1) r, w k)) :
      ‖partialRow P a (i+1)‖ * 2^(w i) ≤ U * 2^(∑ k ∈ Ico i r, w k) := by
    have eq : Ico i r = insert i (Ico (i+1) r) := by
      ext x
      simp only [mem_Ico,mem_insert]
      omega
    rw [eq,sum_insert (by simp),add_comm (w i),pow_add,← mul_assoc]
    exact mul_le_mul_of_nonneg_right h (by positivity)
  have hr : ‖partialRow P a (j+1)‖ ≤ U * 2^(∑ k ∈ Ico (j+1) r, w k) := by
    apply Nat.decreasingInduction' (P := fun i =>
        ‖partialRow P a i‖ ≤ U * 2^(∑ k ∈ Ico i r, w k)) _ hj
    · simpa [partialRow] using hrow
    intro i hi _ ih
    exact (reverse_step P a hu (hp i hi) (hρ i hi) (hw i hi)).2.trans (extend i hi ih)
  apply (mul_le_mul_iff_left₀ hu).mp
  rw [mul_comm ((2 : ℝ)^_) U]
  exact (reverse_step P a hu (hp j hj) (hρ j hj) (hw j hj)).1.trans (extend j hj hr)

end XYSort.CoeffBound
end

-- Solutions.BinCuts
section
namespace XYSort
open Finset
theorem binReverse_step {i N : ℕ} (W : ℕ → ℕ) (hi : i < N) :
    binReverse N W i = binReverse N W (i+1) + 4 * W i - 1 := by
  unfold binReverse
  rw [show N-i = N-(i+1)+1 by omega, binScan, show N-1-(N-(i+1)) = i by omega]

theorem mem_allowedCuts {N c : ℕ} {W : ℕ → ℕ} :
    c ∈ allowedCuts N W ↔ c + 1 < N ∧ binScan W (c+1) = 0 ∧ binReverse N W (c+1) = 0 := by
  simp only [allowedCuts, forbiddenCuts, mem_sdiff, mem_range, mem_filter]
  omega

/-- Track weight and number of nonzero counter states across an interval
in each direction. A nonzero output costs one subtraction. -/
private theorem scan_interval {N a b : ℕ} (W : ℕ → ℕ) (hab : a ≤ b) (hb : b ≤ N) :
    let S := 4 * ∑ i ∈ Ico a b, W i
    binScan W a + S ≤ binScan W b + (b-a) ∧
    binReverse N W b + S ≤ binReverse N W a + (b-a) ∧
    binScan W b + (∑ i ∈ Ico a b, if 0 < binScan W (i+1) then 1 else 0) ≤
      binScan W a + S ∧
    binReverse N W a + (∑ i ∈ Ico a b, if 0 < binReverse N W i then 1 else 0) ≤
      binReverse N W b + S := by
  induction b,hab using Nat.le_induction with
  | base => simp
  | succ i hi ih =>
    obtain ⟨h₁,h₂,h₃,h₄⟩ := ih (by omega)
    have e := binReverse_step W hb
    simp only [sum_Ico_succ_top hi]
    have f : binScan W (i+1) = binScan W i + 4 * W i - 1 := by rw [binScan]
    split_ifs <;> exact ⟨by omega,by omega,by omega,by omega⟩

/-- Every allowed cut obeys (4) for all intervals crossing the cut. -/
theorem allowedCuts_bound {N : ℕ} {W : ℕ → ℕ} {a b c : ℕ}
    (hc : c ∈ allowedCuts N W) (ha : a ≤ c) (hb : c < b) (hN : b < N) :
    4 * (∑ i ∈ Icc a b, W i) ≤ b-a+1 := by
  obtain ⟨_,hf,hr⟩ := mem_allowedCuts.mp hc
  have hfwd := (scan_interval (N := N) W (show a ≤ c+1 by omega) (by omega)).1
  have hbwd := (scan_interval (N := N) W (show c+1 ≤ b+1 by omega) hN).2.1
  rw [← Ico_add_one_right_eq_Icc, ← sum_Ico_consecutive W
    (show a ≤ c+1 by omega) (show c+1 ≤ b+1 by omega)]
  omega

end XYSort
end

-- Solutions.Residues
section
namespace XYSort
open Finset
variable {ι : Type} {H J : ℕ}
theorem discarded_separation {rows : Finset ι} {bin : ι → ℕ} {cuts : Finset ℕ} {t : ι}
    (ht : t ∈ rows) (hkeep : t ∉ discarded rows bin cuts J) {a : ℕ}
    (earlier : ∃ c ∈ cuts, a ≤ c ∧ c < bin t) : J < bin t - a := by
  obtain ⟨c,hc,ha,hb⟩ := earlier
  by_contra! he
  exact hkeep (mem_filter.mpr ⟨ht,c,hc,hb,by omega⟩)

/-- A row in bin b can only be lost to a cut at b-1, ..., b-J.
Overlapping discard intervals and forbidden cuts only improve the bound. -/
theorem lost_residues_le (allowed : Finset ℕ) (H J b : ℕ) :
    ((range H).filter fun r => ∃ c ∈ cutResidue allowed H r, c < b ∧ b - c ≤ J).card ≤ J := by
  have h : ((range H).filter fun r => ∃ c ∈ cutResidue allowed H r, c < b ∧ b - c ≤ J)
      ⊆ (range J).image (fun i => (b - 1 - i) % H) := by
    intro r hr
    obtain ⟨_,c,hc,hb,hJ⟩ := mem_filter.mp hr
    refine mem_image.mpr ⟨b - 1 - c,mem_range.mpr (by omega),?_⟩
    rw [show b - 1 - (b - 1 - c) = c by omega]
    exact (mem_filter.mp hc).2
  exact (card_le_card h).trans (card_image_le.trans (le_of_eq (card_range J)))

theorem total_discarded (rows : Finset ι) (bin : ι → ℕ) (allowed : Finset ℕ) (H J : ℕ) :
    (∑ r ∈ range H, (discarded rows bin (cutResidue allowed H r) J).card) ≤ rows.card * J := by
  simp only [discarded,card_filter]
  rw [sum_comm,← sum_const_nat (s := rows) (m := J) (f := fun _ => J) (fun _ _ => rfl)]
  apply sum_le_sum
  intro t _
  simpa only [card_filter] using lost_residues_le allowed H J (bin t)

end XYSort
end

-- Solutions.GapStability
section
namespace XYSort.Forest
open Finset
variable {I : Type} [Fintype I]
theorem eval_weight_sub (u d : I → ℝ) (c : I → ℤ) :
    eval (u-d) c = eval u c - eval d c := by simp [eval,mul_sub,sum_sub_distrib]

theorem eval_le_mass {u : I → ℝ} {c : I → ℤ} {B : ℝ}
    (h : ∀ i, c i ≠ 0 → |u i| ≤ B) :
    |eval u c| ≤ (mass c : ℝ) * B := by
  unfold mass eval
  rw [Nat.cast_sum,sum_mul]
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply sum_le_sum
  intro i _
  by_cases hi : c i = 0
  · simp [hi]
  rw [abs_mul,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  exact mul_le_mul_of_nonneg_left (h _ hi) (Nat.cast_nonneg _)

/-- Equation (2) and stability under relative n⁻⁵ error. Coordinates may
represent both the shared variables u (dᵢ = 0) and the gaps (uᵢ = 0). -/
theorem gap_stability_scalar {n : ℕ} (hn : 0 < n) {c : I → ℤ} {b : ℝ} {d D : I → ℝ}
    {g : ℝ} (hg : 0 < g) (hm : mass c ≤ n^4) (he : b + eval d c = 2*g)
    (hd : ∀ i, c i ≠ 0 → 0 ≤ d i ∧ d i ≤ g)
    (hD : ∀ i, c i ≠ 0 → |d i - D i| ≤ d i / (n:ℝ)^5) :
    |b| ≤ (2+(n:ℝ)^4)*g ∧
    |b + eval D c - 2*g| ≤ g/n ∧ g ≤ b + eval D c := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hm' : (mass c : ℝ) ≤ (n:ℝ)^4 := by exact_mod_cast hm
  have h1 : |eval d c| ≤ (n:ℝ)^4 * g := by
    apply le_trans (eval_le_mass _) (mul_le_mul_of_nonneg_right hm' hg.le)
    intro i hi
    exact (abs_of_nonneg (hd i hi).1).le.trans (hd i hi).2
  have h2 : |eval (d-D) c| ≤ g/n := by
    have hb : ∀ i, c i ≠ 0 → |(d-D) i| ≤ g/(n:ℝ)^5 := by
      intro i hi
      exact (hD i hi).trans (div_le_div_of_nonneg_right (hd i hi).2 (by positivity))
    calc
      _ ≤ (mass c : ℝ) * (g/(n:ℝ)^5) := eval_le_mass hb
      _ ≤ (n:ℝ)^4 * (g/(n:ℝ)^5) := mul_le_mul_of_nonneg_right hm' (by positivity)
      _ = _ := by field_simp
  rw [eval_weight_sub] at h2
  have eq : b + eval D c - 2*g = eval D c - eval d c := by linarith only [he]
  rw [eq,abs_sub_comm]
  refine ⟨?_,h2,?_⟩
  · rw [abs_le] at h1 ⊢
    constructor <;> linarith only [he,h1.1,h1.2,hg]
  · linarith only [he,(abs_le.mp h2).2,div_le_self hg.le hn']

end XYSort.Forest
end

-- Solutions.BlockFeasible
section
namespace XYSort
open Finset
open scoped Classical
namespace Blocks
/-- All cuts under consideration are sufficiently far from this row and satisfy (4). -/
def safeRow (C : Finset ℕ) (W : ℕ → ℕ) (ℓ b : ℕ) : Prop :=
  ∀ a, (∃ c ∈ C, a ≤ c ∧ c < b) →
    100 * ℓ ≤ b - a ∧ 4 * (∑ i ∈ Icc a b, W i) ≤ b - a + 1

theorem bin_growth {μ : ℕ → ℝ} {a b : ℕ}
    (doubling : ∀ i < b, 2 * μ i ≤ μ (i+1)) (hab : a ≤ b) :
    (2:ℝ)^(b-a) * μ a ≤ μ b := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [show b + 1 - a = b - a + 1 by omega, pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ih (fun i hi => doubling i (by omega)))
      (by norm_num : (0:ℝ) ≤ 2)).trans (doubling b (by omega))

/-- Integer exponents suffice. The factor lost to coefficients, the original
variable, and the n^50 target together uses at most 1 + 59ℓ + w bits. -/
theorem loss_exponents {n ℓ w L : ℕ}
    (hn : 2 ≤ n) (hℓ : n ≤ 2^ℓ) (hJ : 100 * ℓ ≤ L) (hw : 4 * w ≤ L + 1) :
    2 * (n:ℝ)^59 * 2^w ≤ (2:ℝ)^L := by
  have hpos : 0 < ℓ := Nat.pos_of_ne_zero (by
    intro he
    rw [he, pow_zero] at hℓ
    omega)
  have hnr : (n:ℝ) ≤ 2^ℓ := by exact_mod_cast hℓ
  calc
    _ ≤ 2 * ((2:ℝ)^ℓ)^59 * 2^w := by gcongr
    _ = (2:ℝ)^(1 + ℓ * 59 + w) := by rw [pow_add, pow_add, pow_one, pow_mul]
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)

/-- The contribution of a single omitted variable in (3), including its coefficient. -/
theorem omitted_term {μ : ℕ → ℝ} {n ℓ a b w : ℕ} {g α x : ℝ}
    (hn : 2 ≤ n) (hℓ : n ≤ 2^ℓ)
    (hJ : 100 * ℓ ≤ b - a) (hw : 4 * w ≤ b - a + 1) (hab : a ≤ b)
    (doubling : ∀ i < b, 2 * μ i ≤ μ (i+1)) (hμ : 0 < μ a) (hg : μ b ≤ g)
    (hα : |α| ≤ (n:ℝ)^4 * 2^w) (hx : |x| ≤ 2 * (n:ℝ)^5 * μ a) :
    |α * x| ≤ g / (n:ℝ)^50 := by
  have hn' : 0 < n := by omega
  rw [abs_mul, le_div_iff₀ (by positivity)]
  calc
    _ ≤ ((n:ℝ)^4 * 2^w) * (2 * (n:ℝ)^5 * μ a) * (n:ℝ)^50 := by gcongr
    _ = 2 * (n:ℝ)^59 * 2^w * μ a := by ring
    _ ≤ (2:ℝ)^(b-a) * μ a :=
      mul_le_mul_of_nonneg_right (loss_exponents hn hℓ hJ hw) hμ.le
    _ ≤ g := (bin_growth doubling hab).trans hg

variable {P G : Type} [Fintype P] [Fintype G]
variable {C : Finset ℕ} {W : ℕ → ℕ} {μ : ℕ → ℝ}
variable {n ℓ b : ℕ} {g : ℝ}
/-- Bound the sum of omitted terms for either family of variables. -/
theorem omitted_sum
    (hn : 2 ≤ n) (hℓ : n ≤ 2^ℓ) (hs : safeRow C W ℓ b)
    (doubling : ∀ i < b, 2 * μ i ≤ μ (i+1)) (hμ : ∀ i ≤ b, 0 < μ i)
    (hbg : μ b ≤ g)
    (bin : P → ℕ) (α x : P → ℝ)
    (ha : ∀ j, α j ≠ 0 → bin j ≤ b)
    (hα : ∀ j, α j ≠ 0 → |α j| ≤ (n:ℝ)^4 * 2^(∑ i ∈ Icc (bin j) b, W i))
    (hx : ∀ j, α j ≠ 0 → |x j| ≤ 2 * (n:ℝ)^5 * μ (bin j)) :
    (∑ j with ¬localBin C b (bin j), α j * x j) ≤
      Fintype.card P * (g / (n:ℝ)^50) := by
  have hg := (hμ b le_rfl).trans_le hbg
  calc
    _ ≤ ∑ _j ∈ univ.filter (fun j => ¬localBin C b (bin j)), g / (n:ℝ)^50 := by
      apply sum_le_sum
      intro j hj
      by_cases hj' : α j = 0
      · rw [hj',zero_mul]
        positivity
      have hab := ha j hj'
      have hcut : ∃ c ∈ C, bin j ≤ c ∧ c < b := by
        by_contra h
        exact (mem_filter.mp hj).2 ⟨hab,h⟩
      obtain ⟨hJ,hw⟩ := hs _ hcut
      exact (le_abs_self _).trans
        (omitted_term hn hℓ hJ hw hab doubling (hμ _ hab) hbg (hα j hj') (hx j hj'))
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) (by positivity)

theorem kept_safe {T : Type} {H r N : ℕ} {rows : Finset T} {bin : T → ℕ} {t : T}
    (ht : t ∈ rows) (hb : bin t < N)
    (hkeep : t ∉ discarded rows bin (cutResidue (allowedCuts N W) H r) (100 * ℓ)) :
    safeRow (cutResidue (allowedCuts N W) H r) W ℓ (bin t) := by
  intro a ha
  refine ⟨(discarded_separation ht hkeep ha).le,?_⟩
  obtain ⟨c,hc,hac,hcb⟩ := ha
  exact allowedCuts_bound (mem_filter.mp hc).1 hac hcb hb

theorem pivot_size (hn : 2 ≤ n) {d v ν : ℝ} (hν : 0 < ν)
    (hd : d < 2 * ν) (hv : |v| ≤ (2+(n:ℝ)^4)*d) :
    |v| ≤ 2 * (n:ℝ)^5 * ν := by
  have h : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hfour : (2:ℝ) ≤ (n:ℝ)^4 :=
    h.trans (by simpa using pow_le_pow_right₀ (a := (n:ℝ)) (by linarith) (show 1 ≤ 4 by decide))
  have hfive : 2 + (n:ℝ)^4 ≤ (n:ℝ)^5 := by
    rw [pow_succ]
    linarith only [hfour, mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (n:ℝ)^4)]
  calc
    _ ≤ _ := hv
    _ ≤ (n:ℝ)^5 * (2 * ν) :=
      (mul_le_mul_of_nonneg_left hd.le (by positivity : 0 ≤ 2+(n:ℝ)^4)).trans
        (mul_le_mul_of_nonneg_right hfive (by positivity))
    _ = _ := by ring

/-- Claim 5.3, one row. The row has gap g, pivot times in bins p and gap times
in bins s. The bound on the number of variables is weaker than the O(n)
bound supplied by the forests. -/
theorem feasible_row (hn : 2 ≤ n) (hℓ : n ≤ 2^ℓ)
    (hcount : Fintype.card P + Fintype.card G < n^50)
    (hs : safeRow C W ℓ b) (doubling : ∀ i < b, 2 * μ i ≤ μ (i+1))
    (hμ : ∀ i ≤ b, 0 < μ i) (hbg : μ b ≤ g)
    (p : P → ℕ) (s : G → ℕ) (α : P → ℝ) (c : G → ℤ)
    (v : P → ℝ) (d D : G → ℝ)
    (hp : ∀ j, α j ≠ 0 → p j ≤ b)
    (hα : ∀ j, α j ≠ 0 → |α j| ≤ 2^(∑ i ∈ Icc (p j) b, W i))
    (hv : ∀ j, α j ≠ 0 → |v j| ≤ 2 * (n:ℝ)^5 * μ (p j))
    (hc : Forest.mass c ≤ n^4)
    (hd : ∀ i, c i ≠ 0 → s i ≤ b ∧ μ (s i) ≤ d i ∧ d i < 2 * μ (s i) ∧ d i ≤ g)
    (hD : ∀ i, c i ≠ 0 → |d i - D i| ≤ d i / (n:ℝ)^5)
    (he : (∑ j, α j * v j) + Forest.eval d c = 2*g) :
    0 < blockForm C b p s α c v D := by
  let D' : G → ℝ := fun i => if localBin C b (s i) then D i else d i
  have hn' : 0 < n := by omega
  have hpw (k : ℕ) : (1:ℝ) ≤ (n:ℝ)^k := by exact_mod_cast Nat.one_le_pow k n hn'
  have hg := (hμ b le_rfl).trans_le hbg
  have hd0 (i) (hi : c i ≠ 0) := (hμ _ (hd i hi).1).le.trans (hd i hi).2.1
  have lower : g ≤ (∑ j, α j * v j) + Forest.eval D' c := by
    refine (Forest.gap_stability_scalar hn' hg hc he
      (fun i hi => ⟨hd0 i hi,(hd i hi).2.2.2⟩) ?_).2.2
    intro i hi
    dsimp [D']
    split
    · exact hD i hi
    · rw [sub_self,abs_zero]
      exact div_nonneg (hd0 i hi) (by positivity)
  have A : (∑ j with ¬localBin C b (p j), α j * v j) ≤
      Fintype.card P * (g / (n:ℝ)^50) := by
    refine omitted_sum hn hℓ hs doubling hμ hbg p α v hp ?_ hv
    intro j hj
    exact (hα j hj).trans (le_mul_of_one_le_left (by positivity) (hpw 4))
  have B : (∑ i with ¬localBin C b (s i), (c i : ℝ) * d i) ≤
      Fintype.card G * (g / (n:ℝ)^50) := by
    refine omitted_sum hn hℓ hs doubling hμ hbg s (fun i => c i) d ?_ ?_ ?_
    · intro i hi
      exact (hd i (by exact_mod_cast hi)).1
    · intro i _
      have hci : (c i).natAbs ≤ n^4 :=
        (single_le_sum (f := fun j => (c j).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans hc
      rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
      exact le_trans (by exact_mod_cast hci : ((c i).natAbs:ℝ) ≤ (n:ℝ)^4)
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))
    · intro i hi
      have hi' : c i ≠ 0 := by exact_mod_cast hi
      rw [abs_of_nonneg (hd0 i hi')]
      exact (hd i hi').2.2.1.le.trans (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (by norm_num) (hpw 5)) (hμ _ (hd i hi').1).le)
  have htotal : Fintype.card P * (g / (n:ℝ)^50) + Fintype.card G * (g / (n:ℝ)^50) < g := by
    rw [← add_mul]
    have hnr : (Fintype.card P:ℝ) + Fintype.card G < (n:ℝ)^50 := by exact_mod_cast hcount
    exact (mul_lt_mul_of_pos_right hnr (by positivity : 0 < g / (n:ℝ)^50)).trans_eq
      (mul_div_cancel₀ _ (by positivity))
  have splitD : Forest.eval D' c =
      (∑ i with localBin C b (s i), (c i : ℝ) * D i) +
      ∑ i with ¬localBin C b (s i), (c i : ℝ) * d i := by
    unfold Forest.eval
    simp only [D', mul_ite]
    exact sum_ite _ _
  rw [splitD, ← sum_filter_add_sum_filter_not univ (fun j => localBin C b (p j))
    (fun j => α j * v j)] at lower
  unfold blockForm
  linarith only [A,B,lower,htotal]

theorem sum_binWeight {ι : Type} (S : Finset ι) (p w : ι → ℕ) (B : Finset ℕ) :
    ∑ i ∈ B, binWeight S p w i = ∑ j ∈ S with p j ∈ B, w j := by
  simp only [binWeight, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_ite_eq]

/-- The same bridge for pivots indexed by their original comparison times. -/
theorem coefficient_by_time {ι : Type} [LinearOrder ι] {S : Finset ι}
    {p w : ι → ℕ} {α : ι → ℝ} {t : ι}
    (hmono : Monotone p)
    (hα : ∀ j ∈ S.filter (· ≤ t),
      |α j| ≤ 2 ^ (∑ i ∈ S.filter (fun i => j ≤ i ∧ i ≤ t), w i))
    (j : ι) (hj : j ∈ S.filter (· ≤ t)) :
    |α j| ≤ 2^(∑ i ∈ Icc (p j) (p t), binWeight S p w i) := by
  rw [sum_binWeight]
  refine (hα _ hj).trans (pow_le_pow_right₀ (by norm_num) (sum_le_sum_of_subset ?_))
  intro i hi
  obtain ⟨hi,hji,hit⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hi, mem_Icc.mpr ⟨hmono hji, hmono hit⟩⟩

end Blocks
end XYSort
end

-- Solutions.PivotBound
section
namespace XYSort
open Finset
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Apply the reverse scan in chronological order to an arbitrary finite
set of pivot times. Gaps in the pivot schedule need no placeholder weights. -/
theorem CoeffBound.ordered_bound {T : Type*} [LinearOrder T] (S : Finset T)
    (v : T → E) (a ρ : T → ℝ) (w : T → ℕ) {U : ℝ} (hu : 0 < U)
    (hp : ∀ i ∈ S, ‖v i‖ ≤ U)
    (hρ : ∀ i ∈ S, ∀ y ∈ Submodule.span ℝ (v '' ↑(S.filter (· < i))), ρ i ≤ ‖v i - y‖)
    (hw : ∀ i ∈ S, 4 * U ≤ ρ i * 2^(w i))
    (hrow : ‖∑ i ∈ S, a i • v i‖ ≤ U) {j : T} (hj : j ∈ S) :
    |a j| ≤ 2^(∑ i ∈ S.filter (j ≤ ·), w i) := by
  let e := S.orderEmbOfFin rfl
  let f (x : ℕ) := if h : x < S.card then e ⟨x,h⟩ else j
  have fe (i : Fin S.card) : f i.val = e i := dif_pos i.isLt
  have mem (i : ℕ) (hi : i < S.card) : f i ∈ S := by
    rw [fe ⟨i,hi⟩]
    exact orderEmbOfFin_mem S rfl _
  have surj (i : T) (hi : i ∈ S) : ∃ x : Fin S.card, e x = i := by
    change i ∈ Set.range e
    rwa [range_orderEmbOfFin]
  have lt {x y : ℕ} (hx : x < S.card) (hy : y < S.card) : f x < f y ↔ x < y := by
    rw [fe ⟨x,hx⟩,fe ⟨y,hy⟩,OrderEmbedding.lt_iff_lt]
    rfl
  have inj (x y : ℕ) (hx : x < S.card) (hy : y < S.card) (eq : f x = f y) : x = y := by
    rw [fe ⟨x,hx⟩,fe ⟨y,hy⟩] at eq
    exact congrArg Fin.val (e.injective eq)
  obtain ⟨k,hk⟩ := surj j hj
  have kj := (fe k).trans hk
  have row : ‖∑ i ∈ range S.card, a (f i) • v (f i)‖ ≤ U := by
    apply le_trans (b := ‖∑ i ∈ S, a i • v i‖) _ hrow
    apply le_of_eq
    congr 1
    refine sum_bij (fun i _ => f i) (fun i hi => mem i (mem_range.mp hi))
      (fun i hi u hu => inj i u (mem_range.mp hi) (mem_range.mp hu)) ?_ (fun _ _ => rfl)
    intro b hb
    obtain ⟨x,hx⟩ := surj b hb
    exact ⟨x.val,mem_range.mpr x.isLt,(fe x).trans hx⟩
  have dist (i : ℕ) (hi : i < S.card) :
      ∀ y ∈ Submodule.span ℝ ((v ∘ f) '' Set.Iio i), ρ (f i) ≤ ‖v (f i) - y‖ := by
    intro y hy
    refine hρ _ (mem i hi) y (Submodule.span_mono ?_ hy)
    rintro _ ⟨x,hx,rfl⟩
    have hx' : x < S.card := lt_trans hx hi
    exact ⟨f x,mem_filter.mpr ⟨mem x hx',(lt hx' hi).mpr hx⟩,rfl⟩
  have weight : (∑ i ∈ Ico k.val S.card, w (f i)) = ∑ i ∈ S.filter (j ≤ ·), w i := by
    refine sum_bij (fun i _ => f i) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro i hi
      obtain ⟨h1,h2⟩ := mem_Ico.mp hi
      rw [← kj]
      exact mem_filter.mpr ⟨mem i h2,le_of_not_gt (mt (lt h2 k.isLt).mp (not_lt.mpr h1))⟩
    · intro i hi u hu
      exact inj i u (mem_Ico.mp hi).2 (mem_Ico.mp hu).2
    · intro b hb
      obtain ⟨h1,h2⟩ := mem_filter.mp hb
      obtain ⟨x,hx⟩ := surj b h1
      have fx := (fe x).trans hx
      refine ⟨x.val,mem_Ico.mpr ⟨?_,x.isLt⟩,fx⟩
      rw [← kj,← fx] at h2
      exact le_of_not_gt (mt (lt x.isLt k.isLt).mpr (not_lt.mpr h2))
  have hb := coefficient_bound (v ∘ f) (a ∘ f) (ρ ∘ f) (w ∘ f) hu
    (fun i hi => hp _ (mem i hi)) dist (fun i hi => hw _ (mem i hi)) row k.isLt
  simpa only [Function.comp_apply,kj,weight] using hb

namespace PivotBasis
variable {m q : ℕ} {g : Fin m → Fin q → ℚ} {good P : Finset (Fin m)}
  {α : Fin m → Fin m → ℚ}
/-- Claim 5.2 for the chronological basis. L may restrict to chosen columns
and then embed rational rows into the real normed space. -/
theorem coefficient_bound (h : PivotBasis g good P α) (L : (Fin q → ℚ) →+ E)
    (ρ : Fin m → ℝ) (w : Fin m → ℕ) {U : ℝ} (hu : 0 < U)
    (hp : ∀ i ∈ P, ‖L (g i)‖ ≤ U)
    (hρ : ∀ i ∈ P, ∀ y ∈ Submodule.span ℝ ((L ∘ g) '' ↑(P.filter (· < i))),
       ρ i ≤ ‖L (g i) - y‖)
    (hw : ∀ i ∈ P, 4 * U ≤ ρ i * 2^(w i))
    {t : Fin m} (ht : t ∈ good) (hrow : ‖L (g t)‖ ≤ U) :
    ∀ j ∈ P.filter (· ≤ t), |(α t j : ℝ)| ≤
      2 ^ (∑ i ∈ P.filter (fun i => j ≤ i ∧ i ≤ t), w i) := by
  let S := P.filter (· ≤ t)
  have sub : S ⊆ P := filter_subset _ _
  have row : (∑ i ∈ S, (α t i : ℝ) • L (g i)) = L (g t) := by
    rw [sum_subset sub (by
      intro i hi ni
      have hlt : t < i := lt_of_not_ge (fun e => ni (mem_filter.mpr ⟨hi,e⟩))
      rw [h.causal t i (Or.inr hlt),Rat.cast_zero,zero_smul])]
    have eq := congrArg L (h.expansion t ht)
    rw [map_sum] at eq
    apply Eq.trans _ eq
    apply sum_congr rfl
    intro i _
    simpa using (map_ratCast_smul L ℚ ℝ (α t i) (g i)).symm
  have dist (i : Fin m) (hi : i ∈ S) :
      ∀ y ∈ Submodule.span ℝ ((L ∘ g) '' ↑(S.filter (· < i))), ρ i ≤ ‖L (g i) - y‖ := by
    intro y hy
    refine hρ i (sub hi) y (Submodule.span_mono (Set.image_mono ?_) hy)
    intro j hj
    obtain ⟨a,b⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨sub a,b⟩
  intro j hj
  have hb := CoeffBound.ordered_bound S (L ∘ g) (fun i => (α t i : ℝ)) ρ w hu
    (fun i hi => hp i (sub hi)) dist (fun i hi => hw i (sub hi))
    (by simp only [Function.comp_apply,row,hrow]) hj
  simpa only [S,filter_filter,and_comm] using hb

end PivotBasis
end XYSort
end

-- Solutions.BlockPivots
section
namespace XYSort.Blocks
open Finset
variable {M q N n H k a : ℕ} {μ : ℕ → ℝ}
    {good P : Finset (Fin M)}
    {g : Fin M → Fin q → ℚ} {α : Fin M → Fin M → ℚ}
open scoped Classical
theorem sum_weights (w : P → ℕ) (bin : Fin M → ℕ)
    (hb : ∀ i ∈ P, bin i < N) :
    ∑ i ∈ range N, binWeight P bin (extendWeight w) i = ∑ j, w j := by
  rw [sum_binWeight, filter_true_of_mem (fun i hi => mem_range.mpr (hb _ hi)),
      ← sum_coe_sort]
  apply sum_congr rfl
  intro i _
  exact dif_pos i.property

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- Convert the Gram distance certificate into the chronological coefficient
bound using Claim 5.2, working over the original pivot times. -/
theorem pivot_coefficients (h : PivotBasis g good P α)
    (L : (Fin q → ℚ) →+ E) (w : P → ℕ) (hn : 0 < n)
    (hrow : ∀ i ∈ good, ‖L (g i)‖ ≤ (n:ℝ)^5)
    (hw : ∀ i : P, ∀ y ∈ Submodule.span ℝ ((fun j : P => L (g j)) '' Set.Iio i),
      4*(n:ℝ)^5 ≤ ‖L (g i) - y‖ * 2^(w i)) :
    ∀ t ∈ good, ∀ j ∈ P.filter (· ≤ t),
      |(α t j : ℝ)| ≤ 2^(∑ i ∈ P.filter (fun i => j ≤ i ∧ i ≤ t), extendWeight w i) := by
  let ρ := fun i => 4 * (n:ℝ)^5 / 2^(extendWeight w i)
  intro t ht
  refine h.coefficient_bound L ρ (extendWeight w) (by positivity)
    (fun i hi => hrow _ (h.subset hi)) ?_ ?_ ht (hrow _ ht)
  · intro i hi y hy
    dsimp [ρ,extendWeight]
    rw [dif_pos hi,div_le_iff₀ (by positivity)]
    refine hw ⟨i,hi⟩ y (Submodule.span_mono ?_ hy)
    rintro _ ⟨j,hj,rfl⟩
    obtain ⟨hj,hlt⟩ := mem_filter.mp hj
    exact ⟨⟨j,hj⟩,hlt,rfl⟩
  · intro i _
    exact (div_mul_cancel₀ _ (by positivity : (2:ℝ)^(extendWeight w i) ≠ 0)).symm.le

end XYSort.Blocks
end

-- Solutions.BlockSystem
section
namespace XYSort.Blocks
open Finset
variable {G : Type} [Fintype G] {M q N n H k a : ℕ}
    {good P : Finset (Fin M)} {α : Fin M → Fin M → ℚ}
theorem pivot_eval (g : Fin M → Fin q → ℤ) (h : PivotBasis (ratRows g) good P α)
    (u : Fin q → ℝ) (t : Fin M) (ht : t ∈ good) :
    Forest.eval u (g t) = ∑ j ∈ P, (α t j : ℝ) * Forest.eval u (g j) := by
  simpa only [ratRows, Rat.cast_intCast, Forest.eval] using h.real_identity u t ht

/-- A positive good comparison has a listed predecessor. Without a pivot or
listed gap at or before t, the entire right hand side of (3) vanishes. -/
theorem exists_listed_le (g : Fin M → Fin q → ℤ) (h : PivotBasis (ratRows g) good P α)
    (u : Fin q → ℝ) (time : G → Fin M) (δ : Fin M → ℝ) (c : G → ℤ)
    {t : Fin M} (ht : t ∈ good) (hδ : 0 < δ t)
    (hcausal : ∀ i, c i ≠ 0 → time i ≤ t)
    (he : Forest.eval u (g t) + Forest.eval (δ ∘ time) c = 2 * δ t) :
    ∃ j ∈ P ∪ univ.image time, j ≤ t := by
  by_contra hc
  have late (j) (hj : j ∈ P) : t < j :=
    lt_of_not_ge (fun hjt => hc ⟨j, mem_union_left _ hj, hjt⟩)
  have hzero : Forest.eval u (g t) = 0 := by
    rw [pivot_eval g h u t ht]
    exact sum_eq_zero fun j hj => by rw [h.causal _ _ (Or.inr (late j hj)),Rat.cast_zero,zero_mul]
  have czero : Forest.eval (δ ∘ time) c = 0 := by
    apply sum_eq_zero
    intro i _
    have hi : c i = 0 := by
      by_contra hn
      exact hc ⟨time i, mem_union_right _ (mem_image_of_mem _ (mem_univ i)), hcausal i hn⟩
    rw [hi,Int.cast_zero,zero_mul]
  rw [hzero,czero] at he
  linarith only [he,hδ]

/-- The original form is unchanged by the relabelling of coordinates. -/
theorem eval_reindex {m : Fin N → ℕ} (e : Listed m ≃ G) (x : G → ℝ) (c : G → ℤ) :
    Forest.eval (x ∘ e) (c ∘ e) = Forest.eval x c :=
  e.sum_comp (fun i => (c i : ℝ) * x i)

theorem mass_reindex {m : Fin N → ℕ} (e : Listed m ≃ G) (c : G → ℤ) :
    Forest.mass (c ∘ e) = Forest.mass c :=
  e.sum_comp (fun i => (c i).natAbs)

namespace Plan
end Plan
end XYSort.Blocks
end

-- Solutions.RoundBudget
section
namespace XYSort
theorem clog_four (n : ℕ) : Nat.clog 2 (4*n) ≤ ell n + 1 := by
  apply Nat.clog_le_of_le_pow
  rw [pow_succ]
  have h : 2*n ≤ 2^ell n := Nat.le_pow_clog (by decide) _
  omega

end XYSort
end

-- Solutions.LightChoices
section
namespace XYSort
theorem lightDen_range {n H : ℕ} (hH : 0 < H) (h : H^4 ≤ n) :
    (lightDen n H)^2 * H^4 ≤ n ∧ n < 4 * (lightDen n H)^2 * H^4 := by
  have hp : 0 < H^4 := by positivity
  have hq : 0 < n / H^4 := Nat.div_pos h hp
  have eq : (lightDen n H)^2 = 4^Nat.log 4 (n / H^4) := by
    unfold lightDen
    rw [← pow_mul,mul_comm,pow_mul]
    rfl
  rw [eq]
  constructor
  · exact (Nat.le_div_iff_mul_le hp).mp (Nat.pow_log_le_self 4 hq.ne')
  · have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 4) (n / H^4)
    rw [pow_succ 4, mul_comm _ 4] at hlt
    exact lt_of_not_ge (fun he => hlt.not_ge ((Nat.le_div_iff_mul_le hp).mpr he))

end XYSort
end

-- Solutions.LightRoot
section
namespace XYSort
theorem rootCeil_bounds {n p : ℕ} (hn : 16 ≤ n) (hp : 8 ≤ p) :
    0 < rootCeil n p ∧ n ≤ (rootCeil n p)^p ∧
    (rootCeil n p - 1)^p < n ∧ (rootCeil n p)^4 ≤ n := by
  have hs : n ≤ (rootCeil n p)^p := by
    have h : n ≤ (rootCeil n p)^(p-1+1) := Nat.find_spec (root_ex n (p-1))
    rw [Nat.sub_add_cancel (by omega : 1 ≤ p)] at h
    exact h
  have hr : 0 < rootCeil n p := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, zero_pow (show p ≠ 0 by omega)] at hs
    omega
  have hl : (rootCeil n p - 1)^p < n := by
    have h := Nat.find_min (root_ex n (p-1)) (show rootCeil n p - 1 < rootCeil n p by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ p)] at h
    exact lt_of_not_ge h
  refine ⟨hr,hs,hl,?_⟩
  by_cases h : rootCeil n p ≤ 2
  · exact (Nat.pow_le_pow_left h 4).trans hn
  · have e : 2 ≤ rootCeil n p - 1 := by omega
    calc
      _ ≤ (2*(rootCeil n p - 1))^4 := Nat.pow_le_pow_left (by omega) _
      _ ≤ ((rootCeil n p - 1)*(rootCeil n p - 1))^4 :=
        Nat.pow_le_pow_left (Nat.mul_le_mul_right _ e) _
      _ = (rootCeil n p - 1)^8 := by ring
      _ ≤ _ := (Nat.pow_le_pow_right (by omega) hp).trans hl.le

end XYSort
end

-- Solutions.Compress
section
namespace XYSort.Signed
open Finset
variable {n M : ℕ} {α : Type} [Fintype α]
theorem sum_compress {R : Type} [AddCommMonoid R] (U : Finset α)
    (f : α → R) (hz : ∀ i, i ∉ U → f i = 0) :
    ∑ i, f (coordOf U i) = ∑ i, f i := by
  rw [show (∑ i, f (coordOf U i)) = ∑ i : U, f i from
    U.equivFin.symm.sum_comp (fun i => f i),Finset.sum_coe_sort]
  exact (sum_subset (subset_univ U) (fun x _ => hz x))

end XYSort.Signed
end

-- Solutions.Claim32
section
namespace XYSort
open Finset Filter
theorem parameter_bounds {n : ℕ} (hn : 2 ≤ n) :
    2 ≤ ell n ∧ 2 ≤ sampleDenom n ∧ scales n ≤ 2*ell n ∧ Real.log n ≤ (ell n:ℝ) := by
  have he : 2 ≤ ell n := by
    change 1 < Nat.clog 2 (2*n)
    rw [Nat.lt_clog_iff_pow_lt (by decide)]
    omega
  have hd : 2 ≤ sampleDenom n := by
    have hl := Nat.pow_le_pow_left he 2
    exact le_trans (by decide : 2 ≤ ((2:ℕ)^2)^4) (Nat.pow_le_pow_left hl 4)
  have ht : 2*n ≤ 2^ell n := Nat.le_pow_clog (by decide) _
  refine ⟨he,hd,?_,?_⟩
  · apply Nat.clog_le_of_le_pow
    rw [mul_comm 2, pow_mul]
    have hl : sampleLength n ≤ n^2+1 := Nat.div_le_self _ _
    exact hl.trans ((show n^2+1 ≤ (2*n)^2 by nlinarith).trans (Nat.pow_le_pow_left ht _))
  · have h : (n:ℝ) ≤ (2:ℝ)^ell n := by exact_mod_cast (show n ≤ 2^ell n by omega)
    have hp : 0 < n := by omega
    apply (Real.log_le_log (by positivity) h).trans
    rw [Real.log_pow]
    have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
    exact mul_le_of_le_one_right (by positivity) h2

end XYSort
end

-- Solutions.ColoredStage
section
namespace XYSort
open Finset Filter
variable {n s b q : ℕ}
theorem sampleLength_le (hn : 2 ≤ n) : sampleLength n ≤ n^2 := by
  have hd := (parameter_bounds hn).2.1
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul (by omega : 0 < sampleDenom n)).mpr
  exact lt_mul_of_one_lt_right (by positivity) hd

end XYSort
end

-- Solutions.LightSystems
section
namespace XYSort
open Filter Finset Signed Blocks
theorem digit_params {n : ℕ} (hn : 16 ≤ n) :
    0 < Hpar n ∧ n^5 ≤ (2^digitDepth n)^digitRounds ∧ 2^digitDepth n ≤ 2*(Hpar n)^2 := by
  obtain ⟨hH,hpow,_,_⟩ := rootCeil_bounds (p := 1000) hn (by decide)
  have hk : (Hpar n)^2 ≤ 2^digitDepth n := Nat.le_pow_clog (by decide) _
  refine ⟨hH,?_,?_⟩
  · calc
      _ ≤ ((Hpar n)^1000)^5 := Nat.pow_le_pow_left hpow _
      _ = ((Hpar n)^2)^digitRounds := by rw [← pow_mul,← pow_mul]; rfl
      _ ≤ _ := Nat.pow_le_pow_left hk _
  · have H : 0 < Hpar n := hH
    by_cases h : 1 < (Hpar n)^2
    · have e : 0 < digitDepth n := Nat.clog_pos (by decide) h
      have p := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) h
      change 2 ^ (digitDepth n).pred < _ at p
      rw [← Nat.succ_pred_eq_of_pos e,pow_succ]
      omega
    · have e : (Hpar n)^2 = 1 := le_antisymm (by omega) (Nat.one_le_pow 2 _ H)
      simp [digitDepth,e]

end XYSort
end

-- Solutions.RadixSize
section
namespace XYSort
variable (P : Program) {n m k : ℕ}
/-- One more bit than the floor logarithm strictly dominates the input
size. Repeating that group of bits gives the program's radix. -/
theorem radix_lower (n : ℕ) : (n+1)^(P.factor+1) < radix P n := by
  rw [radix,Nat.mul_comm (P.factor+1),Nat.pow_mul]
  exact Nat.pow_lt_pow_left (Nat.lt_pow_of_log_lt (by decide) (Nat.lt_succ_self _))
    (Nat.succ_ne_zero _)

theorem radix_power_lt (n : ℕ) {a : ℕ} (ha : a ≤ P.factor + 1) :
    n^a < radix P n := by
  exact (Nat.pow_le_pow_left (Nat.le_succ n) a).trans_lt
    ((Nat.pow_le_pow_right (Nat.succ_pos _) ha).trans_lt (radix_lower P n))

end XYSort
end

-- Solutions.KeyCells
section
namespace XYSort.RAM
open Finset
variable {n : ℕ}
theorem indexCell_val (i : Cell n) : (indexCell n i).val = i.1.val*n + i.2.val := by
  change i.2.val + n*i.1.val = _
  rw [Nat.mul_comm, Nat.add_comm]

end XYSort.RAM
end

-- Solutions.DecodeWord
section
namespace XYSort.RAM
variable {n : ℕ} (P : Program) (X Y : Fin n → ℝ)
noncomputable def calculate (tape : ℕ → Fin (radix P n)) (s : Data) : List Prim → Data
  | [] => s
  | p :: ps => calculate (dropTape tape 1) (p.eval P X Y s (tape 0)) ps

theorem straight_exec (ps : List Prim) (tape : ℕ → Fin (radix P n)) (s : Data) :
    Exec P X Y tape (straight ps) s ps.length (calculate P X Y tape s ps) := by
  induction ps generalizing s tape with
  | nil => exact .skip
  | cons p ps ih =>
    rw [List.length_cons,Nat.add_comm]
    exact .seq (.prim p) (ih _ _)

end XYSort.RAM
end

-- Solutions.CompareCells
section
namespace XYSort.RAM
variable {n : ℕ}
theorem indexCell_decode (p : Cell n) :
    (indexCell n p).val / n = p.1.val ∧ (indexCell n p).val % n = p.2.val := by
  have hn : 0 < n := Nat.zero_lt_of_lt p.1.isLt
  rw [indexCell_val,Nat.add_comm,Nat.add_mul_div_right _ _ hn,
    Nat.div_eq_of_lt p.2.isLt,Nat.zero_add,Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt p.2.isLt]
  exact ⟨rfl,rfl⟩

end XYSort.RAM
end

-- Solutions.RangeLoop
section
namespace XYSort.RAM
open Finset
/-- Prefix cost, counting the guard, increment and jump in each iteration.
The final unsuccessful guard and exit jump add two further instructions. -/
def rangeCost (bodyCost : ℕ → ℕ) (m : ℕ) : ℕ :=
  (∑ i ∈ range m, bodyCost i) + 3*m

theorem rangeCost_succ (c : ℕ → ℕ) (i : ℕ) :
    rangeCost c (i+1) = rangeCost c i + c i + 3 := by
  unfold rangeCost
  rw [sum_range_succ]
  omega

theorem rangeCost_const (c m : ℕ) : rangeCost (fun _ => c) m = (c+3)*m := by
  simp [rangeCost]
  ring

variable {n cur last one base m : ℕ}
  (P : Program) (X Y : Fin n → ℝ)
/-- A loop invariant may include arbitrary conditions on registers and
memory. Body runtimes can vary with data and tape, with per-index bounds. -/
theorem exec_range_bounds (tape : ℕ → Fin (radix P n)) (s : Data)
    (body : Cmd) (I : ℕ → Data → Prop) (lo hi : ℕ → ℕ)
    (diff : cur ≠ last) (diff' : cur ≠ one)
    (pos : 0 < base+m) (space : base+m < radix P n)
    (start : s.reg cur = base) (stop : s.reg last = base+m-1) (unit : s.reg one = 1)
    (init : I 0 s)
    (body_ok : ∀ i < m, ∀ (a : Data) (w : ℕ → Fin (radix P n)),
      a.reg cur = base+i → a.reg last = base+m-1 → a.reg one = 1 → I i a →
      ∃ t b, Exec P X Y w body a t b ∧ lo i ≤ t ∧ t ≤ hi i ∧
        b.reg cur = base+i ∧ b.reg last = base+m-1 ∧ b.reg one = 1 ∧
        I (i+1) (b.write (radix P n) cur (base+i+1))) :
    ∃ t z, Exec P X Y tape (rangeLoop cur last one body) s t z ∧
      rangeCost lo m + 2 ≤ t ∧ t ≤ rangeCost hi m + 2 ∧
      z.reg cur = base+m ∧ z.reg last = base+m-1 ∧ z.reg one = 1 ∧ I m z := by
  have go (remaining i : ℕ) (he : i+remaining = m)
      (a : Data) (w : ℕ → Fin (radix P n))
      (hc : a.reg cur = base+i) (hl : a.reg last = base+m-1)
      (ho : a.reg one = 1) (inv : I i a) :
      ∃ t z, Exec P X Y w (rangeLoop cur last one body) a t z ∧
        rangeCost lo m + 2 ≤ rangeCost lo i + t ∧
        rangeCost hi i + t ≤ rangeCost hi m + 2 ∧
        z.reg cur = base+m ∧ z.reg last = base+m-1 ∧ z.reg one = 1 ∧ I m z := by
    induction remaining generalizing i a w with
    | zero =>
      rw [Nat.add_zero] at he
      subst i
      exact ⟨2,a,.whileFalse (by omega),le_rfl,le_rfl,hc,hl,ho,inv⟩
    | succ remaining ih =>
      obtain ⟨t,b,hb,low,high,bc,bl,bo,bI⟩ :=
        body_ok i (by omega) a (dropTape w 1) hc hl ho inv
      let d := b.write (radix P n) cur (base+i+1)
      have hinc : base+i+1 < radix P n := by omega
      have dc : d.reg cur = base+(i+1) := by
        rw [← Nat.add_assoc]
        simp [d,Data.write,Nat.mod_eq_of_lt hinc]
      have dl : d.reg last = base+m-1 := by simp [d,Data.write,diff.symm,bl]
      have do' : d.reg one = 1 := by simp [d,Data.write,diff'.symm,bo]
      have bodyExec : Exec P X Y (dropTape w 1) (.seq body (.bin cur .add cur one)) a (t+1) d := by
        apply Exec.seq hb
        change Exec _ _ _ _ _ _ _ (b.write _ _ _)
        rw [show base+i+1 = b.reg cur + b.reg one by rw [bc,bo]]
        exact .prim (.bin cur .add cur one)
      obtain ⟨u,z,hz,hlo,hhi,post⟩ := ih (i+1) (by omega) d
        (dropTape w (1+(t+1)+1)) dc dl do' bI
      rw [rangeCost_succ] at hlo hhi
      exact ⟨_,z,.whileTrue (by omega) bodyExec hz,by omega,by omega,post⟩
  simpa [rangeCost] using go m 0 (by omega) s tape start stop unit init

/-- Constant-cost loop body, with exact total running time. -/
theorem exec_range (tape : ℕ → Fin (radix P n)) (s : Data)
    (body : Cmd) (I : ℕ → Data → Prop) (cost : ℕ)
    (diff : cur ≠ last) (diff' : cur ≠ one)
    (pos : 0 < base+m) (space : base+m < radix P n)
    (start : s.reg cur = base) (stop : s.reg last = base+m-1) (unit : s.reg one = 1)
    (init : I 0 s)
    (body_ok : ∀ i < m, ∀ (a : Data) (w : ℕ → Fin (radix P n)),
      a.reg cur = base+i → a.reg last = base+m-1 → a.reg one = 1 → I i a →
      ∃ b, Exec P X Y w body a cost b ∧
        b.reg cur = base+i ∧ b.reg last = base+m-1 ∧ b.reg one = 1 ∧
        I (i+1) (b.write (radix P n) cur (base+i+1))) :
    ∃ z, Exec P X Y tape (rangeLoop cur last one body) s ((cost+3)*m+2) z ∧
      z.reg cur = base+m ∧ z.reg last = base+m-1 ∧ z.reg one = 1 ∧ I m z := by
  have step (i) (h : i < m) (a : Data) (w : ℕ → Fin (radix P n))
      (hc : a.reg cur = base+i) (hl : a.reg last = base+m-1)
      (ho : a.reg one = 1) (inv : I i a) := body_ok i h a w hc hl ho inv
  obtain ⟨t,z,hz,hlo,hhi,post⟩ := exec_range_bounds P X Y tape s body I
    (fun _ => cost) (fun _ => cost) diff diff' pos space start stop unit init (by
      intro i h a w hc hl ho inv
      obtain ⟨b,hb,rest⟩ := step i h a w hc hl ho inv
      exact ⟨_,b,hb,le_rfl,le_rfl,rest⟩)
  rw [rangeCost_const] at hlo hhi
  exact ⟨z,le_antisymm hhi hlo ▸ hz,post⟩

end XYSort.RAM
end

-- Solutions.MergeInterface
section
namespace XYSort.RAM.MS
variable {n : ℕ}
def Frame (s z : Data) (u l : ℕ) : Prop :=
  ∀ i, i < u ∨ u+l ≤ i → z.mem i = s.mem i

end XYSort.RAM.MS
end

-- Solutions.MixedCompress
section
namespace XYSort.Cross
open Finset Signed
variable {n M K : ℕ}
variable (P Q : Fin M → IndexPair n) (Φ : Input n → MixedCoord n M K → ℤ)
    (U : Finset (Source n K)) (G : Finset (Fin M))
theorem sum_coords {R : Type} [AddCommMonoid R] (i : Fin M)
    (ins : ∀ x u, u ∉ U → Φ x (.inl u) = 0)
    (gaps : ∀ x j, j ∉ G → Φ x (.inr j) = 0)
    (f : MixedCoord n M K → ℤ → R) (hzero : ∀ x, f x 0 = 0) :
    (∑ j : Fin U.card, f (.inl (coordOf U j)) (compactInputs P Q Φ U i j)) +
    (∑ j : G, f (.inr j) (compactGaps P Q Φ G i j)) =
      ∑ x, f x (row P Q Φ i x) := by
  let a := fun j => f (.inl j) (row P Q Φ i (.inl j))
  let b := fun j => f (.inr j) (row P Q Φ i (.inr j))
  have h₁ (j) (hj : j ∉ U) : a j = 0 := by
    have h (x) := ins x j hj
    simp [a,row,h,hzero]
  have h₂ (j) (_ : j ∈ univ) (hj : j ∉ G) : b j = 0 := by
    have h (x) := gaps x j hj
    simp [b,row,h,hzero]
  rw [Fintype.sum_sum_type]
  exact congrArg₂ (· + ·) (sum_compress U a h₁)
    ((sum_coe_sort G b).trans (sum_subset (subset_univ G) h₂))

theorem compact_mass (i : Fin M)
    (ins : ∀ x u, u ∉ U → Φ x (.inl u) = 0)
    (gaps : ∀ x j, j ∉ G → Φ x (.inr j) = 0) :
    Forest.mass (compactInputs P Q Φ U i) + Forest.mass (compactGaps P Q Φ G i) =
      Forest.mass (row P Q Φ i) :=
  sum_coords P Q Φ U G i ins gaps (fun _ z => z.natAbs) (fun _ => rfl)

theorem compact_identity (i : Fin M)
    (ins : ∀ x u, u ∉ U → Φ x (.inl u) = 0)
    (gaps : ∀ x j, j ∉ G → Φ x (.inr j) = 0)
    (a : Input n → ℝ) (w : Fin K → ℝ) :
    Forest.eval (Sum.elim a w ∘ coordOf U) (compactInputs P Q Φ U i) +
      Forest.eval (gap P Q a ∘ (Subtype.val : G → Fin M)) (compactGaps P Q Φ G i) =
      Forest.eval (mixedWeight P Q a w) (row P Q Φ i) :=
  sum_coords P Q Φ U G i ins gaps (fun x z => (z : ℝ) * mixedWeight P Q a w x) (by simp)

end XYSort.Cross
end

-- Solutions.LightLaw
section
namespace XYSort.RAM.Request
open Finset
open scoped Classical
variable {n M : ℕ} {U : Program}
theorem den_le (hn : 16 ≤ n) : den n ≤ n := by
  obtain ⟨hp,_,_,h4⟩ := rootCeil_bounds (p:=1000) hn (by decide)
  have hs := (lightDen_range hp h4).1
  have pos := den_pos n
  exact (Nat.le_mul_of_pos_right _ pos).trans
    ((show den n * den n ≤ (den n)^2 * (rootCeil n 1000)^4 by
      rw [← sq]; exact Nat.le_mul_of_pos_right _ (by positivity)).trans hs)

theorem count_bound (hn : 16 ≤ n) : 0 < count n ∧ count n ≤ 5*(ell n)^2 := by
  have hp : 0 < ell n := Nat.clog_pos (by decide) (by omega)
  have ht : roundCount n ≤ 5*ell n := by have := clog_four n; unfold roundCount; omega
  refine ⟨Nat.mul_pos (Nat.succ_pos _) hp,?_⟩
  rw [sq,←Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ ht

end XYSort.RAM.Request
end

-- Solutions.LightRead
section
namespace XYSort.RAM.Request
open MS
variable {n M : ℕ} {U : Program} {s z : Data}
def scanTime (n : ℕ) := 5+((11+3)*count n+2)

end XYSort.RAM.Request
end

-- Solutions.LightRow
section
namespace XYSort.RAM.Request
open MS
variable {n M : ℕ} {U : Program} {s z : Data} {tag : Fin M → Fin (matchingCount n)}
    {P Q : Fin M → IndexPair n}
def ptrP (n : ℕ) := n^3+2*n^2

theorem links_move (h : Gap.Links s tag P Q) (hm : M≤n^2) (hn : 32≤n)
    (mem : ∀ a, a<ptrP n → z.mem a=s.mem a) :
    Gap.Links z tag P Q := by
  have sep : 24*n^2 ≤ n^3 := by rw [pow_succ' n 2];exact Nat.mul_le_mul_right _ (by omega)
  have pos : 0 < n^2 := by positivity
  have size := sampleLength_le (n:=n) (by omega)
  intro i
  dsimp only
  specialize h i
  dsimp only at h
  unfold ptrP at mem
  rw [mem (n^3+i.val) (by omega),mem (1+2*n^2+_) (by omega),
    mem (1+21*n^2+_) (by omega),mem (1+4*n^2+_) (by omega),mem (1+4*n^2+_) (by omega)]
  exact h

def rowTime (n : ℕ) := 11+(scanTime n+(2+(scanTime n+1)))

end XYSort.RAM.Request
end

-- Solutions.LightSweep
section
namespace XYSort.RAM.Request
open MS
variable {n M : ℕ} {U : Program} {s z : Data} {tag : Fin M → Fin (matchingCount n)}
    {P Q : Fin M → IndexPair n}
def Kept (s z : Data) := ∀ j, j<2 ∨ j=9 ∨ 25≤j → z.reg j=s.reg j

theorem Kept.trans {a : Data} (h : Kept s a) (g : Kept a z) : Kept s z :=
  fun j hj => (g j hj).trans (h j hj)

theorem Kept.base (h : Kept s z) (b : Base n s) : Base n z :=
  ⟨(h _ (by decide)).trans b.1,(h _ (by decide)).trans b.2.1,(h _ (by decide)).trans b.2.2⟩

def sweepTime (n M : ℕ) := (rowTime n+3)*M+2

theorem sweep_bound (hn : 32≤n) (hm : M≤sampleLength n) : sweepTime n M ≤ 400*n^2 := by
  have size := hm.trans (sampleLength_le (by omega))
  have p : 0<ell n := Nat.clog_pos (by decide) (by omega)
  have den : 0<sampleDenom n := by unfold sampleDenom Lpar; positivity
  have cap := (Nat.le_div_iff_mul_le den).mp hm
  have hd : (ell n)^2 ≤ sampleDenom n := by
    unfold sampleDenom Lpar
    simpa using Nat.pow_le_pow_right (show 0<(ell n)^2 by positivity) (by decide : 1≤4)
  have many : count n * M ≤ 5*(n^2+1) := calc
    _ ≤ 5*sampleDenom n*M := Nat.mul_le_mul_right _ ((count_bound (by omega)).2.trans
      (Nat.mul_le_mul_left _ hd))
    _ = 5*(M*sampleDenom n) := by ring
    _ ≤ 5*(n^2+1) := Nat.mul_le_mul_left _ cap
  have eq : sweepTime n M = 28*(count n*M)+31*M+2 := by
    unfold sweepTime rowTime scanTime; ring
  have low : 32^2 ≤ n^2 := Nat.pow_le_pow_left hn _
  omega

end XYSort.RAM.Request
end

-- Solutions.LightRootRAM
section
namespace XYSort.RAM.Request
open MS
set_option exponentiation.threshold 1100
variable {n : ℕ} {U : Program} {s z : Data}
theorem hpar_le (hn : 32≤n) : Hpar n ≤ n := by
  obtain ⟨p,_,_,h⟩ := rootCeil_bounds (p:=1000) (n:=n) (by omega) (by decide)
  exact (show rootCeil n 1000 ≤ _ by simpa using Nat.pow_le_pow_right p (by decide : 1≤4)).trans h

theorem hpar_fits (sp : Space U n) (hn : 2^1000≤n) : (Hpar n)^1000 < radix U n := by
  have p := sp.hn
  obtain ⟨pos,_,low,_⟩ := rootCeil_bounds (p:=1000) (n:=n) (by omega) (by decide)
  change (Hpar n-1)^1000<n at low
  have two : 2 ≤ Hpar n := by
    by_contra! h
    have large := (rootCeil_bounds (p:=1000) (n:=n) (by omega) (by decide)).2.1
    change n ≤ (Hpar n)^1000 at large
    have a := large.trans (Nat.pow_le_pow_left (show Hpar n≤1 by omega) 1000)
    rw [one_pow] at a
    omega
  have rad := sp.rad
  calc
    _ ≤ (2*(Hpar n-1))^1000 := Nat.pow_le_pow_left (by omega) _
    _ = 2^1000*(Hpar n-1)^1000 := mul_pow _ _ _
    _ ≤ n*n := Nat.mul_le_mul hn low.le
    _ < radix U n := by rw [←sq];omega

variable (U : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix U n)) (s : Data)
theorem iterate (x y : ℕ) (body : Cmd) (c m : ℕ) (I : ℕ → Data → Prop) (init : I 0 s)
    (stop : ∀ z, I m z → ¬z.reg x≤z.reg y)
    (step : ∀ k<m, ∀ a, I k a → a.reg x≤a.reg y ∧ ∀ t, ∃ b,
      Exec U X Y t body a c b ∧ I (k+1) b) :
    ∃ z, Exec U X Y tape (.whileLE x y body) s ((1+c+1)*m+2) z ∧ I m z := by
  have loop (r i : ℕ) (e : i+r=m) (d : Data) (w : ℕ → Fin (radix U n)) (hd : I i d) :
      ∃ z, Exec U X Y w (.whileLE x y body) d ((1+c+1)*r+2) z ∧ I m z := by
    induction r generalizing i d w with
    | zero =>
      rw [Nat.add_zero] at e
      subst i
      exact ⟨d,.whileFalse (stop _ hd),hd⟩
    | succ r ih =>
      obtain ⟨go,run⟩ := step i (by omega) d hd
      obtain ⟨a,ea,ha⟩ := run (dropTape w 1)
      obtain ⟨b,eb,hb⟩ := ih (i+1) (by omega) a (dropTape w (1+c+1)) ha
      rw [Nat.mul_succ,show (1+c+1)*r+(1+c+1)+2=1+c+1+((1+c+1)*r+2) by omega]
      exact ⟨b,.whileTrue go ea eb,hb⟩
  exact loop m 0 (by omega) s tape init

def rootTime (n : ℕ) := 4+((1+4005+1)*Hpar n+2)

private theorem pow_run (i : ℕ) (r6 : s.reg 6=i) (r11 : s.reg 11=1000) (one : s.reg 1=1)
    (fit : (i+1)^1000 < radix U n) (room : 1001 < radix U n) :
    ∃ z, Exec U X Y tape power s 4005 z ∧ Kept s z ∧ z.mem=s.mem ∧
      z.reg 6=i+1 ∧ z.reg 7=(i+1)^1000 ∧ z.reg 8=s.reg 8 ∧ z.reg 11=1000 := by
  have ir : i+1 < radix U n :=
    lt_of_le_of_lt (by simpa using Nat.pow_le_pow_right (Nat.succ_pos i) (by decide : 1≤1000)) fit
  let a := calculate U X Y tape s powStart
  have ar (j : ℕ) (hj : j≠6 ∧ j≠7 ∧ j≠10) : a.reg j=s.reg j := by
    simp only [a,powStart,calculate,Prim.eval,Data.write,hj.1,hj.2.1,hj.2.2,if_false]
  have a6 : a.reg 6=i+1 := by
    simp [a,powStart,calculate,Prim.eval,Data.write,Op.eval,one,r6,Nat.mod_eq_of_lt ir]
  let I (k : ℕ) (b : Data) := Kept s b ∧ b.mem=s.mem ∧ b.reg 6=i+1 ∧
    b.reg 7=(i+1)^k ∧ b.reg 8=s.reg 8
  have init : I 0 a := ⟨fun j hj => ar _ (by omega),rfl,a6,Nat.mod_eq_of_lt (by omega),ar _ (by decide)⟩
  obtain ⟨z,ez,_,l,_,k,m,x,y,h⟩ :=
    exec_range U X Y (dropTape tape 3) a (.bin 7 .mul 7 6) I 1 (cur:=10) (last:=11) (one:=1)
      (base:=1) (m:=1000) (by decide) (by decide) (by decide) room
      (Nat.mod_eq_of_lt (by omega)) ((ar _ (by decide)).trans r11) ((ar _ (by decide)).trans one)
      init (by
        intro j hj b t r10 last unit inv
        obtain ⟨keep,mem,b6,b7,b8⟩ := inv
        refine ⟨_,.prim _,r10,last,unit,?_,mem,b6,?_,b8⟩
        · intro r hr
          simp only [Prim.eval,Data.write,show r≠7 by omega,show r≠10 by omega,if_false]
          exact keep _ hr
        · change (b.reg 7*b.reg 6)%radix U n=(i+1)^(j+1)
          rw [b7,b6,←Nat.pow_succ,Nat.mod_eq_of_lt
            ((Nat.pow_le_pow_right (Nat.succ_pos i) (show j+1≤1000 from hj)).trans_lt fit)])
  exact ⟨z,.seq (straight_exec U X Y powStart tape s) ez,k,m,x,y,h,l⟩

set_option maxHeartbeats 800000 in
theorem root_run (sp : Space U n) (hn : 2^1000≤n) (base : Base n s) :
    ∃ z, Exec U X Y tape root s (rootTime n) z ∧ Kept s z ∧ z.mem=s.mem ∧ z.reg 6=Hpar n := by
  have hn' := sp.hn
  have rad := sp.rad
  have small := sp.small
  have huge := Nat.pow_le_pow_left hn' 2
  have room : 1001<radix U n := by omega
  have fit := hpar_fits sp hn
  obtain ⟨_,high,low,_⟩ := rootCeil_bounds (p:=1000) (n:=n) (by omega) (by decide)
  change n ≤ (Hpar n)^1000 at high
  change (Hpar n-1)^1000 < n at low
  let I (i : ℕ) (a : Data) := Kept s a ∧ a.mem=s.mem ∧ a.reg 6=i ∧
    a.reg 7=i^1000 ∧ a.reg 8=n-1 ∧ a.reg 11=1000
  let a := calculate U X Y tape s rootInit
  have sub : (n+radix U n-1)%radix U n=n-1 := by
    rw [show n+radix U n-1=n-1+radix U n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  have init : I 0 a := by
    refine ⟨?_,rfl,?_,?_,?_,Nat.mod_eq_of_lt (by omega)⟩
    · intro j hj
      simp only [a,rootInit,calculate,Prim.eval,Data.write,show j≠6 by omega,show j≠7 by omega,
        show j≠8 by omega,show j≠11 by omega,if_false]
    all_goals simp [a,rootInit,calculate,Prim.eval,Data.write,Op.eval,base.1,base.2.1,sub]
  obtain ⟨z,ez,st,mem,hz,_⟩ :=
    iterate U X Y (dropTape tape 4) a 7 8 power 4005 (Hpar n) I init (by
      rintro d ⟨_,_,_,r7,r8,_⟩
      omega) (by
      rintro i hi d ⟨keep,mem,r6,r7,r8,r11⟩
      have lt := (Nat.pow_le_pow_left (show i≤Hpar n-1 by omega) 1000).trans_lt low
      refine ⟨by omega,?_⟩
      intro t
      obtain ⟨e,ee,ke,me,e6,e7,e8,e11⟩ :=
        pow_run U X Y t d i r6 r11 ((keep _ (by decide)).trans base.2.1)
          ((Nat.pow_le_pow_left (show i+1≤Hpar n from hi) 1000).trans_lt fit) room
      exact ⟨e,ee,keep.trans ke,me.trans mem,e6,e7,e8.trans r8,e11⟩)
  exact ⟨z,.seq (straight_exec U X Y rootInit tape s) ez,st,mem,hz⟩

end XYSort.RAM.Request
end

-- Solutions.LightScale
section
namespace XYSort.RAM.Request
open MS
variable {n : ℕ} {U : Program} {s z : Data}
def quotient (n : ℕ) := n/(Hpar n)^4

def level (n : ℕ) := Nat.log 4 (quotient n)

def denTime (n : ℕ) := 6+(4*level n+2)

def logTime (n : ℕ) := 4+(4*ell n+2)

theorem level_le (n : ℕ) : level n ≤ n :=
  (Nat.log_le_self _ _).trans (Nat.div_le_self _ _)

theorem four_clog (hn : 32≤n) : Nat.clog 2 (4*n) = ell n + 1 := by
  have p : 0<ell n := Nat.clog_pos (by decide) (by omega)
  have lt : 2^(ell n-1) < 2*n := Nat.pow_lt_of_lt_clog (show ell n-1<ell n by omega)
  have step : 2^ell n < 4*n := by
    rw [← show ell n-1+1=ell n from Nat.sub_add_cancel p, pow_succ]
    omega
  exact le_antisymm (clog_four _) ((Nat.lt_clog_iff_pow_lt (by decide : 1<2)).mpr step)

theorem ell_space (hn : 32≤n) : 2^ell n < 4*n ∧ ell n ≤ 4*n := by
  have lt : 2^ell n < 4*n := Nat.pow_lt_of_lt_clog (by rw [four_clog hn];omega)
  exact ⟨lt,(Nat.lt_two_pow_self.trans lt).le⟩

variable (U : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix U n)) (s : Data)
set_option maxHeartbeats 850000 in
theorem den_run (sp : Space U n) (base : Base n s) (r6 : s.reg 6=Hpar n) :
    ∃ z, Exec U X Y tape denCmd s (denTime n) z ∧ Kept s z ∧ z.mem=s.mem ∧ z.reg 4=den n := by
  obtain ⟨hn,_,small,mid,big,rad⟩ := sp
  obtain ⟨hpos,_,_,h4⟩ := rootCeil_bounds (p:=1000) (n:=n) (by omega) (by decide)
  change (Hpar n)^4≤n at h4
  change 0<Hpar n at hpos
  have q : 0<quotient n := Nat.div_pos h4 (by positivity)
  have bound : quotient n ≤ n := Nat.div_le_self _ _
  have h2 : (Hpar n)^2 ≤ n := (Nat.pow_le_pow_right hpos (by decide : 2≤4)).trans h4
  have d : 2^level n ≤ n := den_le (by omega)
  have p : 4^level n ≤ n := (Nat.pow_log_le_self _ q.ne').trans bound
  have q' : quotient n < 4^(level n+1) := Nat.lt_pow_succ_log_self (by decide) _
  let I (i : ℕ) (a : Data) := Kept s a ∧ a.mem=s.mem ∧ a.reg 4=2^i ∧
    a.reg 6=quotient n ∧ a.reg 7=4^(i+1) ∧ a.reg 8=4
  let a := calculate U X Y tape s denInit
  have init : I 0 a := by
    refine ⟨?_,rfl,Nat.mod_eq_of_lt (by omega),?_,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)⟩
    · intro j hj
      simp only [a,denInit,calculate,Prim.eval,Data.write,show j≠4 by omega,show j≠6 by omega,
        show j≠7 by omega,show j≠8 by omega,if_false]
    · have e : (Hpar n)^2*(Hpar n)^2=(Hpar n)^4 := by ring
      have sq' := (sq (Hpar n)).symm
      have mc : quotient n < radix U n := by omega
      unfold quotient at mc
      simp (config := {decide := true}) only [a,denInit,calculate,Prim.eval,Data.write,Op.eval,if_true,if_false,
        r6,base.1,sq',e,Nat.mod_eq_of_lt (show (Hpar n)^2<radix U n by omega),
        Nat.mod_eq_of_lt (show (Hpar n)^4<radix U n by omega),Nat.mod_eq_of_lt mc,quotient]
  obtain ⟨z,ez,st,mem,hz,_⟩ :=
    iterate U X Y (dropTape tape 6) a 7 6 (straight denBody) 2 (level n) I init (by
      rintro b ⟨_,_,_,b6,b7,_⟩
      omega) (by
      rintro i hi b ⟨keep,mem,b4,b6,b7,b8⟩
      have inc : i+1≤level n := hi
      have l2 := (Nat.pow_le_pow_right (by decide : 0<2) inc).trans d
      have l4 := (Nat.pow_le_pow_right (by decide : 0<4) inc).trans (Nat.pow_log_le_self 4 q.ne')
      refine ⟨by omega,?_⟩
      intro t
      refine ⟨_,straight_exec U X Y denBody t b,?_,mem,?_,b6,?_,b8⟩
      · intro r hr
        simp only [denBody,calculate,Prim.eval,Data.write,show r≠4 by omega,show r≠7 by omega,if_false]
        exact keep _ hr
      · change (b.reg 4+b.reg 4)%radix U n=_
        rw [b4,←Nat.mul_two,←Nat.pow_succ,Nat.mod_eq_of_lt (by omega)]
      · change (b.reg 7*b.reg 8)%radix U n=_
        rw [b7,b8,Nat.mod_eq_of_lt (by omega),←Nat.pow_succ])
  exact ⟨z,.seq (straight_exec U X Y denInit tape s) ez,st,mem,hz⟩

set_option maxHeartbeats 850000 in
theorem log_run (sp : Space U n) (base : Base n s) (r4 : s.reg 4=den n) :
    ∃ z, Exec U X Y tape logCmd s (logTime n) z ∧ Kept s z ∧ z.mem=s.mem ∧
      z.reg 3=2*n ∧ z.reg 4=den n ∧ z.reg 5=ell n := by
  obtain ⟨hn,_,small,mid,big,rad⟩ := sp
  obtain ⟨pow,le⟩ := ell_space hn
  have final : 2*n ≤ 2^ell n := Nat.le_pow_clog (by decide) _
  let I (i : ℕ) (a : Data) := Kept s a ∧ a.mem=s.mem ∧ a.reg 3=2*n ∧ a.reg 4=den n ∧
    a.reg 5=i ∧ a.reg 6=2*n-1 ∧ a.reg 7=2^i
  let a := calculate U X Y tape s logInit
  have sub : (2*n+radix U n-1)%radix U n=2*n-1 := by
    rw [show 2*n+radix U n-1=2*n-1+radix U n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  have init : I 0 a := by
    refine ⟨?_,rfl,?_,r4,Nat.zero_mod _,?_,Nat.mod_eq_of_lt (by omega)⟩
    · intro j hj
      simp only [a,logInit,calculate,Prim.eval,Data.write,show j≠3 by omega,show j≠5 by omega,
        show j≠6 by omega,show j≠7 by omega,if_false]
    all_goals simp (config := {decide := true}) only [a,logInit,calculate,Prim.eval,Data.write,Op.eval,if_true,
      if_false,base.1,base.2.1,←two_mul,Nat.mod_eq_of_lt (show 2*n<radix U n by omega),sub]
  obtain ⟨z,ez,st,mem,h3,h4,h5,_⟩ :=
    iterate U X Y (dropTape tape 4) a 7 6 (straight logBody) 2 (ell n) I init (by
      rintro b ⟨_,_,_,_,_,b6,b7⟩
      omega) (by
      rintro i hi b ⟨keep,mem,b3,b4,b5,b6,b7⟩
      have lt : 2^i < 2*n := Nat.pow_lt_of_lt_clog hi
      have b1 := (keep 1 (by decide)).trans base.2.1
      refine ⟨by omega,?_⟩
      intro t
      refine ⟨_,straight_exec U X Y logBody t b,?_,mem,b3,b4,?_,b6,?_⟩
      · intro r hr
        simp only [logBody,calculate,Prim.eval,Data.write,show r≠5 by omega,show r≠7 by omega,if_false]
        exact keep _ hr
      · change (b.reg 5+b.reg 1)%radix U n=_
        rw [b5,b1,Nat.mod_eq_of_lt (by omega)]
      · change (b.reg 7+b.reg 7)%radix U n=_
        rw [b7,Nat.mod_eq_of_lt (by omega),←Nat.mul_two,←Nat.pow_succ])
  exact ⟨z,.seq (straight_exec U X Y logInit tape s) ez,st,mem,h3,h4,h5⟩

end XYSort.RAM.Request
end

-- Solutions.UnionFind
section
namespace XYSort.RAM.UF
open MS
variable {N a x y r h n : ℕ} {s z : Data}
theorem base_eq {k : ℕ} (b : Base n s) (m : Stable s z k) : Base n z :=
  ⟨(m 0 (by omega)).trans b.1,(m 1 (by omega)).trans b.2.1,(m 9 (by omega)).trans b.2.2⟩

end XYSort.RAM.UF
end

-- Solutions.BatchStep
section
namespace XYSort.RAM.Gap.Batch
open MS
variable {M n q r t : ℕ} {s z : Data} {k : Event M → ℕ}
theorem spaces (hn : 30 ≤ n) :
    30*n ≤ n^2 ∧ 30*n^2 ≤ n^3 ∧ 30*n^3 ≤ n^4 ∧ 30*n^4 ≤ n^5 ∧ 30*n^5 ≤ n^6 := by
  have h (m : ℕ) : 30*n^m ≤ n^(m+1) := by
    rw [pow_succ']; exact Nat.mul_le_mul_right _ hn
  exact ⟨by simpa using h 1,h 2,h 3,h 4,h 5⟩

end XYSort.RAM.Gap.Batch
end

-- Solutions.SignedBits
section
namespace XYSort.RAM.FP
open DV MS Projection
variable {p t a c : ℕ} {s z : Data} {x y : ℤ}
theorem cast_res (p : ℕ) (x : ℤ) : (res p x : ℤ) = x % 2^p :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))

theorem res_cast (p x : ℕ) : res p (x : ℤ) = x % 2^p := by
  apply Int.ofNat_inj.mp
  rw [cast_res,Int.natCast_mod, Nat.cast_pow,Nat.cast_ofNat]

end XYSort.RAM.FP
end

-- Solutions.UnionPaths
section
namespace XYSort.RAM.UF
open MS Forest Finset
variable {N h k m : ℕ} {s z : Data} {V I : Type} [DecidableEq V] [Fintype V]
  {enc : V ≃ Fin N} {l r : ℕ → V} {e : ℕ → I → ℤ} {S : Forest.State V I}
  {U : Finset V}
theorem Built.size (w : Built s h enc S e m k U) :
    U.card = (roots S).card + k ∧ roots S ⊆ U := by
  induction w with
  | start => exact ⟨by omega,Subset.rfl⟩
  | add _ hx _ _ ih =>
    exact ⟨by rw [card_insert_of_notMem hx,ih.1]; omega,
      Subset.trans ih.2 (subset_insert _ _)⟩

theorem Built.move (w : Built s h enc S e m k U)
    (mem : ∀ i, h ≤ i → i<h+4*k → z.mem i=s.mem i) : Built z h enc S e m k U := by
  induction w with
  | start => exact .start
  | @add k U x y b _ hx hy op ih =>
    have eq : ticket z h k=ticket s h k := mem _ (by unfold addr; omega) (by unfold addr; omega)
    refine .add (ih (fun j hj hj' => mem j hj (by omega))) hx hy (b:=b)
      ⟨?_,?_,?_,op.bit,by rw [eq]; exact op.bound,by rw [eq]; exact op.equation⟩
    · exact (mem _ (by unfold addr; omega) (by unfold addr; omega)).trans op.child
    · exact (mem _ (by unfold addr; omega) (by unfold addr; omega)).trans op.par
    · exact (mem _ (by unfold addr; omega) (by unfold addr; omega)).trans op.flag

end XYSort.RAM.UF
end

-- Solutions.UnionAdjoint
section
namespace XYSort.RAM.UF
open MS Forest Finset
variable {N h k m d n : ℕ} {s z : Data} {V I : Type} [DecidableEq V] [Fintype V]
  {enc : V ≃ Fin N} {e : ℕ → I → ℤ} {S : Forest.State V I}
  {U : Finset V} {p : V → ℤ} {l r : ℕ → V}
theorem Built.bound (w : Built s h enc S e m k U) : k ≤ N := by
  have hc := card_le_univ U
  rw [Fintype.card_congr enc,Fintype.card_fin] at hc
  have := w.size.1
  omega

end XYSort.RAM.UF
end

-- Solutions.UnionPackets
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
variable {n q h a k j m : ℕ} {s z : Data}
  {R : ℕ → Fin q → ℤ} {F : ℕ → Fin q → ℤ} {cmd : Cmd}
theorem Packets.move (ok : Packets s n a k R F)
    (mem : ∀ i, a ≤ i → i<a+4*k → z.mem i=s.mem i) : Packets z n a k R F := by
  intro i hi
  rw [mem _ (by unfold addr;omega) (by unfold addr;omega),
    mem _ (by unfold addr;omega) (by unfold addr;omega),
    mem _ (by unfold addr;omega) (by unfold addr;omega),
    mem _ (by unfold addr;omega) (by unfold addr;omega)]
  exact ok i hi

end XYSort.RAM.Gap.OpMap
end

-- Solutions.UnionLayer
section
namespace XYSort.RAM.UF
open Forest Finset
variable {n N m h k : ℕ} {s : Data} {V I J : Type} [DecidableEq V] [Fintype V]
  {enc : V ≃ Fin N} {S : Forest.State V I} {e : ℕ → I → ℤ} {U : Finset V}
end XYSort.RAM.UF
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
open scoped Classical
variable {n M K q h m k : ℕ} {s z : Data} {tag : Fin M → Fin (matchingCount n)}
  {P Q : Fin M → IndexPair n} {D : HeavyData n M K} {T : RoundTape n}
  {σ : Fin q ≃ ↥(sources D T)} {R : ℕ → Fin q → ℤ} {G : Vertex n → Fin q → ℤ}
  {l r : ℕ → Vertex n} {e : ℕ → MixedCoord n M K → ℤ}
theorem Layer.move (old : Layer s h R G)
    (mem : ∀ i, h ≤ i → i≤sizePtr n h → z.mem i=s.mem i) : Layer z h R G := by
  obtain ⟨S,F,m,k,eq,zero,sz,pr,packet⟩ := old
  have bound := pr.bound
  unfold sizePtr packetBase at *
  refine ⟨S,F,m,k,eq,zero,(mem _ (by omega) le_rfl).trans sz,
    pr.move (fun j hj hj' => mem j hj (by omega)),?_⟩
  intro j hj
  have eq : ticket z h j=ticket s h j := mem _ (by unfold addr;omega) (by unfold addr;omega)
  dsimp only;rw [eq]
  exact packet.move (z:=z) (fun i hi hi' => mem i (by omega) (by omega)) j hj

end XYSort.RAM.Gap.OpMap
end

-- Solutions.UnionCallbacks
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
variable {n M q : ℕ} {s z : Data} {tag : Fin M → Fin (matchingCount n)}
  {P Q : Fin M → IndexPair n} {G : Vertex n → Fin q → ℤ}
theorem Compiled.copy (ok : Compiled s tag P Q G) (hn : 30≤n) (hm : M≤n^2)
    (low : ∀ i, i<20*n^5 → z.mem i=s.mem i)
    (p0 : ∀ i, 100*n^5 ≤ i → i≤sizePtr n (100*n^5) → z.mem i=s.mem i)
    (p1 : ∀ i, 101*n^5 ≤ i → i≤sizePtr n (101*n^5) → z.mem i=s.mem i) :
    Compiled z tag P Q G := by
  obtain ⟨U,aux,main,links⟩ := ok
  refine ⟨U,aux.move p0,main.move p1,?_⟩
  obtain ⟨a,b,c,d,_⟩ := Batch.spaces hn
  have hs := sampleLength_le (by omega : 2≤n)
  intro i
  have hi := i.isLt
  have l := links i
  dsimp only at l ⊢
  rw [low _ (by omega),low (1+2*n^2+s.mem (n^3+i.val)) (by omega),
    low (1+21*n^2+_) (by omega),low (1+4*n^2+s.mem (1+2*n^2+_)) (by omega),
    low (1+4*n^2+_) (by omega)]
  exact l

end XYSort.RAM.Gap.OpMap
end

-- Solutions.CutSetup
section
namespace XYSort.RAM.Cut
open MS Finset Filter Blocks
variable {n M N R : ℕ} {s z : Data}
set_option exponentiation.threshold 1100
structure Size (n M N R : ℕ) : Prop where
  hn : 300≤n
  sq : n≤n^2
  mid : 2*n^2≤n^5
  cube : n*n^2≤n^5
  high : 300*n^5≤n^60
  space : 5*n^60<R
  hm : M≤n^2
  hb : N≤n^2
  pos : 0<Hpar n
  small : Hpar n≤n
  win : J n≤Hpar n

theorem size (A : Program) (ha : 70≤A.factor) (hn : 300≤n) (hm : M≤n^2) (hb : N≤n^2)
    (win : J n≤Hpar n) : Size n M N (radix A n) := by
  have p : 0<n := by omega
  have grow (j : ℕ) : 300*n^j ≤ n^(j+1) := by rw [pow_succ'];exact Nat.mul_le_mul_right _ hn
  have cb : n*n^2 ≤ n^5 := by rw [←pow_succ'];exact Nat.pow_le_pow_right p (by decide)
  exact ⟨hn,by simpa using Nat.pow_le_pow_right p (by decide : 1≤2),
    (Nat.mul_le_mul_right _ (by omega : 2≤n)).trans cb,cb,
    (grow 5).trans (Nat.pow_le_pow_right p (by decide)),
    ((Nat.mul_le_mul_right _ (by omega : 5≤300)).trans (grow 60)).trans_lt
      (radix_power_lt A n (by omega)),hm,hb,
    (rootCeil_bounds (p:=1000) (n:=n) (by omega) (by decide)).1,
    Request.hpar_le (by omega),win⟩

structure Regs (n M N : ℕ) (s : Data) : Prop where
  base : Base n s
  weights : s.reg 22=230*n^5
  forward : s.reg 23=231*n^5
  backward : s.reg 24=232*n^5
  hist : s.reg 25=233*n^5
  lost : s.reg 26=235*n^5
  good : s.reg 27=12*n^5
  bins : s.reg 28=223*n^5
  window : s.reg 29=J n
  sq : s.reg 30=n^2
  ext : s.reg 31=229*n^5
  rows : s.reg 34=M
  count : s.reg 36=N
  period : s.reg 37=Hpar n

theorem Regs.move (r : Regs n M N s) (h : Stable s z 21) : Regs n M N z :=
  ⟨⟨(h _ (by decide)).trans r.base.1,(h _ (by decide)).trans r.base.2.1,
    (h _ (by decide)).trans r.base.2.2⟩,(h _ (by decide)).trans r.weights,
    (h _ (by decide)).trans r.forward,(h _ (by decide)).trans r.backward,
    (h _ (by decide)).trans r.hist,(h _ (by decide)).trans r.lost,
    (h _ (by decide)).trans r.good,(h _ (by decide)).trans r.bins,
    (h _ (by decide)).trans r.window,(h _ (by decide)).trans r.sq,
    (h _ (by decide)).trans r.ext,(h _ (by decide)).trans r.rows,
    (h _ (by decide)).trans r.count,(h _ (by decide)).trans r.period⟩

variable (A : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix A n))
set_option maxHeartbeats 1500000 in
theorem setup_run (sp : Size n M N (radix A n)) (base : Base n s) (rows : s.reg 34=M)
    (count : s.reg 36=N) (per : s.reg 37=Hpar n) (log : s.reg 38=ell n) :
    ∃ z, Exec A X Y tape (straight setup) s 21 z ∧ Stable s z 31 ∧ z.mem=s.mem ∧ Regs n M N z := by
  obtain ⟨h₁,h₂,h₃,_,h₄,h₅,_,_,_,h₆,h₇⟩ := sp
  have fit (x : ℕ) (h : x<300) : x<radix A n := by omega
  have addr (x : ℕ) (h : x<300) : x*n^5<radix A n :=
    (Nat.mul_le_mul_right (n^5) h.le).trans_lt (by omega)
  have f2 : n^2<radix A n := by omega
  have f4 : n^4<radix A n := (Nat.pow_le_pow_right (by omega : 0<n) (show 4≤5 by decide)).trans_lt (by omega)
  have f5 : n^5<radix A n := by omega
  have fj : 100*ell n<radix A n := by unfold J at h₇;omega
  refine ⟨_,straight_exec A X Y setup tape s,?_,rfl,base,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,rows,count,per⟩
  · intro j hj
    simp only [setup,calculate,Prim.eval,Data.write,show j≠3 by omega,show j≠22 by omega,
      show j≠23 by omega,show j≠24 by omega,show j≠25 by omega,show j≠26 by omega,show j≠27 by omega,
      show j≠28 by omega,show j≠29 by omega,show j≠30 by omega,show j≠31 by omega,if_false]
  all_goals
    simp (config:={decide:=true}) only [setup,calculate,Prim.eval,Data.write,Op.eval,if_true,if_false,
      base.1,log,←sq,show (n^2)^2=n^4 by ring,show n^4*n=n^5 by ring,Nat.mod_eq_of_lt f2,
      Nat.mod_eq_of_lt f4,Nat.mod_eq_of_lt f5,Nat.mod_eq_of_lt fj,J,
      Nat.mod_eq_of_lt (fit 230 (by decide)),Nat.mod_eq_of_lt (fit 231 (by decide)),
      Nat.mod_eq_of_lt (fit 232 (by decide)),Nat.mod_eq_of_lt (fit 233 (by decide)),
      Nat.mod_eq_of_lt (fit 235 (by decide)),Nat.mod_eq_of_lt (fit 12 (by decide)),
      Nat.mod_eq_of_lt (fit 223 (by decide)),Nat.mod_eq_of_lt (fit 229 (by decide)),
      Nat.mod_eq_of_lt (fit 100 (by decide)),Nat.mod_eq_of_lt (addr 230 (by decide)),
      Nat.mod_eq_of_lt (addr 231 (by decide)),Nat.mod_eq_of_lt (addr 232 (by decide)),
      Nat.mod_eq_of_lt (addr 233 (by decide)),Nat.mod_eq_of_lt (addr 235 (by decide)),
      Nat.mod_eq_of_lt (addr 12 (by decide)),Nat.mod_eq_of_lt (addr 223 (by decide)),
      Nat.mod_eq_of_lt (addr 229 (by decide))]

end XYSort.RAM.Cut
end

-- Solutions.CutLoop
section
namespace XYSort.RAM.Cut
open MS Finset
variable {n M N stop m : ℕ} {s z : Data}
theorem dec {i R : ℕ} (h : i<R) : (1+i+R-1)%R=i := by
  rw [show 1+i+R-1=i+R by omega,Nat.add_mod_right,Nat.mod_eq_of_lt h]

theorem minus {i j R : ℕ} (h : j ≤ i) (g : i<R) : (i+R-j)%R=i-j := by
  rw [show i+R-j=i-j+R by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

variable (A : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix A n))
set_option maxHeartbeats 600000 in
theorem each_stable (body : Cmd) (bound : ℕ) (r : Base n s) (last : s.reg stop=m)
    (big : 21<stop) (space : 1+m<radix A n) (I : ℕ → (ℕ → ℕ) → Prop) (init : I 0 s.mem)
    (step : ∀ i < m, ∀ (a : Data) (w : ℕ → Fin (radix A n)),
      Stable s a 21 → a.reg 2=1+i → I i a.mem →
      ∃ k ≤ bound, ∃ z, Exec A X Y w body a k z ∧ Stable a z 21 ∧ z.reg 2=1+i ∧ I (i+1) z.mem) :
    ∃ t ≤ (bound+3)*m+3, ∃ z, Exec A X Y tape (each stop body) s t z ∧ Stable s z 21 ∧ I m z.mem := by
  let a := s.write (radix A n) 2 1
  let J' (i) (z : Data) := Stable s z 21 ∧ I i z.mem
  have init' : J' 0 a := ⟨fun _ _ => if_neg (by omega),init⟩
  have body' (i : ℕ) (hi : i<m) (v : Data) (w : ℕ → Fin (radix A n))
      (idx : v.reg 2=1+i) (lv : v.reg stop=1+m-1) (one : v.reg 1=1) (old : J' i v) :
      ∃ k z, Exec A X Y w body v k z ∧ 0≤k ∧ k≤bound ∧ z.reg 2=1+i ∧ z.reg stop=1+m-1 ∧
        z.reg 1=1 ∧ J' (i+1) (z.write (radix A n) 2 (1+i+1)) := by
    obtain ⟨k,hk,z,ez,sz,zi,inv⟩ := step i hi v w old.1 idx old.2
    refine ⟨k,z,ez,Nat.zero_le _,hk,zi,(sz _ (by omega)).trans lv,(sz _ (by decide)).trans one,?_,inv⟩
    intro j hj
    simp only [Data.write,if_neg (show j≠2 by omega)]
    exact (sz _ hj).trans (old.1 _ hj)
  obtain ⟨k,z,ez,_,hk,_,_,_,inv⟩ :=
    exec_range_bounds (cur:=2) (last:=stop) (one:=1) (base:=1) (m:=m)
      A X Y (dropTape tape 1) a body J' (fun _ => 0) (fun _ => bound) (by omega) (by decide)
      (by omega) space (Nat.mod_eq_of_lt (by omega))
      (by rw [init'.1 _ (by omega),last];omega) r.2.1 init' body'
  rw [rangeCost_const] at hk
  exact ⟨1+k,by omega,z,.seq (.prim (.const 2 1)) ez,inv⟩

set_option maxHeartbeats 600000 in
theorem each_run (body : Cmd) (bound : ℕ) (r : Regs n M N s) (last : s.reg stop=m)
    (big : 21<stop) (space : 1+m<radix A n) (I : ℕ → (ℕ → ℕ) → Prop) (init : I 0 s.mem)
    (step : ∀ i < m, ∀ (a : Data) (w : ℕ → Fin (radix A n)),
      Regs n M N a → a.reg 2=1+i → I i a.mem →
      ∃ k ≤ bound, ∃ z, Exec A X Y w body a k z ∧ Stable a z 21 ∧ z.reg 2=1+i ∧ I (i+1) z.mem) :
    ∃ t ≤ (bound+3)*m+3, ∃ z, Exec A X Y tape (each stop body) s t z ∧ Stable s z 21 ∧ I m z.mem := by
  exact each_stable A X Y tape body bound r.base last big space I init
    (fun i hi a w h => step i hi a w (r.move h))

end XYSort.RAM.Cut
end

-- Solutions.CutScan
section
namespace XYSort.RAM.Cut
open MS Finset
variable {n M N : ℕ} {s : Data} {W : ℕ → ℕ}
def fromDir (rev : Bool) (N j : ℕ) := if rev then N-j else j

def idxDir (rev : Bool) (N j : ℕ) := if rev then N-1-j else j

def startDir (rev : Bool) (n : ℕ) := if rev then 232*n^5 else 231*n^5

def readDir (rev : Bool) (N : ℕ) (W : ℕ → ℕ) (j : ℕ) := W (idxDir rev N j)

def pointer (rev : Bool) (n N j : ℕ) := startDir rev n+fromDir rev N j

theorem value_bound (W : ℕ → ℕ) (k : ℕ) :
    binScan W k ≤ 4*(∑ i ∈ range k, W i) := by
  induction k with
  | zero => rw [binScan];omega
  | succ k ih => rw [binScan,sum_range_succ];omega

theorem bound_step (rev : Bool) (total : (∑ i ∈ range N, W i) ≤ n^60) {j : ℕ} (hj : j<N) :
    binScan (readDir rev N W) j + 4*W (idxDir rev N j) ≤ 4*n^60 := by
  let V := readDir rev N W
  have h : (∑ i ∈ range N, V i) ≤ n^60 := by
    cases rev
    · exact total
    · exact (sum_range_reflect W N).trans_le total
  have a := (sum_le_sum_of_subset (f:=V) (range_mono (show j+1≤N from hj))).trans h
  rw [sum_range_succ] at a
  change binScan V j + 4*V j ≤ _
  have := value_bound V j
  omega

variable (A : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix A n))
theorem head_run (sp : Size n M N (radix A n)) (r : Regs n M N s) (rev : Bool)
    {j : ℕ} (hj : j<N) (idx : s.reg 2=1+j) :
    ∃ z, Exec A X Y tape (straight (scanHead rev)) s 3 z ∧ Stable s z 21 ∧ z.mem=s.mem ∧
      z.reg 2=1+j ∧ z.reg 3=idxDir rev N j ∧ z.reg 4=pointer rev n N j ∧
      z.reg 5=pointer rev n N (j+1) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_⟩ := sp
  have f : N<radix A n := by omega
  have f1 : 231*n^5+j<radix A n := by omega
  have f2 : 231*n^5+j+1<radix A n := by omega
  have f3 : 232*n^5+(N-(1+j))<radix A n := by omega
  have f4 : 232*n^5+(N-(1+j))+1<radix A n := by omega
  cases rev <;> refine ⟨_,straight_exec A X Y (scanHead _) tape s,?_,rfl,idx,?_⟩
  all_goals first
    | intro i hi
      simp only [scanHead,ite_true,ite_false,Bool.false_eq_true,calculate,Prim.eval,Data.write,
        show i≠3 by omega,show i≠4 by omega,show i≠5 by omega]
    | simp (config:={decide:=true}) only [scanHead,idxDir,pointer,startDir,fromDir,calculate,Prim.eval,
        Data.write,Op.eval,if_true,if_false,idx,r.base.2.1,r.count,r.forward,r.backward,
        dec (hj.trans f),minus (by omega : 1+j≤N) f,Nat.mod_eq_of_lt f1,Nat.mod_eq_of_lt f2,
        Nat.mod_eq_of_lt f3,Nat.mod_eq_of_lt f4]; constructor <;> first | trivial | omega

theorem sat {a R : ℕ} (h : a<R) : (a+R-a/a)%R=a-1 := by
  by_cases z : a=0
  · simp [z]
  · rw [Nat.div_self (by omega),minus (by omega) h]

set_option maxHeartbeats 600000 in
theorem counter_run (sp : Size n M N (radix A n)) (r : Regs n M N s)
    {a b t x v i : ℕ} (r2 : s.reg 2=i) (r3 : s.reg 3=t) (r4 : s.reg 4=a)
    (r5 : s.reg 5=b) (lt : t<N) (read : s.mem a=v) (weight : s.mem (230*n^5+t)=x)
    (bound : v+4*x≤4*n^60) :
    ∃ z, Exec A X Y tape (straight scanStep) s 9 z ∧ Stable s z 21 ∧ z.reg 2=i ∧
      ∀ j, z.mem j=if j=b then v+4*x-1 else s.mem j := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_⟩ := sp
  have f1 : 230*n^5+t<radix A n := by omega
  have f2 : x<radix A n := by omega
  have f3 : 4<radix A n := by omega
  have f4 : 4*x<radix A n := by omega
  have f5 : v<radix A n := by omega
  have f6 : v+4*x<radix A n := by omega
  have f7 := (Nat.div_le_self (v+4*x) (v+4*x)).trans_lt f6
  refine ⟨_,straight_exec A X Y scanStep tape s,?_,r2,?_⟩
  · intro j hj
    simp only [scanStep,calculate,Prim.eval,Data.write,Data.store,show j≠6 by omega,show j≠7 by omega,if_false]
  intro j
  simp (config:={decide:=true}) only [scanStep,calculate,Prim.eval,Data.write,Data.store,Op.eval,
    if_true,if_false,r3,r4,r5,r.weights,read,weight,Nat.mod_eq_of_lt f1,Nat.mod_eq_of_lt f2,
    Nat.mod_eq_of_lt f3,Nat.mod_eq_of_lt f4,Nat.mod_eq_of_lt f5,Nat.mod_eq_of_lt f6,
    Nat.mod_eq_of_lt f7,sat f6]

def ScanState (s : Data) (rev : Bool) (n N : ℕ) (W : ℕ → ℕ) (i : ℕ) (mem : ℕ → ℕ) :=
  (∀ j, j<startDir rev n ∨ startDir rev n+(N+1)≤j → mem j=s.mem j) ∧
  ∀ k ≤ i, mem (pointer rev n N k)=binScan (readDir rev N W) k

set_option maxHeartbeats 850000 in
theorem scan_run (sp : Size n M N (radix A n)) (r : Regs n M N s) (rev : Bool)
    (total : (∑ i ∈ range N, W i) ≤ n^60) (weights : ∀ i<N, s.mem (230*n^5+i)=W i)
    (fresh : s.mem (pointer rev n N 0)=0) :
    ∃ t ≤ 15*N+3, ∃ z, Exec A X Y tape (scan rev) s t z ∧ Stable s z 21 ∧
      Frame s z (startDir rev n) (N+1) ∧
      ∀ k≤N, z.mem (pointer rev n N k)=binScan (readDir rev N W) k := by
  have space : 1+N<radix A n := by obtain ⟨_,_,_,_,_,_,_,_,_,_,_⟩ := sp;omega
  refine each_run A X Y tape (scanOne rev) 12 r r.count (by decide) space
    (ScanState s rev n N W) ⟨fun _ _ => rfl,fun k hk => by
      rw [show k=0 by omega,binScan];exact fresh⟩ ?_
  intro i hi a t ra idx old
  obtain ⟨v,ev,sv,mv,vi,r3,r4,r5⟩ := head_run A X Y t sp ra rev hi idx
  have lt : idxDir rev N i < N := by unfold idxDir;split <;> omega
  have read := (congrFun mv _).trans (old.2 i le_rfl)
  have low : 230*n^5+idxDir rev N i<startDir rev n := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_⟩ := sp
    unfold startDir; split <;> omega
  have wt := (congrFun mv _).trans ((old.1 _ (Or.inl low)).trans (weights _ lt))
  obtain ⟨z,ez,sz,zi,hz⟩ := counter_run A X Y (dropTape t 3) sp (ra.move sv) vi r3 r4 r5 lt read wt
    (bound_step rev total hi)
  refine ⟨12,by decide,z,.seq ev ez,fun j hj => (sz j hj).trans (sv j hj),zi,?_,?_⟩
  · intro j hj
    have ne : j≠pointer rev n N (i+1) := by unfold pointer fromDir; split <;> omega
    rw [hz,if_neg ne,mv,old.1 _ hj]
  · intro k hk
    by_cases e : k=i+1
    · subst k;rw [hz,if_pos rfl,binScan];rfl
    · have ne : pointer rev n N k≠pointer rev n N (i+1) := by unfold pointer fromDir;split <;> omega
      rw [hz,if_neg ne,mv,old.2 _ (by omega)]

end XYSort.RAM.Cut
end

-- Solutions.CutCount
section
namespace XYSort.RAM.Cut
open MS Finset
variable {n M N b k H : ℕ} {s : Data} {C : Finset ℕ}
open scoped Classical
def hitAt (C : Finset ℕ) (H b k r : ℕ) : Prop :=
  ∃ c ∈ cutResidue C H r, c < b ∧ b-c ≤ k

noncomputable def bit (C : Finset ℕ) (H b k r : ℕ) := if hitAt C H b k r then 1 else 0

theorem bit_zero (C : Finset ℕ) (H b r : ℕ) : bit C H b 0 r=0 := by
  unfold bit;rw [if_neg]
  rintro ⟨c,_,_,_⟩;omega

theorem bit_le (C : Finset ℕ) (H b k r : ℕ) : bit C H b k r ≤ 1 := by
  unfold bit;split <;> omega

theorem hit_next (C : Finset ℕ) (H b k r : ℕ) :
    hitAt C H b (k+1) r ↔ hitAt C H b k r ∨
      k+1≤b ∧ b-(k+1)∈C ∧ (b-(k+1))%H=r := by
  constructor
  · rintro ⟨c,hc,lt,le⟩
    by_cases d : b-c≤k
    · exact Or.inl ⟨c,hc,lt,d⟩
    rw [show b-(k+1)=c by omega]
    exact Or.inr ⟨by omega,mem_filter.mp hc⟩
  · rintro (⟨c,hc,lt,le⟩ | ⟨h,hc,eq⟩)
    · exact ⟨c,hc,lt,by omega⟩
    · exact ⟨_,mem_filter.mpr ⟨hc,eq⟩,by omega,by omega⟩

theorem bit_eq (C : Finset ℕ) (H b k r : ℕ)
    (h : ¬(k+1≤b ∧ b-(k+1)∈C ∧ (b-(k+1))%H=r)) :
    bit C H b (k+1) r=bit C H b k r := by simp only [bit,hit_next,h,or_false]

theorem bit_new (hk : k<H) (hb : k+1≤b) (hc : b-(k+1)∈C) :
    bit C H b k ((b-(k+1))%H)=0 ∧ bit C H b (k+1) ((b-(k+1))%H)=1 := by
  have no : ¬ hitAt C H b k ((b-(k+1))%H) := by
    rintro ⟨j,hj,lt,le⟩
    have eq : j ≡ b-(k+1) [MOD H] := (mem_filter.mp hj).2
    have small : j-(b-(k+1)) ≡ 0 [MOD H] := by
      apply Nat.ModEq.add_left_cancel' (b-(k+1))
      rw [show b-(k+1)+(j-(b-(k+1)))=j by omega,Nat.add_zero]
      exact eq
    have := small.eq_of_lt_of_lt (by omega) (by omega)
    omega
  simp only [bit,hit_next,no,hb,hc,if_false,false_or,if_true,and_self]

theorem hist_lt {R : ℕ} (sp : Size n M N R) {r : ℕ} (hr : r<Hpar n) :
    233*n^5 ≤ hist n r ∧ hist n r < 234*n^5 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_⟩ := sp;unfold hist;omega

theorem flag_lt {R : ℕ} (sp : Size n M N R) {r i : ℕ} (hr : r<Hpar n) (hi : i<M) :
    235*n^5 ≤ flag n r i ∧ flag n r i < 236*n^5 := by
  have h := Nat.mul_le_mul_right (n^2) (show r+1≤n from hr.trans_le sp.small)
  rw [Nat.succ_mul] at h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_⟩ := sp;unfold flag;omega

theorem flag_eq {i j r q : ℕ} (hi : i<n^2) (hj : j<n^2) (eq : flag n r i=flag n q j) :
    r=q ∧ i=j := by
  have h : r*n^2+i=q*n^2+j := Nat.add_left_cancel eq
  rcases lt_trichotomy r q with d|d|d
  · have t := Nat.mul_le_mul_right (n^2) d;rw [Nat.succ_mul] at t;omega
  · subst q; exact ⟨rfl,Nat.add_left_cancel h⟩
  · have t := Nat.mul_le_mul_right (n^2) d;rw [Nat.succ_mul] at t;omega

structure Window (s : Data) (n i b : ℕ) (C : Finset ℕ) (k : ℕ) (z : Data) : Prop where
  keep : ∀ j, j<6 ∨ j=9 ∨ 21<j → z.reg j=s.reg j
  frame : ∀ j, (∀ r<Hpar n, j ≠ hist n r ∧ j ≠ flag n r i) → z.mem j=s.mem j
  counts : ∀ r<Hpar n, z.mem (hist n r)=s.mem (hist n r)+bit C (Hpar n) b k r
  marks : ∀ r<Hpar n, z.mem (flag n r i)=bit C (Hpar n) b k r

theorem Window.initial {i : ℕ} (zero : ∀ r<Hpar n, s.mem (flag n r i)=0) :
    Window s n i b C 0 s :=
  ⟨fun _ _ => rfl,fun _ _ => rfl,fun r _ => by rw [bit_zero,add_zero],
    fun r hr => by rw [bit_zero,zero r hr]⟩

variable {i : ℕ} {z a : Data}
theorem Window.bump {R v : ℕ} (h : Window s n i b C k z) :
    Window s n i b C k (z.write R 6 v) := by
  refine ⟨fun j hj => ?_,h.frame,h.counts,h.marks⟩
  exact (show _=z.reg j from if_neg (by omega)).trans (h.keep j hj)

theorem Window.miss (h : Window s n i b C k z) (keep : ∀ j, j<7 ∨ j=9 ∨ 21<j → a.reg j=z.reg j)
    (same : a.mem=z.mem) (miss : ¬ (k+1≤b ∧ b-(k+1)∈C)) :
    Window s n i b C (k+1) a := by
  have he (r) := bit_eq C (Hpar n) b k r (fun h => miss ⟨h.1,h.2.1⟩)
  exact ⟨fun j hj => (keep j (by omega)).trans (h.keep j hj),
    fun j hj => (congrFun same j).trans (h.frame j hj),
    fun r hr => by rw [same,he,h.counts r hr],fun r hr => by rw [same,he,h.marks r hr]⟩

theorem Window.hit {R : ℕ} (h : Window s n i b C k z) (sp : Size n M N R) (hi : i<M)
    (hk : k<Hpar n) (hb : k+1≤b) (hc : b-(k+1)∈C)
    (keep : ∀ j, j<7 ∨ j=9 ∨ 21<j → a.reg j=z.reg j)
    (wr : ∀ j, let q := (b-(k+1))%Hpar n
      a.mem j=if j=flag n q i then 1 else if j=hist n q then z.mem j+1 else z.mem j) :
    Window s n i b C (k+1) a := by
  let q := (b-(k+1))%Hpar n
  have hq : q<Hpar n := Nat.mod_lt _ sp.pos
  have up := bit_new hk hb hc
  change bit C (Hpar n) b k q=0 ∧ bit C (Hpar n) b (k+1) q=1 at up
  have wr' (j) : a.mem j=if j=flag n q i then 1 else if j=hist n q then z.mem j+1 else z.mem j := wr j
  refine ⟨fun j hj => (keep j (by omega)).trans (h.keep j hj),?_,?_,?_⟩
  · intro j hj;rw [wr',if_neg (hj _ hq).2,if_neg (hj _ hq).1,h.frame _ hj]
  · intro r hr
    have ne : hist n r ≠ flag n q i := by
      have := hist_lt sp hr; have := flag_lt sp hq hi;omega
    rw [wr',if_neg ne]
    by_cases e : r=q
    · subst r;rw [if_pos rfl,h.counts q hq,up.1,up.2,add_zero]
    · have diff : hist n r≠hist n q := fun d => e (Nat.add_left_cancel d)
      rw [if_neg diff,h.counts r hr,bit_eq _ _ _ _ _ (fun t => e t.2.2.symm)]
  · intro r hr
    by_cases e : r=q
    · subst r;rw [wr',if_pos rfl,up.2]
    · have diff : flag n r i ≠ flag n q i := fun d =>
        e (flag_eq (hi.trans_le sp.hm) (hi.trans_le sp.hm) d).1
      have ne : flag n r i ≠ hist n q := by
        have := hist_lt sp hq; have := flag_lt sp hr hi;omega
      rw [wr',if_neg diff,if_neg ne,h.marks r hr,bit_eq _ _ _ _ _ (fun t => e t.2.2.symm)]

end XYSort.RAM.Cut
end

-- Solutions.CutFire
section
namespace XYSort.RAM.Cut
open MS Finset
variable {n M N i k b : ℕ} {s a z : Data} {W : ℕ → ℕ}
def Guard (s z : Data) := ∀ j, j<7 ∨ j=9 ∨ 21<j → z.reg j=s.reg j

variable (A : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix A n))
theorem check_run (sp : Size n M N (radix A n)) (r : Regs n M N s)
    (tab : Tables s n N W) (hb : b<N) (hk : 1+k≤b) (r5 : s.reg 5=b) (r6 : s.reg 6=1+k) :
    let c := b-(k+1)
    ∃ z, Exec A X Y tape (straight checkOps) s 6 z ∧ Guard s z ∧ z.mem=s.mem ∧
      z.reg 7=c ∧ z.reg 10=binScan W (c+1) ∧ z.reg 11=binReverse N W (c+1) := by
  intro c
  have lt : c+1<N := by unfold c;omega
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_⟩ := sp
  have f1 : b<radix A n := by omega
  have f2 : c+1<radix A n := by omega
  have f3 : 231*n^5+(c+1)<radix A n := by omega
  have f4 : 232*n^5+(c+1)<radix A n := by omega
  obtain ⟨x,y⟩ := tab.fits _ lt.le
  have f5 : binScan W (c+1)<radix A n := by omega
  have f6 : binReverse N W (c+1)<radix A n := by omega
  refine ⟨_,straight_exec A X Y checkOps tape s,?_,rfl,?_⟩
  · intro j hj
    simp only [checkOps,calculate,Prim.eval,Data.write,show j≠7 by omega,show j≠8 by omega,
      show j≠10 by omega,show j≠11 by omega,if_false]
  have sub : (b+radix A n-(1+k))%radix A n=c := (minus hk f1).trans (by unfold c;omega)
  simp (config:={decide:=true}) only [checkOps,calculate,Prim.eval,Data.write,Op.eval,if_true,
    if_false,r5,r6,r.base.2.1,r.forward,r.backward,sub,Nat.mod_eq_of_lt f2,Nat.mod_eq_of_lt f3,
    Nat.mod_eq_of_lt f4,tab.forward _ lt.le,tab.backward _ lt.le,Nat.mod_eq_of_lt f5,
    Nat.mod_eq_of_lt f6,and_self]

set_option maxHeartbeats 700000 in
theorem fire_run (sp : Size n M N (radix A n)) (r : Regs n M N s)
    (hi : i<M) (r3 : s.reg 3=i) {c : ℕ} (r7 : s.reg 7=c)
    (fit : s.mem (hist n (c%Hpar n)) ≤ M+1) :
    ∃ z, Exec A X Y tape (straight fireOps) s 9 z ∧ Guard s z ∧
      ∀ j, let q := c%Hpar n
        z.mem j=if j=flag n q i then 1 else if j=hist n q then s.mem j+1 else s.mem j := by
  let q := c%Hpar n
  have hq : q<Hpar n := Nat.mod_lt _ sp.pos
  have h := hist_lt sp hq
  have h' := flag_lt sp hq hi
  unfold hist at h fit
  unfold flag at h'
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_⟩ := sp
  have f1 : q<radix A n := by omega
  have f2 : 233*n^5+q<radix A n := by omega
  have f3 : s.mem (233*n^5+q)<radix A n := by change s.mem (233*n^5+q)≤M+1 at fit;omega
  have f4 : s.mem (233*n^5+q)+1<radix A n := by change s.mem (233*n^5+q)≤M+1 at fit;omega
  have f5 : q*n^2<radix A n := by omega
  have f6 : q*n^2+i<radix A n := by omega
  have f7 : 235*n^5+(q*n^2+i)<radix A n := by omega
  refine ⟨_,straight_exec A X Y fireOps tape s,?_,?_⟩
  · intro j hj
    simp only [fireOps,calculate,Prim.eval,Data.write,Data.store,show j≠7 by omega,show j≠8 by omega,
      show j≠10 by omega,show j≠11 by omega,if_false]
  intro j
  have eq : c%Hpar n=q := rfl
  simp (config:={decide:=true}) only [fireOps,calculate,Prim.eval,Data.write,Data.store,Op.eval,
    if_true,if_false,r3,r7,r.base.2.1,r.period,r.hist,r.lost,r.sq,eq,hist,flag,
    Nat.mod_eq_of_lt f1,Nat.mod_eq_of_lt f2,Nat.mod_eq_of_lt f3,Nat.mod_eq_of_lt f4,
    Nat.mod_eq_of_lt f5,Nat.mod_eq_of_lt f6,Nat.mod_eq_of_lt f7]
  split_ifs <;> first | rfl | subst j; rfl

set_option maxHeartbeats 1100000 in
theorem test_run (sp : Size n M N (radix A n)) (r : Regs n M N s)
    (tab : Tables s n N W) (hi : i<M) (hb : b<N) (hk : k<J n)
    (r3 : s.reg 3=i) (r5 : s.reg 5=b)
    (fit : ∀ r<Hpar n, s.mem (hist n r) ≤ M)
    (old : Window s n i b (allowedCuts N W) k a) (idx : a.reg 6=1+k) :
    ∃ t ≤ 18, ∃ z, Exec A X Y tape test a t z ∧ z.reg 6=1+k ∧
      Window s n i b (allowedCuts N W) (k+1) z := by
  have a5 := (old.keep 5 (by decide)).trans r5
  by_cases kb : 1+k ≤ b
  · have ra := r.move (z:=a) (fun j hj => old.keep _ (by omega))
    have low (j) (hj : j<233*n^5) : a.mem j=s.mem j := by
      apply old.frame;intro x hx
      have := hist_lt sp hx;have := flag_lt sp hx hi;omega
    have ta : Tables a n N W := by
      have h := sp.mid;have h' := sp.hb
      exact ⟨fun j hj => (low _ (by omega)).trans (tab.forward j hj),
        fun j hj => (low _ (by omega)).trans (tab.backward j hj),tab.fits⟩
    obtain ⟨v,ev,sv,mv,ptr,fwd,bwd⟩ :=
      check_run A X Y (dropTape tape 1) sp ra ta hb kb a5 idx
    have zero := (sv 9 (by decide)).trans ra.base.2.2
    have iv := (sv 6 (by decide)).trans idx
    by_cases hx : v.reg 10 ≤ v.reg 9
    · by_cases hy : v.reg 11 ≤ v.reg 9
      · have hit : b-(k+1)∈allowedCuts N W := mem_allowedCuts.mpr ⟨by omega,by omega,by omega⟩
        have rv := ra.move (z:=v) (fun j hj => sv _ (by omega))
        have bound : v.mem (hist n ((b-(k+1))%Hpar n)) ≤ M+1 := by
          have h := Nat.mod_lt (b-(k+1)) sp.pos
          rw [mv,old.counts _ h]
          exact Nat.add_le_add (fit _ h) (bit_le _ _ _ _ _)
        obtain ⟨z,ez,sz,wr⟩ := fire_run A X Y (dropTape (dropTape (dropTape (dropTape tape 1) 6) 1) 1)
          sp rv hi ((sv 3 (by decide)).trans ((old.keep _ (by decide)).trans r3)) ptr bound
        refine ⟨18,by decide,z,.ifTrue (by omega) (.seq ev (.ifTrue hx (.ifTrue hy ez))),
          (sz 6 (by decide)).trans iv,old.hit sp hi (hk.trans_le sp.win) (by omega) hit
            (fun j hj => (sz j hj).trans (sv j hj)) ?_⟩
        intro j;rw [←mv];exact wr j
      · refine ⟨10,by decide,v,.ifTrue (by omega) (.seq ev (.ifTrue hx (.ifFalse hy .skip))),
          iv,old.miss sv mv ?_⟩
        rintro ⟨_,h⟩;have := (mem_allowedCuts.mp h).2.2;omega
    · refine ⟨9,by decide,v,.ifTrue (by omega) (.seq ev (.ifFalse hx .skip)),
        iv,old.miss sv mv ?_⟩
      rintro ⟨_,h⟩;have := (mem_allowedCuts.mp h).2.1;omega
  · exact ⟨2,by decide,a,.ifFalse (by omega) .skip,idx,
      old.miss (fun _ _ => rfl) rfl (by omega)⟩

end XYSort.RAM.Cut
end

-- Solutions.CutWindow
section
namespace XYSort.RAM.Cut
open MS Finset
open scoped Classical
variable {n M N i b : ℕ} {s a z : Data} {W : ℕ → ℕ} {good : Finset (Fin M)} {bin : Fin M → ℕ}
def before (S : Finset (Fin M)) (j : ℕ) := (S.filter fun i => i.val<j).card

theorem before_zero (S : Finset (Fin M)) : before S 0=0 := by simp [before]

theorem before_full (S : Finset (Fin M)) : before S M=S.card := by
  unfold before;rw [filter_true_of_mem (fun i _ => i.isLt)]

theorem before_le (S : Finset (Fin M)) (j) : before S j≤M :=
  (card_le_univ _).trans_eq (Fintype.card_fin _)

theorem before_succ (S : Finset (Fin M)) (j : Fin M) :
    before S (j.val+1)=before S j.val+if j∈S then 1 else 0 := by
  by_cases h : j∈S
  · have eq : S.filter (fun i => i.val<j.val+1) = insert j (S.filter fun i => i.val<j.val) := by
      ext i
      simp only [mem_filter,mem_insert]
      by_cases x : i=j
      · subst i;simp [h]
      · have ne : i.val≠j.val := fun d => x (Fin.ext d)
        simp [x,show i.val<j.val+1 ↔ i.val<j.val by omega]
    unfold before
    rw [eq,card_insert_of_notMem (by simp),if_pos h]
  · have eq : S.filter (fun i => i.val<j.val+1) = S.filter fun i => i.val<j.val := by
      ext i
      simp only [mem_filter]
      apply and_congr_right;intro hi
      have ne : i.val≠j.val := fun e => h (Fin.ext e ▸ hi)
      omega
    unfold before
    rw [eq,if_neg h,add_zero]

structure Tally (s : Data) (n N : ℕ) (W : ℕ → ℕ) (good : Finset (Fin M)) (bin : Fin M → ℕ)
    (j : ℕ) (mem : ℕ → ℕ) : Prop where
  frame : ∀ a, a<233*n^5 ∨ 236*n^5≤a → mem a=s.mem a
  counts : ∀ r<Hpar n, mem (hist n r)=before (loss n N W good bin r) j
  flags : ∀ r<Hpar n, ∀ t : Fin M, mem (flag n r t.val)=
    if t.val<j ∧ t∈loss n N W good bin r then 1 else 0

theorem Tally.initial {R : ℕ} (sp : Size n M N R)
    (fresh : ∀ j, 233*n^5≤j → j<236*n^5 → s.mem j=0) :
    Tally s n N W good bin 0 s.mem := by
  refine ⟨fun _ _ => rfl,?_,?_⟩
  · intro r hr
    have := hist_lt sp hr
    rw [before_zero,fresh _ (by omega) (by omega)]
  · intro r hr t
    have := flag_lt sp hr t.isLt
    rw [if_neg (by omega),fresh _ (by omega) (by omega)]

theorem Tally.skip {j : Fin M} (h : Tally s n N W good bin j.val a.mem)
    (bad : j∉good) (eq : z.mem=a.mem) : Tally s n N W good bin (j.val+1) z.mem := by
  rw [eq];refine ⟨h.frame,?_,?_⟩
  · intro r hr
    have notin : j∉loss n N W good bin r := fun e => bad (mem_filter.mp e).1
    rw [before_succ,if_neg notin,add_zero,h.counts _ hr]
  · intro r hr t
    rw [h.flags _ hr]
    by_cases ht : t=j
    · subst t;simp [loss,discarded,bad]
    · have : t.val≠j.val := fun e => ht (Fin.ext e)
      simp only [show t.val<j.val+1 ↔ t.val<j.val by omega]

theorem Tally.add {j : Fin M} {R : ℕ} (sp : Size n M N R)
    (h : Tally s n N W good bin j.val a.mem)
    (ok : j∈good) (win : Window a n j.val (bin j) (allowedCuts N W) (J n) z) :
    Tally s n N W good bin (j.val+1) z.mem := by
  have eq (r) : (if j∈loss n N W good bin r then 1 else 0)=
      bit (allowedCuts N W) (Hpar n) (bin j) (J n) r := by
    simp [loss,discarded,ok,bit,hitAt]
  refine ⟨?_,?_,?_⟩
  · intro k hk
    rw [win.frame _,h.frame _ hk]
    intro r hr;have := hist_lt sp hr;have := flag_lt sp hr j.isLt;omega
  · intro r hr
    rw [before_succ,eq,win.counts _ hr,h.counts _ hr]
  · intro r hr t
    by_cases ht : t=j
    · subst t;rw [win.marks _ hr,←eq,if_congr (and_iff_right (Nat.lt_succ_self _)) rfl rfl]
    · have ne : t.val≠j.val := fun e => ht (Fin.ext e)
      rw [win.frame _,h.flags _ hr];simp only [show t.val<j.val+1 ↔ t.val<j.val by omega]
      intro q hq
      have := flag_lt sp hr t.isLt
      have := hist_lt sp hq
      exact ⟨by omega,fun d => ne (flag_eq (t.isLt.trans_le sp.hm) (j.isLt.trans_le sp.hm) d).2⟩

variable (A : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix A n))
theorem window_run (sp : Size n M N (radix A n)) (r : Regs n M N s)
    (tab : Tables s n N W) (hi : i<M) (hb : b<N)
    (r3 : s.reg 3=i) (r5 : s.reg 5=b)
    (fit : ∀ r<Hpar n, s.mem (hist n r) ≤ M)
    (fresh : ∀ r<Hpar n, s.mem (flag n r i)=0) :
    ∃ t ≤ 21*J n+3, ∃ z, Exec A X Y tape windowCmd s t z ∧
      Window s n i b (allowedCuts N W) (J n) z := by
  have space : 1+J n < radix A n := by obtain ⟨_,_,_,_,_,_,_,_,_,_,_⟩ := sp;omega
  let a := s.write (radix A n) 6 1
  let I := Window s n i b (allowedCuts N W)
  have init : I 0 a := (Window.initial fresh).bump
  have body (k) (hk : k<J n) (v : Data) (w : ℕ → Fin (radix A n))
      (idx : v.reg 6=1+k) (_ : v.reg 29=1+J n-1) (_ : v.reg 1=1) (old : I k v) :
      ∃ u z, Exec A X Y w test v u z ∧ 0≤u ∧ u≤18 ∧ z.reg 6=1+k ∧ z.reg 29=1+J n-1 ∧
        z.reg 1=1 ∧ I (k+1) (z.write (radix A n) 6 (1+k+1)) := by
    obtain ⟨u,hu,z,ez,zi,new⟩ := test_run A X Y w sp r tab hi hb hk r3 r5 fit old idx
    exact ⟨u,z,ez,Nat.zero_le _,hu,zi,by rw [new.keep 29 (by decide),r.window];omega,
      (new.keep 1 (by decide)).trans r.base.2.1,new.bump⟩
  obtain ⟨t,z,ez,_,ht,_,_,_,post⟩ :=
    exec_range_bounds (cur:=6) (last:=29) (one:=1) (base:=1) (m:=J n)
      A X Y (dropTape tape 1) a test I (fun _ => 0) (fun _ => 18)
      (by decide) (by decide) (by omega) space (Nat.mod_eq_of_lt (by omega))
      (by rw [init.keep 29 (by decide),r.window];omega) r.base.2.1 init body
  rw [rangeCost_const] at ht
  exact ⟨1+t,by omega,z,.seq (.prim (.const 6 1)) ez,post⟩

end XYSort.RAM.Cut
end

-- Solutions.GapQueries
section
namespace XYSort.GapQueries
variable {n m : ℕ}
/-- Signed sums of table entries. -/
structure Expr (n : ℕ) where
  pos : List (Cell n)
  neg : List (Cell n)

def sumXY (X Y : Fin n → ℝ) (L : List (Cell n)) :=
  (L.map fun p => X p.1 + Y p.2).sum

def diffXY (X Y : Fin n → ℝ) (c : Expr n) :=
  sumXY X Y c.pos - sumXY X Y c.neg

def add (a b : Expr n) : Expr n := ⟨a.pos ++ b.pos,a.neg ++ b.neg⟩

def sub (a b : Expr n) : Expr n := ⟨a.pos ++ b.neg,a.neg ++ b.pos⟩

variable (p q : Fin m → Cell n) (rep : ℕ → Fin m → Fin m)
def residualExpr : ℕ → Fin m → Expr n
  | 0, i => ⟨[p i],[q i]⟩
  | t+1, i => sub (residualExpr t i) (residualExpr t (rep t i))

variable (X Y : Fin n → ℝ)
def gapsAt (i : Fin m) :=
  X (p i).1 + Y (p i).2 - (X (q i).1 + Y (q i).2)

theorem sum_append (a b : List (Cell n)) :
    sumXY X Y (a++b) = sumXY X Y a + sumXY X Y b := by simp [sumXY]

theorem eval_add (a b : Expr n) :
    diffXY X Y (add a b) = diffXY X Y a + diffXY X Y b := by
  simp only [diffXY,add,sum_append]
  ring

theorem eval_sub (a b : Expr n) :
    diffXY X Y (sub a b) = diffXY X Y a - diffXY X Y b := by
  simp only [diffXY,sub,sum_append]
  ring

theorem residual_eval (t : ℕ) (i : Fin m) :
    diffXY X Y (residualExpr p q rep t i) = residual (gapsAt p q X Y) rep t i := by
  induction t generalizing i with
  | zero => simp [residualExpr,residual,gapsAt,diffXY,sumXY]
  | succ t ih => rw [residualExpr,eval_sub,ih,ih,residual]

theorem residual_length (t : ℕ) (i : Fin m) :
    (residualExpr p q rep t i).pos.length = 2^t ∧
    (residualExpr p q rep t i).neg.length = 2^t := by
  induction t generalizing i with
  | zero => simp [residualExpr]
  | succ t ih =>
    simp only [residualExpr,sub,List.length_append,(ih _).1,(ih _).2,pow_succ,mul_two,and_self]

/-- The midpoint comparison of Section 5.1. Setting l = u = j gives
the ordinary comparison to residual j, used in computing extrema. -/
def test (t : ℕ) (i l u : Fin m) : Expr n :=
  let R := residualExpr p q rep t
  sub (add (R i) (R i)) (add (R l) (R u))

theorem test_eval (t : ℕ) (i l u : Fin m) :
    diffXY X Y (test p q rep t i l u) =
      let r := residual (gapsAt p q X Y) rep t
      r i + r i - (r l + r u) := by
  simp only [test,eval_sub,eval_add,residual_eval]

theorem test_length (t : ℕ) (i l u : Fin m) :
    (test p q rep t i l u).pos.length = 4 * 2^t ∧
    (test p q rep t i l u).neg.length = 4 * 2^t := by
  simp only [test,sub,add,List.length_append,(residual_length p q rep t _).1,
    (residual_length p q rep t _).2,and_self]
  ring

def loaded (s : State) : ℕ → List (Cell n) → Prop
  | _, [] => True
  | base, c :: cs =>
    s.reg base = c.1.val ∧ s.reg (base+1) = c.2.val ∧ loaded s (base+2) cs

theorem args_length (base count : ℕ) : (args base count).length = 2*count := by
  induction count generalizing base with
  | zero => rfl
  | succ c ih => simp [args,ih,mul_add]

theorem loaded_read (s : State) (base : ℕ) (cs : List (Cell n)) (h : loaded s base cs) :
    readSum X Y s (args base cs.length) = sumXY X Y cs := by
  induction cs generalizing base with
  | nil => simp [readSum,args,sumXY]
  | cons c cs ih =>
    rw [loaded] at h
    have rest := ih (base+2) h.2.2
    unfold readSum sumXY at rest ⊢
    simp [args,h.1,h.2.1,c.1.isLt,c.2.isLt,rest,add_assoc]

end XYSort.GapQueries
end

-- Solutions.QueryPath
section
namespace XYSort.RAM.Paths
open GapQueries MS
variable {n B a x v d : ℕ} {s z : Data} {P : Program} {X Y : Fin n → ℝ}
inductive Path (B : ℕ) (mem : ℕ → ℕ) : ℕ → List ℕ → ℕ → Prop
  | nil {a : ℕ} : a < B → Path B mem a [] a
  | cons {a i : ℕ} {l : List ℕ} {v : ℕ} : a+i < B → Path B mem (mem (a+i)) l v → Path B mem a (i::l) v

def Reads (B : ℕ) (s : Data) (t : Term) (c : Cell n) :=
  s.reg (10+t.1.val) < B ∧ Path B s.mem (s.reg (10+t.1.val)) t.2 (indexCell n c).val

theorem walk_flags (l : List ℕ) : ClockSafe (walk l) ∧ ClockDeterministic (walk l) := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons i l ih =>
    unfold ClockSafe ClockDeterministic at *
    simp only [walk,Cmd.clockSafe,Cmd.clockDeterministic, Bool.and_eq_true]
    exact ⟨⟨rfl,rfl,rfl,ih.1⟩,rfl,rfl,rfl,ih.2⟩

theorem fetch_flags (t : Term) : ClockSafe (fetch t) ∧ ClockDeterministic (fetch t) := by
  have h : clockOrdinary (10+t.1.val) = true := by simp [clockOrdinary];omega
  exact ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(walk_flags _).1⟩,
    Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨h,rfl⟩,(walk_flags _).2⟩⟩

variable (P : Program) (X Y : Fin n → ℝ)
theorem walk_run {l : List ℕ} (tape : ℕ → Fin (radix P n)) (s : Data)
    (h : Path (radix P n) s.mem a l v) (r : s.reg 2=a) :
    ∃ z, Exec P X Y tape (walk l) s (3*l.length) z ∧ z.mem=s.mem ∧ z.reg 2=v ∧
      ∀ j, j≠2 → j≠3 → z.reg j=s.reg j := by
  induction l generalizing s a tape with
  | nil =>
    cases h with
    | nil => exact ⟨s,.skip,rfl,r,fun _ _ _ => rfl⟩
  | cons i l ih =>
    cases h with
    | cons hi rest =>
    have val : s.mem (a+i) < radix P n := by cases rest <;> omega
    let u := s.write (radix P n) 3 i
    let w := u.write (radix P n) 2 (u.reg 2+u.reg 3)
    let y := w.write (radix P n) 2 (w.mem (w.reg 2))
    let next := dropTape (dropTape (dropTape tape 1) 1) 1
    have y2 : y.reg 2 = s.mem (a+i) := by
      simp [y,w,u,Data.write,r,Nat.mod_eq_of_lt (by omega : i < radix P n),
        Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt val]
    obtain ⟨z,ez,m,q,k⟩ := ih next y rest y2
    refine ⟨z,?_,m,q,?_⟩
    · rw [List.length_cons,show 3*(l.length+1)=1+(1+(1+3*l.length)) by omega]
      exact .seq (.prim (.const 3 i)) (.seq (.prim (.bin 2 .add 2 3))
        (.seq (.prim (.load 2 2)) ez))
    · intro j h2 h3
      rw [k j h2 h3]
      simp [y,w,u,Data.write,h2,h3]

theorem fetch_run (t : Term) (c : Cell n) (tape : ℕ → Fin (radix P n)) (s : Data)
    (h : Reads (radix P n) s t c) (base : Base n s) :
    ∃ z, Exec P X Y tape (fetch t) s (1+3*t.2.length) z ∧ z.mem=s.mem ∧
      z.reg 2=(indexCell n c).val ∧ ∀ j, j≠2 → j≠3 → z.reg j=s.reg j := by
  let u := s.write (radix P n) 2 (s.reg (10+t.1.val) + s.reg 9)
  have v : u.reg 2 = s.reg (10+t.1.val) := by
    simp [u,Data.write,base.2.2,Nat.mod_eq_of_lt h.1]
  obtain ⟨z,ez,m,q,k⟩ := walk_run P X Y (dropTape tape 1) u h.2 v
  exact ⟨z,.seq (.prim (.bin 2 .add (10+t.1.val) 9)) ez,m,q,fun j h2 h3 =>
    (k j h2 h3).trans (if_neg h2)⟩

end XYSort.RAM.Paths
end

-- Solutions.QueryArgs
section
namespace XYSort.RAM.Paths
open MS GapQueries
variable {n d B : ℕ} {s z : Data} {ts : List Term} {cs : List (Cell n)}
def table (B : ℕ) (s : Data) : List Term → List (Cell n) → Prop
  | [], [] => True
  | t::ts, c::cs => Reads B s t c ∧ table B s ts cs
  | _, _ => False

def total (cs : List (Cell n)) := (cs.map fun c => (indexCell n c).val+1).sum

theorem total_cons (c : Cell n) (l : List (Cell n)) :
    total (c::l)=(indexCell n c).val+1+total l := by simp [total]

theorem total_le (l : List (Cell n)) : total l ≤ l.length*n^2 := by
  induction l with
  | nil => simp [total]
  | cons c cs ih =>
    have := (indexCell n c).isLt
    rw [total_cons,List.length_cons,Nat.succ_mul]
    omega

theorem table.transfer (h : table B s ts cs) (m : z.mem=s.mem)
    (r : ∀ j, 10 ≤ j → j ≤ 12 → z.reg j=s.reg j) : table B z ts cs := by
  induction ts generalizing cs with
  | nil => cases cs <;> exact h
  | cons t l ih =>
    cases cs with
    | nil => contradiction
    | cons c cs =>
      rw [table] at h ⊢
      refine ⟨?_,ih h.2⟩
      unfold Reads
      rw [m,r _ (by omega) (by omega)]
      exact h.1

theorem table.length (h : table B s ts cs) : cs.length=ts.length := by
  induction ts generalizing cs with
  | nil => cases cs <;> first | rfl | contradiction
  | cons t l ih =>
    cases cs with
    | nil => contradiction
    | cons c cs => rw [table] at h; simp [ih h.2]

theorem gather_flags (hd : 100 ≤ d) (l : List Term) :
    ClockSafe (gather d l) ∧ ClockDeterministic (gather d l) := by
  induction l generalizing d with
  | nil => exact ⟨rfl,rfl⟩
  | cons t l ih =>
    have safe : ClockSafe (unpack d) := by
      simp [ClockSafe,unpack,Cmd.clockSafe,Prim.clockSafe];omega
    have det : ClockDeterministic (unpack d) := rfl
    have h := ih (d:=d+2) (by omega)
    have f := fetch_flags t
    exact ⟨Bool.and_eq_true_iff.mpr ⟨f.1,Bool.and_eq_true_iff.mpr ⟨safe,h.1⟩⟩,
      Bool.and_eq_true_iff.mpr ⟨f.2,Bool.and_eq_true_iff.mpr ⟨det,h.2⟩⟩⟩

variable (P : Program) (X Y : Fin n → ℝ)
set_option maxHeartbeats 600000 in
theorem unpack_run (hd : 100 ≤ d) (tape : ℕ → Fin (radix P n)) (s : Data)
    (c : Cell n) (base : Base n s) (id : s.reg 2=(indexCell n c).val)
    (fit : s.reg 4 + (indexCell n c).val+1 < radix P n) :
    ∃ z, Exec P X Y tape (unpack d) s 4 z ∧ z.mem=s.mem ∧
      z.reg d=c.1.val ∧ z.reg (d+1)=c.2.val ∧ z.reg 4=s.reg 4+(indexCell n c).val+1 ∧
      ∀ j, j < d → j≠4 → z.reg j=s.reg j := by
  let u := s.write (radix P n) d (s.reg 2 / s.reg 0)
  let b := u.write (radix P n) (d+1) (u.reg 2 % u.reg 0)
  let a := b.write (radix P n) 4 (b.reg 4 + b.reg 2)
  let z := a.write (radix P n) 4 (a.reg 4 + a.reg 1)
  have eq (j) (hj : j < d) : b.reg j = s.reg j := by
    simp [b,u,Data.write,show j ≠ d by omega,show j ≠ d+1 by omega]
  have r := input_fits (n:=n) P
  refine ⟨z,.seq (.prim (.bin d .div 2 0)) (.seq (.prim (.bin (d+1) .rem 2 0))
    (.seq (.prim (.bin 4 .add 4 2)) (.prim (.bin 4 .add 4 1)))),rfl,?_,?_,?_,?_⟩
  · simp [z,a,b,u,Data.write,show d≠4 by omega,id,base.1,(indexCell_decode c).1,
      Nat.mod_eq_of_lt (c.1.isLt.trans r)]
  · simp [z,a,b,u,Data.write,show d+1≠4 by omega,show 2≠d by omega,show 0≠d by omega,
      id,base.1,(indexCell_decode c).2,Nat.mod_eq_of_lt (c.2.isLt.trans r)]
  · simp [z,a,Data.write,eq 4 (by omega),eq 2 (by omega),eq 1 (by omega),base.2.1,id,
      Nat.mod_eq_of_lt (by omega : s.reg 4 + (indexCell n c).val < radix P n),
      Nat.mod_eq_of_lt fit]
  · intro j hj h
    simp [z,a,Data.write,h,eq j hj]

end XYSort.RAM.Paths
end

-- Solutions.QueryGather
section
namespace XYSort.RAM.Paths
open MS GapQueries
variable {n d B : ℕ} {s z : Data} {ts : List Term} {cs : List (Cell n)}
def Kept (d : ℕ) (s z : Data) := ∀ j, j < d → j≠2 → j≠3 → j≠4 → z.reg j=s.reg j

theorem Kept.base (hd : 100 ≤ d) (k : Kept d s z) (b : Base n s) : Base n z :=
  ⟨(k 0 (by omega) (by decide) (by decide) (by decide)).trans b.1,
    (k 1 (by omega) (by decide) (by decide) (by decide)).trans b.2.1,
    (k 9 (by omega) (by decide) (by decide) (by decide)).trans b.2.2⟩

theorem total_tie (s : Data) (d : ℕ) (h : loaded (s.atPC 0) d cs) :
    readTie n (s.atPC 0) (args d cs.length)=total cs := by
  induction cs generalizing d with
  | nil => simp [args,readTie,total]
  | cons c cs ih =>
    rw [loaded] at h
    have e := ih (d+2) h.2.2
    unfold readTie at e
    rw [total_cons]
    simp [args,readTie,h.1,h.2.1,c.1.isLt,c.2.isLt,e,indexCell_val]
    omega

variable (P : Program) (X Y : Fin n → ℝ)
set_option maxHeartbeats 750000 in
theorem gather_run (hd : 100 ≤ d) (tape : ℕ → Fin (radix P n)) (s : Data)
    (base : Base n s) (h : table (radix P n) s ts cs)
    (fit : s.reg 4 + total cs < radix P n) :
    ∃ z, Exec P X Y tape (gather d ts) s (work ts) z ∧ z.mem=s.mem ∧ Kept d s z ∧
      z.reg 4=s.reg 4+total cs ∧ loaded (z.atPC 0) d cs := by
  induction ts generalizing d s cs tape with
  | nil =>
    cases cs with
    | cons => contradiction
    | nil => exact ⟨s,.skip,rfl,fun _ _ _ _ _ => rfl,rfl,trivial⟩
  | cons t l ih =>
    cases cs with
    | nil => contradiction
    | cons c cs =>
    rw [table] at h
    rw [total_cons] at fit
    obtain ⟨u,eu,um,u2,uk⟩ := fetch_run P X Y t c tape s h.1 base
    have ke : Kept d s u := fun i _ a b _ => uk i a b
    have u4 := uk 4 (by decide) (by decide)
    let next := dropTape tape (1+3*t.2.length)
    obtain ⟨v,ev,vm,vx,vy,v4,vk⟩ := unpack_run P X Y hd next u c (ke.base hd base) u2 (by omega)
    have keep : Kept d s v := fun j hj j2 j3 j4 => (vk j hj j4).trans (uk j j2 j3)
    have mem := vm.trans um
    have copy := h.2.transfer mem (fun j a b => keep j (by omega) (by omega) (by omega) (by omega))
    obtain ⟨z,ez,zm,zk,z4,load⟩ := ih (d:=d+2) (by omega) (dropTape next 4) v
      (keep.base hd base) copy (by omega)
    refine ⟨z,.seq eu (.seq ev ez),zm.trans mem,fun j hj j2 j3 j4 =>
      (zk j (by omega) j2 j3 j4).trans (keep j hj j2 j3 j4),?_,?_⟩
    · rw [total_cons];omega
    · exact ⟨(zk d (by omega) (by omega) (by omega) (by omega)).trans vx,
        (zk (d+1) (by omega) (by omega) (by omega) (by omega)).trans vy,load⟩

end XYSort.RAM.Paths
end

-- Solutions.QueryDecide
section
namespace XYSort.RAM.Paths
open GapQueries MS
variable {n C : ℕ} {ε : ℝ} {s : Data} {X Y : Fin n → ℝ}
theorem args_ok (d l : ℕ) (hd : 100 ≤ d) :
    (args d l).all (fun p => clockOrdinary p.2) = true := by
  induction l generalizing d with
  | zero => rfl
  | succ m ih =>
    have h : clockOrdinary d = true := by simp [clockOrdinary];omega
    have g : clockOrdinary (d+1) = true := by simp [clockOrdinary];omega
    simp [args,h,g,ih (d+2) (by omega)]

theorem check_flags (a b : ℕ) :
    ClockSafe (check (args 100 a) (args (100+2*a) b)) ∧
    ClockDeterministic (check (args 100 a) (args (100+2*a) b)) :=
  ⟨rfl,Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨args_ok _ _ (by omega),
    args_ok _ _ (by omega)⟩,rfl⟩⟩

variable (P : Program) (X Y : Fin n → ℝ)
theorem check_run (tape : ℕ → Fin (radix P n)) (s : Data)
    (lhs rhs : List (Bool × ℕ)) (base : Base n s) (two : s.reg 6=2)
    (three : 3 < radix P n) (pert : Perturbation X Y C ε)
    (hl : lhs.length ≤ C) (hr : rhs.length ≤ C)
    (l : readTie n (s.atPC 0) lhs=s.reg 5) (r : readTie n (s.atPC 0) rhs=s.reg 4) :
    ∃ z, Exec P X Y tape (check lhs rhs) s 4 z ∧ z.mem=s.mem ∧
      (∀ j, j≠7 → z.reg j=s.reg j) ∧
      (z.reg 7=0 ↔ readSum (perturbX X ε) (perturbY Y ε) (s.atPC 0) lhs <
        readSum (perturbX X ε) (perturbY Y ε) (s.atPC 0) rhs) := by
  let a := readSum X Y (s.atPC 0) lhs
  let b := readSum X Y (s.atPC 0) rhs
  let code := if a<b then 0 else if a=b then 1 else 2
  have cmp := (pert.compare (s.atPC 0) lhs rhs hl hr).1
  rw [l,r] at cmp
  have hcode : code ≤ 2 := by unfold code; split_ifs <;> decide
  let v := s.write (radix P n) 7 code
  have step : Exec P X Y tape (.query 7 lhs rhs) s 1 v := .prim _
  have v7 : v.reg 7=code := Nat.mod_eq_of_lt (by omega)
  by_cases h : s.reg 4≤s.reg 5
  · let w := v.write (radix P n) 7 (v.reg 7+v.reg 1)
    have w7 : w.reg 7=code+1 := by
      change (v.reg 7+s.reg 1)%radix P n=_
      rw [v7,base.2.1,Nat.mod_eq_of_lt (by omega)]
    refine ⟨_,.seq step (.seq (.ifTrue (show v.reg 4≤v.reg 5 from h) (.prim (.bin 7 .add 7 1))) (.prim (.bin 7 .div 7 6))),
      rfl,?_,?_⟩
    · intro r hr
      simp only [v,Prim.eval,Data.write,hr,if_false]
    · change (w.reg 7/s.reg 6)%radix P n=0 ↔ _
      rw [w7,two,Nat.mod_eq_of_lt (by omega),cmp]
      change _ ↔ a<b ∨ a=b ∧ s.reg 5<s.reg 4
      unfold code
      split_ifs with lt eq <;> simp [*,h.not_gt]
  · refine ⟨_,.seq step (.seq (.ifFalse (show ¬v.reg 4≤v.reg 5 from h) .skip) (.prim (.bin 7 .div 7 6))),rfl,?_,?_⟩
    · intro r hr
      simp only [v,Prim.eval,Data.write,hr,if_false]
    · change (v.reg 7/s.reg 6)%radix P n=0 ↔ _
      rw [v7,two,Nat.mod_eq_of_lt (by omega),cmp]
      change _ ↔ a<b ∨ a=b ∧ s.reg 5<s.reg 4
      unfold code
      split_ifs with lt eq <;> simp [*,Nat.lt_of_not_ge h]

end XYSort.RAM.Paths
end

-- Solutions.QueryCompiler
section
namespace XYSort.RAM.Paths
open GapQueries MS
variable {n d e C : ℕ} {s z : Data} {ts : List Term} {cs : List (Cell n)} {ε : ℝ}
theorem preserve_loaded (hd : 100 ≤ d) (h : d+2*cs.length ≤ e)
    (k : ∀ j, d ≤ j → j < e → z.reg j=s.reg j) (l : loaded (s.atPC 0) d cs) : loaded (z.atPC 0) d cs := by
  induction cs generalizing d with
  | nil => trivial
  | cons c cs ih =>
    rw [List.length_cons] at h
    rw [loaded] at l
    exact ⟨(k d le_rfl (by omega)).trans l.1,
      (k (d+1) (by omega) (by omega)).trans l.2.1,
      ih (by omega) (by omega) (fun j hj he => k j (by omega) he) l.2.2⟩

theorem collect_flags (hd : 100 ≤ d) (l : List Term) :
    ClockSafe (collect d l) ∧ ClockDeterministic (collect d l) :=
  ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(gather_flags hd l).1⟩,
    Bool.and_eq_true_iff.mpr ⟨rfl,(gather_flags hd l).2⟩⟩

theorem compare_flags (l r : List Term) :
    ClockSafe (compare l r) ∧ ClockDeterministic (compare l r) := by
  have f := collect_flags (d:=100) le_rfl l
  have g := collect_flags (d:=100+2*l.length) (by omega) r
  have h := check_flags l.length r.length
  exact ⟨Bool.and_eq_true_iff.mpr ⟨f.1,Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr
    ⟨g.1,Bool.and_eq_true_iff.mpr ⟨rfl,h.1⟩⟩⟩⟩,Bool.and_eq_true_iff.mpr ⟨f.2,
    Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨g.2,
      Bool.and_eq_true_iff.mpr ⟨rfl,h.2⟩⟩⟩⟩⟩

variable (P : Program) (X Y : Fin n → ℝ)
theorem collect_run (hd : 100 ≤ d) (tape : ℕ → Fin (radix P n)) (s : Data)
    (base : Base n s) (h : table (radix P n) s ts cs) (fit : total cs < radix P n) :
    ∃ z, Exec P X Y tape (collect d ts) s (1+work ts) z ∧ z.mem=s.mem ∧ Kept d s z ∧
      z.reg 4=total cs ∧ loaded (z.atPC 0) d cs := by
  let a := s.write (radix P n) 4 0
  have r (j) (hj : j≠4) : a.reg j=s.reg j := if_neg hj
  have z : a.reg 4=0 := Nat.zero_mod _
  have v : table (radix P n) a ts cs := h.transfer rfl (fun j hj _ => r j (by omega))
  obtain ⟨u,ex,m,k,u4,l⟩ := gather_run P X Y hd (dropTape tape 1) a base v (by omega)
  exact ⟨u,.seq (.prim (.const 4 0)) ex,m,fun j hj h2 h3 h4 => (k j hj h2 h3 h4).trans (r _ h4),
    by omega,l⟩

set_option maxHeartbeats 1000000 in
theorem compare_run {l r : List Term} {A B : List (Cell n)}
    (tape : ℕ → Fin (radix P n)) (s : Data)
    (base : Base n s) (a : table (radix P n) s l A) (b : table (radix P n) s r B)
    (hn : 3 ≤ n) (cap : C*n^2 < radix P n) (pert : Perturbation X Y C ε)
    (hl : 2*l.length ≤ C) (hr : 2*r.length ≤ C) :
    ∃ z, Exec P X Y tape (compare l r) s (time l r) z ∧ z.mem=s.mem ∧
      (∀ j, j<100 → (j<2 ∨ 7<j) → z.reg j=s.reg j) ∧
      (z.reg 7=0 ↔ sumXY (perturbX X ε) (perturbY Y ε) A <
        sumXY (perturbX X ε) (perturbY Y ε) B) := by
  have large := hn.trans_lt (input_fits P)
  have fit := (total_le A).trans_lt ((Nat.mul_le_mul_right (n^2)
    (show A.length ≤ C by have := a.length;omega)).trans_lt cap)
  have fit' := (total_le B).trans_lt ((Nat.mul_le_mul_right (n^2)
    (show B.length ≤ C by have := b.length;omega)).trans_lt cap)
  obtain ⟨u,eu,um,ku,u4,lu⟩ := collect_run P X Y (d:=100) le_rfl tape s base a fit
  let w := dropTape tape (1+work l)
  let v := u.write (radix P n) 5 (u.reg 4+u.reg 9)
  have ub := ku.base le_rfl base
  have v5 : v.reg 5=total A := by
    simp [v,Data.write,ub.2.2,u4,Nat.mod_eq_of_lt fit]
  have kv (j) (hj : j ≠ 5) : v.reg j=u.reg j := if_neg hj
  have vb : Base n v := ub
  let e := 100+2*l.length
  have he : 100 ≤ e := by unfold e;omega
  have vc : table (radix P n) v r B := b.transfer um fun j hj hj' =>
    (kv _ (by omega)).trans (ku _ (by omega) (by omega) (by omega) (by omega))
  obtain ⟨y,ey,ym,ky,y4,ly⟩ := collect_run P X Y he (dropTape w 1) v vb vc fit'
  let p := y.write (radix P n) 6 2
  have kp (j) (hj : j≠6) : p.reg j=y.reg j := if_neg hj
  have pb : Base n p := (show Base n y from ky.base he vb)
  have p6 : p.reg 6=2 := Nat.mod_eq_of_lt (by omega)
  have left : loaded (p.atPC 0) 100 A := by
    have h : 100+2*A.length ≤ e := by unfold e;rw [a.length]
    exact preserve_loaded le_rfl h (by
      intro j hj he
      exact (kp _ (by omega)).trans ((ky j he (by omega) (by omega) (by omega)).trans
        (kv j (by omega)))) lu
  have right : loaded (p.atPC 0) e B := by
    exact preserve_loaded he (le_refl _) (by intro j hj _; exact kp _ (by omega)) ly
  have tl := total_tie p 100 left
  have tr := total_tie p e right
  have lt := loaded_read (perturbX X ε) (perturbY Y ε) (p.atPC 0) 100 A left
  have rt := loaded_read (perturbX X ε) (perturbY Y ε) (p.atPC 0) e B right
  rw [a.length] at tl lt
  rw [b.length] at tr rt
  have p5 : p.reg 5=total A := (kp _ (by decide)).trans
    ((ky 5 (by omega) (by decide) (by decide) (by decide)).trans v5)
  let tail := dropTape (dropTape (dropTape w 1) (1+work r)) 1
  obtain ⟨z,ez,m,k,res⟩ := check_run P X Y tail p _ _ pb p6 large pert
    (by rw [args_length];exact hl) (by rw [args_length];exact hr)
    (tl.trans p5.symm) (tr.trans (Eq.symm (show p.reg 4 = total B from y4)))
  refine ⟨z,.seq eu (.seq (.prim (.bin 5 .add 4 9))
    (.seq ey (.seq (.prim (.const 6 2)) ez))),m.trans (ym.trans um),?_,?_⟩
  · intro j hj h
    rw [k j (by omega),kp j (by omega),ky j (by omega) (by omega) (by omega) (by omega),
      kv j (by omega),ku j hj (by omega) (by omega) (by omega)]
  · rw [res,lt,rt]

end XYSort.RAM.Paths
end

-- Solutions.DigitTerms
section
namespace XYSort.RAM.Paths
open GapQueries
variable {n m B a t : ℕ} {s : Data} {U V : Fin m → Cell n}
  {addr : Fin m → ℕ} {rep : ℕ → Fin m → Fin m}
theorem table.append {l r : List Term} {A D : List (Cell n)}
    (h : table B s l A) (g : table B s r D) : table B s (l++r) (A++D) := by
  induction l generalizing A with
  | nil => cases A <;> first | contradiction | exact g
  | cons x xs ih =>
    cases A with
    | nil => contradiction
    | cons c cs =>
      rw [table] at h
      rw [List.cons_append,List.cons_append,table]
      exact ⟨h.1,ih h.2⟩

def Enc (B : ℕ) (s : Data) (c : Code) (e : Expr n) :=
  table B s c.pos e.pos ∧ table B s c.neg e.neg

theorem Enc.sub {x y : Code} {u v : Expr n} (h : Enc B s x u) (g : Enc B s y v) :
    Enc B s (x.sub y) (sub u v) := ⟨h.1.append g.2,h.2.append g.1⟩

theorem Enc.add {x y : Code} {u v : Expr n} (h : Enc B s x u) (g : Enc B s y v) :
    Enc B s (x.add y) (add u v) := ⟨h.1.append g.1,h.2.append g.2⟩

structure Stored (B : ℕ) (s : Data) (U V : Fin m → Cell n) (addr : Fin m → ℕ)
    (rep : ℕ → Fin m → Fin m) (t : ℕ) : Prop where
  room : ∀ i, addr i+1+t < B
  size : n^2 ≤ B
  first : ∀ i, s.mem (addr i) = (indexCell n (U i)).val
  second : ∀ i, s.mem (addr i+1) = (indexCell n (V i)).val
  link : ∀ j < t, ∀ i, s.mem (addr i+(2+j))=addr (rep j i)

def Trail (B : ℕ) (s : Data) (r : Fin 3) (l : List ℕ) (a : ℕ) :=
  s.reg (10+r.val) < B ∧ ∀ p v, Path B s.mem a p v →
    Path B s.mem (s.reg (10+r.val)) (l++p) v

theorem Stored.start (h : Stored B s U V addr rep t) (r : Fin 3) (i : Fin m)
    (e : s.reg (10+r.val)=addr i) : Trail B s r [] (addr i) := by
  unfold Trail
  rw [e]
  exact ⟨by have := h.room i;omega,fun _ _ f => f⟩

theorem compile (h : Stored B s U V addr rep t) (r : Fin 3)
    (k : ℕ) (hk : k ≤ t) (i : Fin m) (l : List ℕ) (trail : Trail B s r l (addr i)) :
    Enc B s (terms r k l) (residualExpr U V rep k i) := by
  induction k generalizing l i with
  | zero =>
    have room := h.room i
    refine ⟨⟨⟨trail.1,trail.2 [0] _ (.cons (by omega) ?_)⟩,trivial⟩,
      ⟨⟨trail.1,trail.2 [1] _ (.cons (by omega) ?_)⟩,trivial⟩⟩
    · rw [Nat.add_zero,h.first]
      exact .nil ((indexCell n (U i)).isLt.trans_le h.size)
    · rw [h.second]
      exact .nil ((indexCell n (V i)).isLt.trans_le h.size)
  | succ j ih =>
    rw [terms,residualExpr]
    apply (ih (by omega) i l trail).sub
    apply ih (by omega)
    refine ⟨trail.1,?_⟩
    intro p v hv
    rw [List.append_assoc]
    apply trail.2
    have room := h.room i
    apply Path.cons (by omega)
    rw [h.link j hk i]
    exact hv

theorem compile_test (h : Stored B s U V addr rep t)
    (i l u : Fin m) (r10 : s.reg 10=addr i) (r11 : s.reg 11=addr l) (r12 : s.reg 12=addr u) :
    Enc B s (digitCode t) (test U V rep t i l u) := by
  have x := compile h 0 t le_rfl i [] (h.start 0 i r10)
  have y := compile h 1 t le_rfl l [] (h.start 1 l r11)
  have z := compile h 2 t le_rfl u [] (h.start 2 u r12)
  exact (x.add x).sub (y.add z)

end XYSort.RAM.Paths
end

-- Solutions.DigitQuery
section
namespace XYSort.RAM.Paths
open GapQueries MS Endpt
variable {n m t : ℕ} {s : Data} {U V : Fin m → Cell n} {ε : ℝ}
  {addr : Fin m → ℕ} {rep : ℕ → Fin m → Fin m}
theorem midpoint_flags (t : ℕ) : ClockSafe (midpoint t) ∧ ClockDeterministic (midpoint t) :=
  compare_flags _ _

theorem arity_bound {k t : ℕ} (ht : t < k) : 2 * (4*2^t) ≤ 2^(k+2) := by
  rw [show 2*(4*2^t)=2^(t+3) by rw [pow_add];ring]
  exact Nat.pow_le_pow_right (by decide) (by omega)

variable (P : Program) (X Y : Fin n → ℝ)
theorem midpoint_run (tape : ℕ → Fin (radix P n)) (s : Data)
    (base : Base n s) (hn : 3 ≤ n) (cap : queryArity*n^2 < radix P n)
    (pert : Perturbation X Y queryArity ε)
    (ht : t < digitRounds) (h : Stored (radix P n) s U V addr rep t)
    (i l u : Fin m) (r10 : s.reg 10=addr i) (r11 : s.reg 11=addr l) (r12 : s.reg 12=addr u) :
    let R := residual (gapsAt U V (perturbX X ε) (perturbY Y ε)) rep t
    ∃ z, Exec P X Y tape (midpoint t) s (time (digitCode t).neg (digitCode t).pos) z ∧
      z.mem=s.mem ∧ (∀ j, j<100 → (j<2 ∨ 7<j) → z.reg j=s.reg j) ∧
      (z.reg 7=0 ↔ R l + R u < R i + R i) := by
  intro R
  have f := compile_test h i l u r10 r11 r12
  have lens := test_length U V rep t i l u
  have small : 2 * (4*2^t) ≤ queryArity :=
    (arity_bound ht).trans (Nat.le_add_left _ 4)
  obtain ⟨z,ez,mem,keep,key⟩ := compare_run P X Y tape s base f.2 f.1 hn cap pert
    (by rw [← f.2.length,lens.2];exact small) (by rw [← f.1.length,lens.1];exact small)
  refine ⟨z,ez,mem,keep,?_⟩
  have he := test_eval U V rep (perturbX X ε) (perturbY Y ε) t i l u
  unfold diffXY at he
  rw [key,← sub_pos,he,sub_pos]

theorem within_run (tape : ℕ → Fin (radix P n)) (s : Data)
    (base : Base n s) (hn : 3 ≤ n) (cap : queryArity*n^2 < radix P n)
    (pert : Perturbation X Y queryArity ε)
    (h : Stored (radix P n) s U V addr rep t)
    (i l : Fin m) (r10 : s.reg 10=addr i) (r11 : s.reg 11=addr l) :
    let δ := gapsAt U V (perturbX X ε) (perturbY Y ε)
    ∃ z, Exec P X Y tape within s (time doubleGap.pos doubleGap.neg) z ∧
      z.mem=s.mem ∧ (∀ j, j<100 → (j<2 ∨ 7<j) → z.reg j=s.reg j) ∧
      (z.reg 7=0 ↔ δ i < 2*δ l) := by
  intro δ
  have a := compile h 0 0 (Nat.zero_le _) i [] (h.start 0 i r10)
  have b := compile h 1 0 (Nat.zero_le _) l [] (h.start 1 l r11)
  have f := a.sub (b.add b)
  have six : 6 ≤ queryArity := by
    have := arity_bound (k:=digitRounds) (t:=0) (by decide)
    unfold queryArity
    omega
  obtain ⟨z,ez,mem,keep,key⟩ := compare_run P X Y tape s base f.1 f.2 hn cap pert six six
  refine ⟨z,ez,mem,keep,?_⟩
  rw [key,← sub_neg]
  change diffXY _ _ (sub _ (add _ _)) < 0 ↔ _
  rw [eval_sub,eval_add,residual_eval,residual_eval,residual,sub_neg,two_mul]

end XYSort.RAM.Paths
end

-- Solutions.LightMachine
section
namespace XYSort.RAM.Request
open MS Endpt
set_option exponentiation.threshold 1100
variable {n M : ℕ} {U : Program} {s z : Data} {tag : Fin M → Fin (matchingCount n)}
    {P Q : Fin M → IndexPair n}
def cost (n M : ℕ) := rootTime n + (denTime n + (logTime n + (14+sweepTime n M)))

theorem time_bound (hn : 32≤n) (hm : M≤sampleLength n) : cost n M ≤ 5000*n^2 := by
  have h := sweep_bound hn hm
  have h1 := hpar_le hn
  have h2 := level_le n
  have h3 := (ell_space hn).2
  have h4 : n ≤ n^2 := by rw [sq];exact Nat.le_mul_of_pos_right n (by omega)
  unfold cost rootTime denTime logTime
  omega

end XYSort.RAM.Request
end

-- Solutions.BinLayout
section
namespace XYSort.RAM.Bins
open Finset
variable {M m : ℕ} {e : Fin m → Fin M} {δ : Fin M → ℝ}
namespace Layout
variable (L : Layout e δ)
theorem first_idx (i : Fin m) (h : i.val=0) : L.idx i=0 := by
  by_contra! ne
  have := L.lt i
  obtain ⟨j,_,hj,_⟩ := L.first 0 (by omega)
  have h0 := (L.upto (L.idx i) j).mp ((L.idx_le i).trans (by omega))
  change L.idx i≤_ at h0
  omega

theorem terminal (i : Fin m) (h : i.val+1=m) : L.idx i+1=L.N := by
  have := L.lt i
  by_contra! ne
  obtain ⟨j,hj,_⟩ := L.first (L.idx i+1) (by omega)
  have := L.lt_next i
  omega

theorem terminal_lo : L.lo L.N=m := by
  have := L.bound L.N
  by_contra! h
  let i : Fin m := ⟨L.lo L.N,by omega⟩
  exact (L.lt i).not_ge ((L.upto _ i).mp le_rfl)

theorem increasing (i j : Fin m) (h : i≤j) : L.idx i≤L.idx j :=
  (L.upto _ j).mp ((L.idx_le _).trans h)

theorem step (i j : Fin m) (h : i.val+1=j.val) :
    L.idx i≤L.idx j ∧ L.idx j≤L.idx i+1 := by
  refine ⟨L.increasing i j (by omega),?_⟩
  have x := L.idx_le j
  by_contra! more
  obtain ⟨u,hu,bu,_⟩ := L.first (L.idx i+1) (more.trans (L.lt j))
  have lt := L.lt_next i
  have le := L.increasing j u (by omega)
  change L.idx j≤L.bin (e u) at le
  omega

theorem change_at (i j : Fin m) (h : i.val+1=j.val) :
    L.idx j=L.idx i+1 ↔ j.val=L.lo (L.idx j) := by
  obtain ⟨low,high⟩ := L.step i j h
  have y := L.idx_le j
  have x := L.idx_le i
  have z := L.lt_next i
  constructor
  · intro eq; rw [eq] at y ⊢;omega
  · intro eq
    by_contra! ne
    have same : L.idx j=L.idx i := by omega
    rw [same] at eq;omega

theorem test (i j : Fin m) (h : i.val+1=j.val) :
    δ (e j)<2*L.μ (L.idx i) ↔ L.idx j=L.idx i := by
  constructor
  · intro lt
    obtain ⟨low,high⟩ := L.step i j h
    by_contra! ne
    have eq : L.idx j=L.idx i+1 := by omega
    have b : L.μ (L.idx j)≤δ (e j) := (L.lower _ ⟨_,listed_mem e j,le_rfl⟩).2
    rw [eq] at b
    exact lt.not_ge ((L.double _ (eq ▸ L.lt j)).trans b)
  · intro eq
    rw [←eq];exact L.upper _ (listed_mem e j)

theorem prefix_zero (t : Fin M) (h : ¬∃ j ∈ listed e, j≤t) :
    L.bin t=0 := by
  by_cases le : L.N=0
  · exact L.empty le t
  obtain ⟨i,_,bi,_⟩ := L.first 0 (by omega)
  have lt : t<e i := lt_of_not_ge fun ge => h ⟨_,listed_mem e i,ge⟩
  exact Nat.eq_zero_of_le_zero ((L.mono lt.le).trans_eq bi)

end Layout
end XYSort.RAM.Bins
end

-- Solutions.BinState
section
namespace XYSort.RAM.Bins
open MS GapQueries
variable {M n m : ℕ} {e : Fin m → Fin M} {δ : Fin M → ℝ}
    {P : Program} {s z : Data} {U V : Fin M → Cell n}
def Records (s : Data) (U V : Fin M → Cell n) (e : Fin m → Fin M) :=
  ∀ i, s.mem (219*n^5+i.val)=record n i.val ∧
    s.mem (record n i.val)=(indexCell n (U (e i))).val ∧
    s.mem (record n i.val+1)=(indexCell n (V (e i))).val

structure Output (s : Data) (U V : Fin M → Cell n) (e : Fin m → Fin M) (L : Layout e δ) : Prop where
  records : Records s U V e
  index : IndexAt s n L
  all : ∀ t, s.mem (223*n^5+t.val)=L.bin t

structure Space (P : Program) (n M m : ℕ) : Prop where
  hn : 5000≤n
  rows : M≤n^2
  len : m≤M
  small : n≤n^2
  third : 30*n^2≤n^3
  fifth : 5000*n^3≤n^5
  room : 224*n^5<radix P n

theorem space_of (hf : 70≤P.factor) (hn : 5000≤n) (hm : M≤n^2) (h : m≤M) :
    Space P n M m := by
  have a : 30*n^2≤n^3 := by rw [pow_succ' n 2]; exact Nat.mul_le_mul_right _ (by omega)
  have b : 5000*n^3≤n^5 := by
    rw [show n^5=n^2*n^3 by ring]
    exact Nat.mul_le_mul_right _ (hn.trans (by rw [sq];exact Nat.le_mul_of_pos_left _ (by omega)))
  have c : 224*n^5 ≤ n^6 := by rw [pow_succ' n 5];exact Nat.mul_le_mul_right _ (by omega)
  exact ⟨hn,hm,h,by rw [sq];exact Nat.le_mul_of_pos_right _ (by omega),
    a,b,c.trans_lt (radix_power_lt P n (by omega))⟩

theorem record_range (sp : Space P n M m) (i : Fin m) :
    214*n^5≤record n i.val ∧ record n i.val+1<215*n^5 := by
  have st := Nat.mul_le_mul_right i.val (show stride≤5000 by decide)
  obtain ⟨_,_,_,_,_,_,_⟩ := sp
  unfold record
  omega

theorem record_inj {i j : ℕ} (eq : record n i=record n j) : i=j :=
  Nat.eq_of_mul_eq_mul_left (show 0<stride by unfold stride;omega) (Nat.add_left_cancel eq)

theorem record_skip (i j : ℕ) : record n i+1≠record n j := by
  unfold record stride digitRounds
  omega

theorem Records.readable (r : Records s U V e) (sp : Space P n M m) :
    Paths.Stored (radix P n) s (U ∘ e) (V ∘ e) (fun i => record n i.val) (fun _ i => i) 0 := by
  have room := sp.room
  have f := sp.fifth
  have t := sp.third
  exact ⟨fun i => by have := record_range sp i;omega,by omega,
    fun i => (r i).2.1,fun i => (r i).2.2,fun _ h => False.elim (by omega)⟩

theorem Records.move (r : Records s U V e) (sp : Space P n M m)
    (mem : ∀ j<220*n^5, z.mem j=s.mem j) : Records z U V e := by
  have a := sp.fifth
  have b := sp.third
  have c := sp.rows
  have d := sp.len
  intro i
  have := record_range sp i
  rw [mem _ (by omega),mem _ (by omega),mem _ (by omega)]
  exact r i

def Keep (s z : Data) :=
  ∀ j, j<2 ∨ j=9 ∨ 12≤j ∧ j≤24 ∨ 32≤j ∧ j<100 ∧ j≠36 → z.reg j=s.reg j

def Stable (s z : Data) :=
  ∀ j, j<2 ∨ j=9 ∨ 32≤j ∧ j<100 ∧ j≠36 → z.reg j=s.reg j

theorem Keep.trans {a : Data} (h : Keep s a) (g : Keep a z) : Keep s z :=
  fun j hj => (g j hj).trans (h j hj)

theorem Keep.stable (h : Keep s z) : Stable s z := fun j hj => h j (by omega)

theorem Stable.trans {a : Data} (h : Stable s a) (g : Stable a z) : Stable s z :=
  fun j hj => (g j hj).trans (h j hj)

structure Regs (n M m : ℕ) (s : Data) : Prop where
  base : Base n s
  dest : s.reg 12=1+2*n^2
  cells : s.reg 13=1+4*n^2
  src : s.reg 14=n^3
  recs : s.reg 15=214*n^5
  step : s.reg 16=stride
  inv : s.reg 17=217*n^5
  times : s.reg 18=218*n^5
  ptr : s.reg 19=219*n^5
  bins : s.reg 20=220*n^5
  start : s.reg 21=221*n^5
  stop : s.reg 22=222*n^5
  all : s.reg 23=223*n^5
  rows : s.reg 34=M
  len : s.reg 35=m

theorem Regs.move (r : Regs n M m s)
    (h : ∀ j, j<2 ∨ j=9 ∨ 12≤j ∧ j≤23 ∨ j=34 ∨ j=35 → z.reg j=s.reg j) :
    Regs n M m z := by
  obtain ⟨⟨a,b,c⟩,d,e,f,g,i,j,k,l,o,p,q,r,x,y⟩ := r
  constructor
  · exact ⟨(h _ (by decide)).trans a,(h _ (by decide)).trans b,(h _ (by decide)).trans c⟩
  all_goals rw [h _ (by decide)];assumption

theorem Regs.keep (r : Regs n M m s) (k : Keep s z) : Regs n M m z :=
  r.move fun j hj => k _ (by omega)

theorem Regs.bump (r : Regs n M m s) (B i : ℕ) : Regs n M m (s.write B 24 i) :=
  r.move (by intro j hj; simp [Data.write,show j≠24 by omega])

theorem Stable.bump (k : Stable s z) (B i : ℕ) : Stable s (z.write B 24 i) := by
  intro j hj
  simp only [Data.write,show j≠24 by omega,if_false]
  exact k _ hj

end XYSort.RAM.Bins
end

-- Solutions.BinList
section
namespace XYSort.RAM.Bins
open MS Finset
variable {M n m k : ℕ} {P : Program} {s z : Data} {A G J : Finset (Fin M)}
def rank (A : Finset (Fin M)) (k : ℕ) := (A.filter fun t => t.val<k).card

theorem rank_step (A : Finset (Fin M)) (t : Fin M) :
    rank A (t.val+1) = if t∈A then rank A t.val+1 else rank A t.val := by
  unfold rank
  split
  next ht =>
    have eq : A.filter (fun i => i.val<t.val+1) = insert t (A.filter fun i => i.val<t.val) := by
      ext i
      simp only [mem_filter,mem_insert]
      by_cases h : i=t
      · subst i; simp [ht]
      · simp only [h,false_or];constructor <;> rintro ⟨a,b⟩ <;> exact ⟨a,by omega⟩
    rw [eq,card_insert_of_notMem (by simp)]
  next ht =>
    congr 1
    ext i
    simp only [mem_filter]
    by_cases h : i=t
    · subst i;simp [ht]
    · constructor <;> rintro ⟨a,b⟩ <;> exact ⟨a,by omega⟩

theorem rank_none (A : Finset (Fin M)) : rank A 0=0 := by simp [rank]

theorem rank_all (A : Finset (Fin M)) : rank A M=A.card := by
  unfold rank
  rw [filter_true_of_mem (fun t _ => t.isLt)]

theorem rank_le (A : Finset (Fin M)) (k : ℕ) : rank A k≤M :=
  (card_filter_le _ _).trans ((card_le_univ A).trans_eq (Fintype.card_fin _))

theorem rank_strict {i j : Fin M} (hi : i∈A) (lt : i<j) : rank A i.val<rank A j.val := by
  have le : rank A (i.val+1)≤rank A j.val :=
    card_le_card (fun u hu => mem_filter.mpr
      ⟨(mem_filter.mp hu).1,lt_of_lt_of_le (mem_filter.mp hu).2 lt⟩)
  rw [rank_step,if_pos hi] at le
  exact le

theorem rank_index (A : Finset (Fin M)) (i : Fin A.card) :
    rank A (A.orderEmbOfFin rfl i).val = i.val := by
  let e := A.orderEmbOfFin rfl
  have eq : A.filter (fun j => j.val<(e i).val) = (Iio i).image e := by
    ext j
    rw [mem_filter,mem_image]
    constructor
    · rintro ⟨hj,lt⟩
      have h : j ∈ Set.range e := by unfold e; rwa [range_orderEmbOfFin]
      obtain ⟨k,rfl⟩ := h
      exact ⟨k,mem_Iio.mpr (e.lt_iff_lt.mp lt),rfl⟩
    · rintro ⟨k,hk,rfl⟩
      exact ⟨A.orderEmbOfFin_mem rfl k,e.lt_iff_lt.mpr (mem_Iio.mp hk)⟩
  unfold rank
  rw [eq,card_image_of_injective _ e.injective,Fin.card_Iio]

def Compacted (n : ℕ) (s : Data) (A : Finset (Fin M)) (k : ℕ) :=
  s.reg 35=rank A k ∧
  ∀ t : Fin M, t.val<k →
    s.mem (217*n^5+t.val)=(if t∈A then 1+rank A t.val else 0) ∧
    (t∈A → s.mem (218*n^5+rank A t.val)=t.val)

def Ptr (n : ℕ) (s : Data) := Base n s ∧ s.reg 13=28*n^5 ∧ s.reg 14=216*n^5 ∧
    s.reg 15=217*n^5 ∧ s.reg 16=218*n^5

def ListStable (s z : Data) := ∀ j, j<2 ∨ j=9 ∨ 32≤j ∧ j≠35 → z.reg j=s.reg j

variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
theorem init_list (sp : Space P n M m) :
    Base n s → ∃ z, Exec P X Y tape (straight listSetup) s 11 z ∧ ListStable s z ∧ z.mem=s.mem ∧
      Ptr n z ∧ z.reg 24=1 ∧ z.reg 35=0 := by
  intro base
  obtain ⟨hn,_,_,_,_,_,rad⟩ := sp
  have n4 := Nat.pow_le_pow_right (show 0<n by omega) (by decide : 4≤5)
  have b2 : n^2<radix P n := by omega
  have b4 : n^4<radix P n := by omega
  have b5 : n^5<radix P n := by omega
  have p : 28<radix P n := by omega
  have q : 216<radix P n := by omega
  have g : 28*n^5<radix P n := by omega
  have l : 216*n^5<radix P n := by omega
  have o : 217*n^5<radix P n := by omega
  have h : 218*n^5<radix P n := by omega
  refine ⟨_,straight_exec P X Y listSetup tape s,?_,rfl,
    ⟨base,?_,?_,?_,?_⟩,Nat.mod_eq_of_lt (by omega),Nat.zero_mod _⟩
  · intro j hj
    simp only [listSetup,calculate,Prim.eval,Data.write,show j≠2 by omega,show j≠13 by omega,
      show j≠14 by omega,show j≠15 by omega,show j≠16 by omega,show j≠24 by omega,
      show j≠35 by omega,if_false]
  all_goals
    simp (config := {decide := true}) only [listSetup,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,base.1,←sq,show (n^2)^2=n^4 by ring,show n^4*n=n^5 by ring,
      show 216*n^5+n^5=217*n^5 by omega,show 217*n^5+n^5=218*n^5 by omega,
      Nat.mod_eq_of_lt b2,Nat.mod_eq_of_lt b4,Nat.mod_eq_of_lt b5,Nat.mod_eq_of_lt p,
      Nat.mod_eq_of_lt q,Nat.mod_eq_of_lt g,Nat.mod_eq_of_lt l,Nat.mod_eq_of_lt o,Nat.mod_eq_of_lt h]

end XYSort.RAM.Bins
end

-- Solutions.CutTally
section
namespace XYSort.RAM.Cut
open MS Finset
variable {n M N R : ℕ} {s a : Data} {W : ℕ → ℕ} {good : Finset (Fin M)} {bin : Fin M → ℕ}
structure RowInput (n N R : ℕ) (good : Finset (Fin M)) (bin : Fin M → ℕ) (s : Data) : Prop where
  status : ∀ i : Fin M, s.mem (12*n^5+i.val)=0 ↔ i∈good
  fits : ∀ i : Fin M, s.mem (12*n^5+i.val)<R
  bound : ∀ i ∈ good, bin i<N
  bins : ∀ i ∈ good, s.mem (223*n^5+i.val)=bin i

theorem RowInput.move {z : Data} (h : RowInput n N R good bin s)
    (sp : Size n M N R) (eq : ∀ k<230*n^5, z.mem k=s.mem k) : RowInput n N R good bin z := by
  have := sp.mid;have := sp.hm
  refine ⟨fun i => ?_,fun i => ?_,h.bound,fun i hi => ?_⟩
  · rw [eq _ (by omega),h.status]
  · rw [eq _ (by omega)];exact h.fits _
  · rw [eq _ (by omega),h.bins _ hi]

variable (A : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix A n))
set_option maxHeartbeats 1100000 in
theorem row_run (sp : Size n M N (radix A n)) (input : RowInput n N (radix A n) good bin s)
    (tab : Tables s n N W) (r : Regs n M N a) (i : Fin M) (idx : a.reg 2=1+i.val)
    (h : Tally s n N W good bin i.val a.mem) :
    ∃ k ≤ 21*J n+9, ∃ z, Exec A X Y tape row a k z ∧ Stable a z 21 ∧ z.reg 2=1+i.val ∧
      Tally s n N W good bin (i.val+1) z.mem := by
  have space : 236*n^5+n^2<radix A n := by obtain ⟨_,_,_,_,_,_,_,_,_,_,_⟩ := sp;omega
  have hi := i.isLt.trans_le sp.hm
  have mid := sp.mid
  have f1 : i.val < radix A n := by omega
  have f2 : 12*n^5+i.val<radix A n := by omega
  have status := h.frame (12*n^5+i.val) (Or.inl (by omega))
  let v := calculate A X Y tape a rowHead
  have ev : Exec A X Y tape (straight rowHead) a 3 v := straight_exec A X Y _ tape _
  have sv : Stable a v 21 := by
    intro j hj
    simp only [v,rowHead,calculate,Prim.eval,Data.write,show j≠3 by omega,show j≠4 by omega,if_false]
  have rv : v.reg 3=i.val ∧ v.reg 4=s.mem (12*n^5+i.val) := by
    simp (config:={decide:=true}) only [v,rowHead,calculate,Prim.eval,Data.write,Op.eval,if_true,
      if_false,idx,r.base.2.1,r.good,dec f1,Nat.mod_eq_of_lt f2,status,Nat.mod_eq_of_lt (input.fits i),and_self]
  have vz : v.reg 9=0 := r.base.2.2
  by_cases ok : i∈good
  · have gt := (input.status i).mpr ok
    have bound := (input.bound i ok).trans_le sp.hb
    have f3 : 223*n^5+i.val<radix A n := by omega
    have f4 : bin i<radix A n := by omega
    let t := dropTape (dropTape tape 3) 1
    let u := calculate A X Y t v binFetch
    have eu : Exec A X Y t (straight binFetch) v 2 u := straight_exec A X Y _ t _
    have su : Stable a u 21 := by
      intro j hj
      simp only [u,binFetch,calculate,Prim.eval,Data.write,show j≠5 by omega,if_false]
      exact sv j hj
    have u3 : u.reg 3=i.val := rv.1
    have u5 : u.reg 5=bin i := by
      have mem : v.mem (223*n^5+i.val)=bin i :=
        (h.frame _ (Or.inl (by omega))).trans (input.bins i ok)
      have addr := (sv 28 (by decide)).trans r.bins
      simp (config:={decide:=true}) only [u,binFetch,calculate,Prim.eval,Data.write,Op.eval,if_true,
        rv.1,addr,Nat.mod_eq_of_lt f3,mem,Nat.mod_eq_of_lt f4]
    have hu : Tally s n N W good bin i.val u.mem := h
    have lim := sp.hb
    have table : Tables u n N W := ⟨fun j hj => (hu.frame _ (Or.inl (by omega))).trans (tab.forward j hj),
      fun j hj => (hu.frame _ (Or.inl (by omega))).trans (tab.backward j hj),tab.fits⟩
    obtain ⟨k,hk,z,ez,win⟩ := window_run A X Y (dropTape t 2) sp (r.move su) table i.isLt
      (input.bound i ok) u3 u5 (fun q hq => (hu.counts q hq).trans_le (before_le _ _))
      (fun q hq => by rw [hu.flags q hq,if_neg (by omega)])
    exact ⟨3+(1+(2+k)),by omega,z,.seq ev (.ifTrue (by omega) (.seq eu ez)),
      fun j hj => (win.keep j (by omega)).trans (su _ hj),(win.keep 2 (by decide)).trans idx,
      hu.add sp ok win⟩
  · have ne := mt (input.status i).mp ok
    exact ⟨5,by omega,v,.seq ev (.ifFalse (by omega) .skip),sv,idx,h.skip ok rfl⟩

theorem tally_run (sp : Size n M N (radix A n)) (input : RowInput n N (radix A n) good bin s)
    (tab : Tables s n N W) (r : Regs n M N s)
    (fresh : ∀ j, 233*n^5≤j → j<236*n^5 → s.mem j=0) :
    ∃ k ≤ (21*J n+12)*M+3, ∃ z, Exec A X Y tape tally s k z ∧ Stable s z 21 ∧
      Frame s z (233*n^5) (3*n^5) ∧ Histogram z n N W good bin := by
  have space : 1+M<radix A n := by obtain ⟨_,_,_,_,_,_,_,_,_,_,_⟩ := sp;omega
  obtain ⟨k,hk,z,ez,sz,h⟩ := each_run A X Y tape row (21*J n+9) r r.rows (by decide) space
    (Tally s n N W good bin) (Tally.initial sp fresh)
    (fun j hj a w ra idx old => row_run A X Y w sp input tab ra ⟨j,hj⟩ idx old)
  refine ⟨k,hk,z,ez,sz,fun j hj => h.frame _ (by omega),fun q hq =>
    ⟨(h.counts q hq).trans (before_full _),fun t => ?_⟩⟩
  rw [h.flags q hq]
  simp only [t.isLt,true_and]

end XYSort.RAM.Cut
end

-- Solutions.CutMinimum
section
namespace XYSort.RAM.Cut
open MS Finset
variable {n M N : ℕ} {s z : Data} {W : ℕ → ℕ} {good : Finset (Fin M)} {bin : Fin M → ℕ}
  {F : ℕ → ℕ}
def Best (F : ℕ → ℕ) (H i : ℕ) (s : Data) :=
  s.reg 20<H ∧ s.reg 21=F (s.reg 20) ∧ (∀ r < i, s.reg 21≤F r) ∧ s.reg 20=picked F i

def Saved (s z : Data) := ∀ j, (j<2 ∨ j=9 ∨ 31<j) → j≠39 → z.reg j=s.reg j

theorem optimal_of_min {r : ℕ} (hr : r<Hpar n)
    (h : ∀ q<Hpar n, (loss n N W good bin r).card≤(loss n N W good bin q).card) :
    Optimal n N W good bin r := by
  refine ⟨hr,h,(Nat.le_div_iff_mul_le (by omega)).mpr ?_⟩
  calc
    (loss n N W good bin r).card * Hpar n =
      ∑ _ ∈ range (Hpar n), (loss n N W good bin r).card := by simp [mul_comm]
    _ ≤ ∑ q ∈ range (Hpar n), (loss n N W good bin q).card :=
      sum_le_sum (fun q hq => h q (mem_range.mp hq))
    _ ≤ _ := total_discarded good bin (allowedCuts N W) _ _

variable (A : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix A n))
theorem min_step (sp : Size n M N (radix A n)) (r : Regs n M N s)
    (read : ∀ q<Hpar n, s.mem (hist n q)=F q) (fit : ∀ q<Hpar n, F q≤M)
    {i : ℕ} (hi : i<Hpar n) (idx : s.reg 2=1+i) (h : Best F (Hpar n) i s) :
    ∃ k ≤ 6, ∃ z, Exec A X Y tape minOp s k z ∧ Stable s z 21 ∧ z.mem=s.mem ∧ z.reg 2=1+i ∧
      Best F (Hpar n) (i+1) z := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_⟩ := sp
  have fi : i<radix A n := by omega
  have fh : 233*n^5+i<radix A n := by omega
  have fx : F i<radix A n := (fit i hi).trans_lt (by omega)
  let v := calculate A X Y tape s minLoad
  have ev : Exec A X Y tape (straight minLoad) s 3 v := straight_exec A X Y minLoad tape s
  have sv : Stable s v 21 := by
    intro j hj
    simp only [v,minLoad,calculate,Prim.eval,Data.write,show j≠3 by omega,show j≠4 by omega,if_false]
  have ref := read i hi
  unfold hist at ref
  have hv : v.reg 3=i ∧ v.reg 4=F i := by
    simp (config:={decide:=true}) only [v,minLoad,calculate,Prim.eval,Data.write,Op.eval,if_true,if_false,
      idx,r.base.2.1,r.hist,dec fi,Nat.mod_eq_of_lt fh,ref,Nat.mod_eq_of_lt fx,and_self]
  have v9 : v.reg 9=0 := r.base.2.2
  have v21 : v.reg 21=s.reg 21 := rfl
  by_cases yes : F i ≤ s.reg 21
  · let z := calculate A X Y (dropTape (dropTape tape 3) 1) v minUpdate
    have upd : z.reg 20=i ∧ z.reg 21=F i := by
      simp (config:={decide:=true}) only [z,minUpdate,calculate,Prim.eval,Data.write,Op.eval,if_true,if_false,
        v9,hv.1,hv.2,add_zero,Nat.mod_eq_of_lt fi,Nat.mod_eq_of_lt fx,and_self]
    refine ⟨6,by decide,z,.seq ev (.ifTrue (by omega) (straight_exec A X Y minUpdate _ v)),?_,rfl,idx,?_⟩
    · intro j hj
      simp only [z,minUpdate,calculate,Prim.eval,Data.write,show j≠20 by omega,show j≠21 by omega,if_false]
      exact sv j hj
    unfold Best
    rw [upd.1,upd.2]
    have eq : F i≤F (picked F i) := by rw [←h.2.2.2,←h.2.1];exact yes
    refine ⟨hi,rfl,fun q hq => ?_,by rw [picked,if_pos eq]⟩
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hq) with lt|eq
    · exact yes.trans (h.2.2.1 q lt)
    · rw [eq]
  · have eq : ¬F i≤F (picked F i) := by rw [←h.2.2.2,←h.2.1];exact yes
    refine ⟨5,by decide,v,.seq ev (.ifFalse (by omega) .skip),sv,rfl,idx,h.1,h.2.1,(fun q hq => ?_),by rw [picked,if_neg eq]; exact h.2.2.2⟩
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hq) with lt|eq
    · exact h.2.2.1 q lt
    · rw [eq,v21];omega

set_option maxHeartbeats 850000 in
theorem minimum_run (sp : Size n M N (radix A n)) (r : Regs n M N s)
    (data : Histogram s n N W good bin) :
    ∃ k ≤ 9*Hpar n+6, ∃ z, Exec A X Y tape minimum s k z ∧ Saved s z ∧ z.mem=s.mem ∧
      Optimal n N W good bin (z.reg 39) ∧ z.reg 39=period n N W good bin := by
  let F := fun q => (loss n N W good bin q).card
  have fit (q : ℕ) (_ : q<Hpar n) : F q≤M :=
    (card_le_univ _).trans_eq (Fintype.card_fin _)
  have space : 1+Hpar n+M<radix A n := by obtain ⟨_,_,_,_,_,_,_,_,_,_,_⟩ := sp;omega
  let I (i : ℕ) (z : Data) := Stable s z 21 ∧ z.mem=s.mem ∧ Best F (Hpar n) i z
  let v := calculate A X Y tape s minInit
  have init : I 0 v := by
    have e : v.reg 20=0 ∧ v.reg 21=F 0 := by
      have h : s.mem (233*n^5)=F 0 := (data 0 sp.pos).1
      simp (config:={decide:=true}) only [v,minInit,calculate,Prim.eval,Data.write,if_true,if_false,
        r.hist,h,Nat.zero_mod,Nat.mod_eq_of_lt ((fit 0 sp.pos).trans_lt (show M<radix A n by omega)),and_self]
    refine ⟨?_,rfl,by rw [e.1];exact sp.pos,by rw [e.1,e.2],(fun _ h => False.elim (by omega)),e.1⟩
    intro j hj
    simp only [v,minInit,calculate,Prim.eval,Data.write,show j≠2 by omega,show j≠20 by omega,
      show j≠21 by omega,if_false]
  have body (i) (hi : i<Hpar n) (a : Data) (w : ℕ → Fin (radix A n)) (idx : a.reg 2=1+i)
      (last : a.reg 37=1+Hpar n-1) (unit : a.reg 1=1) (inv : I i a) :
      ∃ k z, Exec A X Y w minOp a k z ∧ 0≤k ∧ k≤6 ∧ z.reg 2=1+i ∧ z.reg 37=1+Hpar n-1 ∧
        z.reg 1=1 ∧ I (i+1) (z.write (radix A n) 2 (1+i+1)) := by
    obtain ⟨k,hk,z,ez,sz,mz,zi,best⟩ := min_step A X Y w sp (r.move inv.1)
      (fun q hq => (congrFun inv.2.1 _).trans (data q hq).1) fit hi idx inv.2.2
    refine ⟨k,z,ez,Nat.zero_le _,hk,zi,(sz 37 (by decide)).trans last,
      (sz _ (by decide)).trans unit,?_,mz.trans inv.2.1,best⟩
    intro j hj
    simp only [Data.write,if_neg (show j≠2 by omega)]
    exact (sz _ hj).trans (inv.1 _ hj)
  have first : v.reg 2=1 := Nat.mod_eq_of_lt (by omega)
  obtain ⟨k,z,ez,_,hk,_,_,_,sz,mz,best⟩ :=
    exec_range_bounds (cur:=2) (last:=37) (one:=1) (base:=1) (m:=Hpar n)
      A X Y (dropTape tape 3) v minOp I (fun _ => 0) (fun _ => 6)
      (by decide) (by decide) (by omega) (by omega) first
      (by rw [init.1 _ (by decide),r.period];omega) r.base.2.1 init body
  rw [rangeCost_const] at hk
  let y := z.write (radix A n) 39 (z.reg 20+z.reg 9)
  have h39 : y.reg 39=z.reg 20 := by
    change (z.reg 20+z.reg 9)%radix A n=_
    rw [sz 9 (by decide),r.base.2.2,add_zero,Nat.mod_eq_of_lt (best.1.trans (by omega))]
  refine ⟨3+(k+1),by omega,y,.seq (straight_exec A X Y minInit tape s) (.seq ez (.prim _)),?_,mz,?_⟩
  · intro j hj ne
    exact (show y.reg j=z.reg j from if_neg ne).trans (sz _ (by omega))
  · rw [h39]
    exact ⟨optimal_of_min best.1 (fun q hq => best.2.1.symm.trans_le (best.2.2.1 _ hq)),best.2.2.2⟩

end XYSort.RAM.Cut
end

-- Solutions.CutWeight
section
namespace XYSort.RAM.Cut
open MS Finset Blocks
variable {n M N : ℕ} {s : Data} {P : Finset (Fin M)} {w : P → ℕ} {bin : Fin M → ℕ}
def partialW (bin : Fin M → ℕ) (w : P → ℕ) (i b : ℕ) :=
  ∑ j : Fin M, if j.val < i ∧ bin j=b then extendWeight w j else 0

theorem partialW_zero (bin : Fin M → ℕ) (w : P → ℕ) (b : ℕ) : partialW bin w 0 b=0 :=
  by simp [partialW]

theorem partialW_succ (bin : Fin M → ℕ) (w : P → ℕ) (i : Fin M) (b : ℕ) :
    partialW bin w (i.val+1) b = partialW bin w i.val b +
      if bin i=b then extendWeight w i else 0 := by
  have eq : (if bin i=b then extendWeight w i else 0) =
      ∑ j : Fin M, if i=j then (if bin i=b then extendWeight w i else 0) else 0 := by simp
  unfold partialW
  rw [eq,←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases h : i=j
  · subst j; simp
  · have : j.val≠i.val := fun e => h (Fin.ext e.symm)
    simp [h,show j.val < i.val+1 ↔ j.val < i.val by omega]

theorem partialW_eq (bin : Fin M → ℕ) (w : P → ℕ) (b : ℕ) :
    partialW bin w M b = W bin w b := by
  unfold W partialW binWeight
  rw [sum_filter]
  symm
  apply Eq.trans (sum_subset (subset_univ P) ?_)
  · apply sum_congr rfl
    intro i _
    simp [i.isLt]
  · intro i _ hi; simp [extendWeight,hi]

theorem partialW_le (bin : Fin M → ℕ) (w : P → ℕ) (i b : ℕ) :
    partialW bin w i b ≤ ∑ j, w j := by
  have full : (∑ j : Fin M, extendWeight w j) = ∑ j, w j := by
    rw [←sum_subset (subset_univ P) (fun j _ hj => by simp [extendWeight,hj]),←sum_coe_sort]
    apply sum_congr rfl
    intro j _;exact dif_pos j.property
  rw [←full]
  apply sum_le_sum
  intro _ _;split <;> omega

structure WeightInput (n N : ℕ) (bin : Fin M → ℕ) (w : P → ℕ) (s : Data) : Prop where
  bound : (∑ j, w j) ≤ n^60
  bins : ∀ i ∈ P, bin i<N
  word : ∀ i : Fin M, s.mem (229*n^5+i.val)=extendWeight w i
  time : ∀ i ∈ P, s.mem (223*n^5+i.val)=bin i

def WeightState (s : Data) (n N : ℕ) (bin : Fin M → ℕ) (w : P → ℕ) (i : ℕ) (mem : ℕ → ℕ) :=
  (∀ j, j<230*n^5 ∨ 230*n^5+N≤j → mem j=s.mem j) ∧
  ∀ b<N, mem (230*n^5+b)=partialW bin w i b

variable (A : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix A n))
set_option maxHeartbeats 990000 in
theorem weight_step (sp : Size n M N (radix A n)) (input : WeightInput n N bin w s)
    (i : Fin M) {a : Data} (r : Regs n M N a) (idx : a.reg 2=1+i.val)
    (old : WeightState s n N bin w i.val a.mem) :
    ∃ k ≤ 11, ∃ z, Exec A X Y tape weightOp a k z ∧ Stable a z 21 ∧ z.reg 2=1+i.val ∧
      WeightState s n N bin w (i.val+1) z.mem := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_⟩ := sp
  have hi := i.isLt
  have f1 : i.val<radix A n := by omega
  have f2 : 229*n^5+i.val<radix A n := by omega
  have ws : extendWeight w i ≤ n^60 := by
    by_cases h : i ∈ P
    · rw [extendWeight,dif_pos h]
      exact (single_le_sum (f:=w) (fun _ _ => Nat.zero_le _) (mem_univ ⟨i,h⟩)).trans input.bound
    · simp [extendWeight,h]
  have f3 : extendWeight w i < radix A n := by omega
  let v := calculate A X Y tape a weightHead
  have ev : Exec A X Y tape (straight weightHead) a 3 v := straight_exec A X Y _ tape _
  have sv : Stable a v 21 := by
    intro j hj
    simp only [v,weightHead,calculate,Prim.eval,Data.write,show j≠3 by omega,show j≠4 by omega,if_false]
  have hx : a.mem (229*n^5+i.val)=extendWeight w i :=
    (old.1 _ (Or.inl (by omega))).trans (input.word i)
  have hv : v.reg 3=i.val ∧ v.reg 4=extendWeight w i := by
    simp (config:={decide:=true}) only [v,weightHead,calculate,Prim.eval,Data.write,Op.eval,if_true,if_false,
      idx,r.base.2.1,r.ext,dec f1,Nat.mod_eq_of_lt f2,hx,Nat.mod_eq_of_lt f3,and_self]
  have vz : v.reg 9=0 := r.base.2.2
  by_cases fw : extendWeight w i=0
  · refine ⟨4,by decide,v,.seq ev (.ifTrue (by omega) .skip),sv,idx,old.1,?_⟩
    intro b hb
    rw [partialW_succ,fw,ite_self,add_zero];exact old.2 b hb
  have piv : i ∈ P := by by_contra h; simp [extendWeight,h] at fw
  have hb := input.bins i piv
  have h5 := (sv 28 (by decide)).trans r.bins
  have h6 := (sv 22 (by decide)).trans r.weights
  have hm : v.mem=a.mem := rfl
  have f4 : 223*n^5+i.val<radix A n := by omega
  have f5 : bin i<radix A n := by omega
  have f6 : 230*n^5+bin i<radix A n := by omega
  have sw := (partialW_le bin w i.val (bin i)).trans input.bound
  have f7 : partialW bin w i.val (bin i)<radix A n :=
    (partialW_le _ _ _ _).trans_lt (input.bound.trans_lt (by omega))
  have f8 : partialW bin w i.val (bin i)+extendWeight w i<radix A n := by omega
  have y := (old.1 (223*n^5+i.val) (Or.inl (by omega))).trans (input.time i piv)
  let z := calculate A X Y (dropTape (dropTape tape 3) 1) v weightHit
  have hz (j) : z.mem j = if j=230*n^5+bin i then
      partialW bin w i.val (bin i)+extendWeight w i else a.mem j := by
    simp (config:={decide:=true}) only [z,weightHit,calculate,Prim.eval,Data.write,Data.store,Op.eval,
      if_true,if_false,hv.1,hv.2,h5,h6,hm,Nat.mod_eq_of_lt f4,y,Nat.mod_eq_of_lt f5,
      Nat.mod_eq_of_lt f6,old.2 _ hb,Nat.mod_eq_of_lt f7,Nat.mod_eq_of_lt f8]
  refine ⟨11,by decide,z,.seq ev (.ifFalse (by omega) (straight_exec A X Y weightHit _ v)),
    ?_,idx,?_,?_⟩
  · intro j hj
    simp only [z,weightHit,calculate,Prim.eval,Data.write,Data.store,show j≠5 by omega,
      show j≠6 by omega,if_false]
    exact sv j hj
  · intro j hj;rw [hz,if_neg (by omega),old.1 _ hj]
  · intro b hb'
    rw [hz,partialW_succ]
    by_cases h : bin i=b
    · subst b;simp
    · rw [if_neg (by omega),if_neg h,add_zero,old.2 _ hb']

theorem aggregate_run (sp : Size n M N (radix A n)) (r : Regs n M N s)
    (input : WeightInput n N bin w s) (fresh : ∀ b<N, s.mem (230*n^5+b)=0) :
    ∃ t ≤ 14*M+3, ∃ z, Exec A X Y tape aggregate s t z ∧ Stable s z 21 ∧
      Frame s z (230*n^5) N ∧ ∀ b<N, z.mem (230*n^5+b)=W bin w b := by
  have space : 1+M<radix A n := by obtain ⟨_,_,_,_,_,_,_,_,_,_,_⟩ := sp;omega
  obtain ⟨t,ht,z,ez,sz,fz,arr⟩ := each_run A X Y tape weightOp 11 r r.rows (by decide) space
    (WeightState s n N bin w) ⟨fun _ _ => rfl,fun b hb => (fresh b hb).trans (partialW_zero _ _ _).symm⟩
    (fun i hi a t r idx => weight_step A X Y t sp input ⟨i,hi⟩ r idx)
  exact ⟨t,ht,z,ez,sz,fz,fun b hb => (arr b hb).trans (partialW_eq _ _ _)⟩

end XYSort.RAM.Cut
end

-- Solutions.CutMachine
section
namespace XYSort.RAM.Cut
open MS Finset Blocks
variable {n M N : ℕ} {s : Data} {P good : Finset (Fin M)} {w : P → ℕ}
  {bin : Fin M → ℕ} {V : ℕ → ℕ}
variable (A : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix A n))
theorem counters_run (sp : Size n M N (radix A n)) (r : Regs n M N s)
    (total : (∑ i ∈ range N, V i) ≤ n^60) (weights : ∀ i<N, s.mem (230*n^5+i)=V i)
    (fresh : ∀ j, 231*n^5≤j → j<233*n^5 → s.mem j=0) :
    ∃ k ≤ 30*N+6, ∃ z, Exec A X Y tape counters s k z ∧ Stable s z 21 ∧
      Frame s z (231*n^5) (2*n^5) ∧ Tables z n N V := by
  have one : N+1≤n^5 := by have := sp.hn;have := sp.hb;have := sp.mid;have := sp.sq;omega
  obtain ⟨k,hk,v,ev,sv,mv,fw⟩ := scan_run A X Y tape sp r false total weights
    (fresh _ (by simp [pointer,startDir,fromDir]) (by simp [pointer,startDir,fromDir];omega))
  change Frame s v (231*n^5) (N+1) at mv
  have init : v.mem (pointer true n N 0)=0 := by
    simp only [pointer,startDir,fromDir,if_true,Nat.sub_zero]
    rw [mv _ (by omega),fresh _ (by omega) (by omega)]
  obtain ⟨u,hu,z,ez,sz,mz,bw⟩ := scan_run A X Y (dropTape tape k) sp (r.move sv) true total
    (fun j hj => (mv _ (by omega)).trans (weights j hj)) init
  change Frame v z (232*n^5) (N+1) at mz
  refine ⟨k+u,by omega,z,.seq ev ez,fun j hj => (sz j hj).trans (sv j hj),
    fun j hj => (mz _ (by omega)).trans (mv _ (by omega)),?_,?_,?_⟩
  · intro j hj
    rw [mz _ (by omega)]
    exact fw j hj
  · intro j hj
    have h := bw (N-j) (by omega)
    simp only [pointer,startDir,fromDir,if_true,Nat.sub_sub_self hj] at h
    exact h
  · intro j hj
    refine ⟨(value_bound V j).trans (Nat.mul_le_mul_left _
      ((sum_le_sum_of_subset (range_mono hj)).trans total)),?_⟩
    unfold binReverse
    exact (value_bound _ _).trans (Nat.mul_le_mul_left _
      ((sum_le_sum_of_subset (range_mono (by omega : N-j≤N))).trans
        ((sum_range_reflect V N).trans_le total)))

set_option maxHeartbeats 1400000 in
theorem choose_run (sp : Size n M N (radix A n)) (base : Base n s)
    (rows : s.reg 34=M) (count : s.reg 36=N) (per : s.reg 37=Hpar n) (log : s.reg 38=ell n)
    (weight : WeightInput n N bin w s) (input : RowInput n N (radix A n) good bin s)
    (fresh : ∀ j, 230*n^5≤j → j<236*n^5 → s.mem j=0) :
    ∃ k ≤ 120*n^2+2100*M*ell n, ∃ z, Exec A X Y tape choose s k z ∧ Saved s z ∧
      Frame s z (230*n^5) (6*n^5) ∧ Result z n N (W bin w) good bin := by
  have mid := sp.mid
  have lim := sp.hb
  have small := sp.hm
  have h₀ := sp.hn
  have h₁ := sp.sq
  have h₂ := sp.small
  have total : (∑ i ∈ range N, W bin w i) ≤ n^60 := by
    unfold W;rw [sum_weights _ _ weight.bins];exact weight.bound
  obtain ⟨v,ev,sv,mv,rv⟩ := setup_run A X Y tape sp base rows count per log
  let τ := dropTape tape 21
  have wv : WeightInput n N bin w v :=
    ⟨weight.bound,weight.bins,by rw [mv];exact weight.word,by rw [mv];exact weight.time⟩
  obtain ⟨t,ht,a,ea,sa,ma,wa⟩ := aggregate_run A X Y τ sp rv wv
    (fun j hj => (congrFun mv _).trans (fresh _ (by omega) (by omega)))
  let σ := dropTape τ t
  obtain ⟨u,hu,b,eb,sb,mb,tb⟩ := counters_run A X Y σ sp (rv.move sa) total wa
    (fun j lo hi => (ma _ (by omega)).trans ((congrFun mv _).trans (fresh _ (by omega) (by omega))))
  have rb := (rv.move sa).move sb
  have bf (j) (hj : j<230*n^5 ∨ 233*n^5≤j) : b.mem j=s.mem j :=
    (mb _ (by omega)).trans ((ma _ (by omega)).trans (congrFun mv j))
  obtain ⟨p,hp,c,ec,sc,mc,data⟩ := tally_run A X Y (dropTape σ u) sp
    (input.move sp (fun j hj => bf _ (Or.inl hj))) tb rb
    (fun j lo hi => (bf _ (Or.inr lo)).trans (fresh _ (by omega) hi))
  obtain ⟨k,hk,z,ez,sz,mz,best⟩ := minimum_run A X Y (dropTape (dropTape σ u) p) sp (rb.move sc) data
  have low (j) (hj : j<233*n^5) := (congrFun mz j).trans (mc _ (Or.inl hj))
  refine ⟨21+(t+(u+(p+k))),?_,z,.seq ev (.seq ea (.seq eb (.seq ec ez))),?_,?_,
    fun j hj => (low _ (by omega)).trans ((mb _ (by omega)).trans (wa j hj)),
    ⟨fun j hj => (low _ (by omega)).trans (tb.forward j hj),
      fun j hj => (low _ (by omega)).trans (tb.backward j hj),tb.fits⟩,?_,best.1,best.2⟩
  · rw [show (21*J n+12)*M=2100*M*ell n+12*M by unfold J;ring] at hp
    omega
  · intro j hj ne
    exact (sz _ hj ne).trans ((sc _ (by omega)).trans ((sb _ (by omega)).trans
      ((sa _ (by omega)).trans (sv j hj))))
  · intro j hj
    rw [mz,mc _ (by omega),bf _ (by omega)]
  · intro q hq;rw [mz];exact data q hq

end XYSort.RAM.Cut
end

-- Solutions.BinCompact
section
namespace XYSort.RAM.Bins
open MS Finset
variable {M n m k : ℕ} {P : Program} {s z : Data} {A G J : Finset (Fin M)}
def Dest (n : ℕ) (s : Data) (A : Finset (Fin M)) (i : Fin M) :=
  s.reg 1=1 ∧ s.reg 9=0 ∧ s.reg 2=i.val ∧ s.reg 35=rank A i.val ∧
    s.reg 5=217*n^5+i.val ∧ s.reg 6=218*n^5+rank A i.val

def Done (n : ℕ) (s z : Data) (A : Finset (Fin M)) (i : Fin M) :=
  (∀ j,j≠35 → z.reg j=s.reg j) ∧ z.reg 35=rank A (i.val+1) ∧
  ∀ j, z.mem j=if j=217*n^5+i.val then (if i∈A then 1+rank A i.val else 0)
    else if i∈A ∧ j=218*n^5+rank A i.val then i.val else s.mem j

variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
theorem read_list (sp : Space P n M m) (r : Ptr n s) (mk : Markers P n s G J) (i : Fin M)
    (cur : s.reg 24=1+i.val) (num : s.reg 35=rank (G∪J) i.val) :
    ∃ z, Exec P X Y tape (straight listRead) s 7 z ∧ z.mem=s.mem ∧
      (∀ j,j<2 ∨ 6<j → z.reg j=s.reg j) ∧ Dest n z (G∪J) i ∧
      (z.reg 3≠0 ∨ z.reg 4≠0 ↔ i∈G∪J) := by
  obtain ⟨_,_,_,_,_,_,_⟩ := sp
  have := rank_le (G∪J) i.val
  have sub : (1+i.val+radix P n-1)%radix P n=i.val := by
    rw [show 1+i.val+radix P n-1=i.val+radix P n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  have f : 28*n^5+i.val<radix P n := by omega
  have g : 216*n^5+i.val<radix P n := by omega
  have l : 217*n^5+i.val<radix P n := by omega
  have o : 218*n^5+rank (G∪J) i.val<radix P n := by omega
  refine ⟨_,straight_exec P X Y listRead tape s,rfl,?_,?_⟩
  · intro j hj
    simp only [listRead,calculate,Prim.eval,Data.write,show j≠2 by omega,show j≠3 by omega,
      show j≠4 by omega,show j≠5 by omega,show j≠6 by omega,if_false]
  · obtain ⟨base,r13,r14,r15,r16⟩ := r
    simp (config := {decide := true}) only [Dest,listRead,calculate,Prim.eval,Data.write,Op.eval,if_true,if_false,
      base.2.1,base.2.2,cur,r13,r14,r15,r16,sub,num,Nat.mod_eq_of_lt f,Nat.mod_eq_of_lt g,
      Nat.mod_eq_of_lt l,Nat.mod_eq_of_lt o,Nat.mod_eq_of_lt (mk.pivot i).1,Nat.mod_eq_of_lt (mk.gap i).1,
      (mk.pivot i).2,(mk.gap i).2,mem_union,and_self,true_and]
    exact or_comm

private theorem write_list (sp : Space P n M m) (i : Fin M) (h : Dest n s A i) (hi : i∈A) :
    ∃ z, Exec P X Y tape (straight listWrite) s 3 z ∧ Done n s z A i := by
  obtain ⟨_,_,_,_,_,_,_⟩ := sp
  have := rank_le A i.val
  obtain ⟨one,_,id,num,g,l⟩ := h
  have f : rank A i.val+1<radix P n := by omega
  refine ⟨_,straight_exec P X Y listWrite tape s,?_,?_,?_⟩
  · intro j ne;simp only [listWrite,calculate,Prim.eval,Data.store,Data.write,ne,if_false]
  · change (s.reg 35+s.reg 1)%radix P n=_
    rw [num,one,Nat.mod_eq_of_lt f,rank_step,if_pos hi]
  · intro j
    simp (config := {decide := true}) only [listWrite,calculate,Prim.eval,Data.store,Data.write,
      Op.eval,one,id,num,g,l,Nat.mod_eq_of_lt f,if_true,if_false,hi,true_and,Nat.add_comm 1]

private theorem push_run (sp : Space P n M m) (i : Fin M) (h : Dest n s A i)
    (test : s.reg 3≠0 ∨ s.reg 4≠0 ↔ i∈A) :
    ∃ t≤7, ∃ z, Exec P X Y tape push s t z ∧ Done n s z A i := by
  have zero := h.2.1
  by_cases p : s.reg 3≤s.reg 9
  · by_cases q : s.reg 4≤s.reg 9
    · have no : i∉A := fun hi => by rcases test.mpr hi with _|_ <;> omega
      refine ⟨3,by decide,_,.ifTrue p (.ifTrue q (.prim (.store 5 9))),fun _ _ => rfl,?_,?_⟩
      · rw [rank_step,if_neg no];exact h.2.2.2.1
      · intro j;simp [Prim.eval,Data.store,h.2.2.2.2.1,no,zero]
    · obtain ⟨z,ez,d⟩ := write_list P X Y (dropTape (dropTape tape 1) 1) s sp i h
        (test.mp (Or.inr (by omega)))
      exact ⟨6,by decide,z,.ifTrue p (.ifFalse q ez),d⟩
  · obtain ⟨z,ez,d⟩ := write_list P X Y (dropTape tape 1) s sp i h (test.mp (Or.inl (by omega)))
    exact ⟨5,by decide,z,.ifFalse p ez,d⟩

set_option maxHeartbeats 1000000 in
theorem list_step (sp : Space P n M m) (r : Ptr n s) (mk : Markers P n s G J) (i : Fin M)
    (cur : s.reg 24=1+i.val) (pre : Compacted n s (G∪J) i.val) :
    ∃ t ≤ 14, ∃ z, Exec P X Y tape listBody s t z ∧ (∀ j,j<2 ∨ 6<j ∧ j≠35 → z.reg j=s.reg j) ∧
      Frame s z (217*n^5) (2*n^5) ∧ Compacted n z (G∪J) (i.val+1) := by
  obtain ⟨a,ea,ma,sa,d,test⟩ := read_list P X Y tape s sp r mk i cur pre.1
  obtain ⟨u,hu,z,ez,sz,num,wr⟩ := push_run P X Y (dropTape tape 7) a sp i d test
  obtain ⟨_,_,_,_,_,_,_⟩ := sp
  have lim := rank_le (G∪J) i.val
  rw [ma] at wr
  refine ⟨7+u,by omega,z,.seq ea ez,fun j hj => (sz j (by omega)).trans (sa j (by omega)),?_,num,?_⟩
  · intro j hj;rw [wr];split_ifs <;> first | rfl | omega
  · intro j hj
    have bound := rank_le (G∪J) j.val
    by_cases eq : j=i
    · subst j
      rw [wr,if_pos rfl]
      refine ⟨rfl,fun hi => ?_⟩
      rw [wr,if_neg (by omega),if_pos ⟨hi,rfl⟩]
    · have lt : j < i := by omega
      obtain ⟨v,w⟩ := pre.2 j lt
      rw [wr,if_neg (by omega),if_neg (by omega),v]
      refine ⟨rfl,fun hi => ?_⟩
      have := rank_strict hi lt
      rw [wr,if_neg (by omega),if_neg (by omega),w hi]

end XYSort.RAM.Bins
end

-- Solutions.BinListLoop
section
namespace XYSort.RAM.Bins
open MS Finset
variable {M n m k : ℕ} {P : Program} {s z : Data} {A G J : Finset (Fin M)}
theorem Compacted.finish (h : Compacted n s A M) :
    s.reg 35=A.card ∧ ListAt s n (A.orderEmbOfFin rfl) := by
  let e := A.orderEmbOfFin rfl
  have eq (i : Fin A.card) : rank A (e i).val=i.val := rank_index A i
  refine ⟨h.1.trans (rank_all A),e.strictMono,?_,?_,?_⟩
  · intro i
    have val := (h.2 (e i) (e i).isLt).2 (A.orderEmbOfFin_mem rfl i)
    exact (congrArg (fun j => s.mem (218*n^5+j)) (eq i).symm).trans val
  · intro i
    have val := (h.2 (e i) (e i).isLt).1
    exact val.trans ((if_pos (A.orderEmbOfFin_mem rfl i)).trans (congrArg (1+·) (eq i)))
  · intro t ht
    have ne : t∉A := fun ht' => ht ((listed_eq A).symm ▸ ht')
    exact (h.2 _ t.isLt).1.trans (if_neg ne)

variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
set_option maxHeartbeats 1000000 in
theorem compact_run (hn : 5000≤n) (hf : 70≤P.factor) (hm : M≤n^2)
    (base : Base n s) (rows : s.reg 34=M) (mk : Markers P n s G J) :
    ∃ t ≤ 40*n^2, ∃ z, Exec P X Y tape compact s t z ∧ ListStable s z ∧
      Frame s z (217*n^5) (2*n^5) ∧ z.reg 35=(G∪J).card ∧ ListAt z n ((G∪J).orderEmbOfFin rfl) := by
  have sp := space_of hf hn hm (show M≤M from le_rfl)
  obtain ⟨a,ea,sa,ma,ptr,cur,num⟩ := init_list P X Y tape s sp base
  have rad := sp.room
  have fifth := sp.fifth
  have third := sp.third
  have small := sp.small
  let I (k : ℕ) (b : Data) := ListStable s b ∧ Ptr n b ∧ Frame s b (217*n^5) (2*n^5) ∧
    Compacted n b (G∪J) k
  have start : I 0 a := ⟨sa,ptr,fun j _ => congrFun ma j,num.trans (rank_none _).symm,
    fun _ h => False.elim (by omega)⟩
  have stop := (sa 34 (by decide)).trans rows
  obtain ⟨t,z,ez,_,ht,_,_,_,st,_,fr,out⟩ :=
    exec_range_bounds P X Y (dropTape tape 11) a listBody I (fun _ => 0) (fun _ => 14)
      (cur:=24) (last:=34) (one:=1) (base:=1) (m:=M) (by decide) (by decide) (by omega)
      (by omega) cur (by omega) ptr.1.2.1 start (by
        rintro j hj b t c l unit ⟨keep,r,f,h⟩
        have inputs : Markers P n b G J := by
          constructor
          · intro i;rw [f _ (by omega)];exact mk.gap i
          · intro i;rw [f _ (by omega)];exact mk.pivot i
        obtain ⟨v,hv,d,ed,kd,fd,d35,dp⟩ := list_step P X Y t b sp r inputs ⟨j,hj⟩ c h
        refine ⟨v,d,ed,Nat.zero_le _,hv,(kd _ (by decide)).trans c,(kd _ (by decide)).trans l,
          (kd _ (by decide)).trans unit,?_,?_,fun x hx => (fd _ hx).trans (f _ hx),d35,dp⟩
        · intro i hi
          simp only [Data.write,show i≠24 by omega,if_false]
          exact (kd _ (by omega)).trans (keep _ hi)
        · obtain ⟨⟨r0,r1,r9⟩,r13,r14,r15,r16⟩ := r
          exact ⟨⟨(kd _ (by decide)).trans r0,(kd _ (by decide)).trans r1,(kd _ (by decide)).trans r9⟩,
            (kd _ (by decide)).trans r13,(kd _ (by decide)).trans r14,
            (kd _ (by decide)).trans r15,(kd _ (by decide)).trans r16⟩)
  rw [rangeCost_const] at ht
  exact ⟨11+t,by omega,z,.seq ea ez,st,fr,Compacted.finish out⟩

end XYSort.RAM.Bins
end

-- Solutions.BinRead
section
namespace XYSort.RAM.Bins
open MS
variable {M n m : ℕ} {e : Fin m → Fin M} {P : Program} {s z : Data} {U V : Fin M → Cell n}
    {tag : Fin M → Fin (matchingCount n)}
variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
set_option maxHeartbeats 1800000 in
theorem setup_run (sp : Space P n M m) (base : Base n s) (len : s.reg 35=m) (rows : s.reg 34=M) :
    ∃ z, Exec P X Y tape (straight setup) s 25 z ∧ Stable s z ∧ z.mem=s.mem ∧
      Regs n M m z ∧ z.reg 24=1 ∧ z.reg 36=0 := by
  obtain ⟨hn,hm,hk,small,third,fifth,rad⟩ := sp
  have st : stride≤5000 := by decide
  have f : stride < radix P n := by omega
  have u : 1 < radix P n := by omega
  refine ⟨_,straight_exec P X Y setup tape s,?_,rfl,
    ⟨base,?_,?_,?_,?_,Nat.mod_eq_of_lt f,?_,?_,?_,?_,?_,?_,?_,rows,len⟩,Nat.mod_eq_of_lt u,Nat.zero_mod _⟩
  · intro j hj
    simp only [setup,calculate,Prim.eval,Data.write,if_false,
      show j≠12 by omega,      show j≠13 by omega,      show j≠14 by omega,
      show j≠15 by omega,      show j≠16 by omega,      show j≠17 by omega,
      show j≠18 by omega,      show j≠19 by omega,      show j≠20 by omega,
      show j≠21 by omega,      show j≠22 by omega,      show j≠23 by omega,
      show j≠24 by omega,      show j≠25 by omega,      show j≠26 by omega,
      show j≠36 by omega]
  all_goals
    simp (config := {decide := true}) only [setup,calculate,Prim.eval,Data.write,Op.eval,if_true,if_false,
      base.1,base.2.1,←sq,show n^2*n=n^3 by ring,show n^3*n^2=n^5 by ring,
      show n^2+n^2=2*n^2 by omega,show 1+2*n^2+2*n^2=1+4*n^2 by omega,
      Nat.mod_eq_of_lt (show n^2<radix P n by omega),
      Nat.mod_eq_of_lt (show n^3<radix P n by omega),
      Nat.mod_eq_of_lt (show n^5<radix P n by omega),
      Nat.mod_eq_of_lt (show 2*n^2<radix P n by omega),
      Nat.mod_eq_of_lt (show 1+2*n^2<radix P n by omega),
      Nat.mod_eq_of_lt (show 1+4*n^2<radix P n by omega),
      Nat.mod_eq_of_lt (show 214<radix P n by omega),
      Nat.mod_eq_of_lt (show 214*n^5<radix P n by omega),
      Nat.mod_eq_of_lt (show 217<radix P n by omega),
      Nat.mod_eq_of_lt (show 217*n^5<radix P n by omega),
      Nat.mod_eq_of_lt (show 218<radix P n by omega),
      Nat.mod_eq_of_lt (show 218*n^5<radix P n by omega),
      Nat.mod_eq_of_lt (show 219<radix P n by omega),
      Nat.mod_eq_of_lt (show 219*n^5<radix P n by omega),
      Nat.mod_eq_of_lt (show 220<radix P n by omega),
      Nat.mod_eq_of_lt (show 220*n^5<radix P n by omega),
      Nat.mod_eq_of_lt (show 221<radix P n by omega),
      Nat.mod_eq_of_lt (show 221*n^5<radix P n by omega),
      Nat.mod_eq_of_lt (show 222<radix P n by omega),
      Nat.mod_eq_of_lt (show 222*n^5<radix P n by omega),
      Nat.mod_eq_of_lt (show 223<radix P n by omega),
      Nat.mod_eq_of_lt (show 223*n^5<radix P n by omega)]

set_option maxHeartbeats 2000000 in
theorem lookup_run (sp : Space P n M m) (reg : Regs n M m s)
    (links : Gap.Links s tag U V) (list : ListAt s n e) (i : Fin m) (cur : s.reg 24=1+i.val) :
    ∃ z, Exec P X Y tape (straight lookup) s 15 z ∧ z.mem=s.mem ∧
      (∀ j,j<25 ∨ 30<j → z.reg j=s.reg j) ∧
      z.reg 26=(indexCell n (V (e i))).val ∧ z.reg 27=(indexCell n (U (e i))).val ∧
      z.reg 28=record n i.val ∧ z.reg 29=219*n^5+i.val ∧ z.reg 30=record n i.val+1 := by
  have rr := record_range sp i
  unfold record at rr
  obtain ⟨hn,hm,hk,small,third,fifth,rad⟩ := sp
  have sz := sampleLength_le (n:=n) (by omega)
  let a := s.mem (n^3+(e i).val)
  let b := s.mem (1+2*n^2+a)
  have ha : a<n^2 := (links (e i)).1.trans_le sz
  have hb : b<n^2 := (links (e i)).2.1.trans_le sz
  have eqP : s.mem (1+4*n^2+b)=(indexCell n (U (e i))).val := (links (e i)).2.2.2.1
  have eqQ : s.mem (1+4*n^2+a)=(indexCell n (V (e i))).val := (links (e i)).2.2.2.2
  have sub : (1+i.val+radix P n-1)%radix P n=i.val := by
    rw [show 1+i.val+radix P n-1=i.val+radix P n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  have f0 : 218*n^5+i.val<radix P n := by omega
  have f1 : (e i).val<radix P n := by omega
  have f2 : n^3+(e i).val<radix P n := by omega
  have f3 : a<radix P n := by omega
  have f4 : 1+2*n^2+a<radix P n := by omega
  have f5 : b<radix P n := by omega
  have f6 : 1+4*n^2+a<radix P n := by omega
  have f7 : 1+4*n^2+b<radix P n := by omega
  have f8 : (indexCell n (U (e i))).val<radix P n := by omega
  have f9 : (indexCell n (V (e i))).val<radix P n := by omega
  have f10 : stride*i.val<radix P n := by omega
  have f11 : 214*n^5+stride*i.val<radix P n := by omega
  have f12 : 219*n^5+i.val<radix P n := by omega
  have f13 : 214*n^5+stride*i.val+1<radix P n := by omega
  unfold b a at *
  refine ⟨_,straight_exec P X Y lookup tape s,rfl,?_,?_⟩
  · intro j hj
    simp only [lookup,calculate,Prim.eval,Data.write,show j≠25 by omega,show j≠26 by omega,
      show j≠27 by omega,show j≠28 by omega,show j≠29 by omega,show j≠30 by omega,if_false]
  · simp (config := {decide := true}) only [lookup,calculate,Prim.eval,Data.write,Op.eval,if_true,if_false,
      reg.base.2.1,reg.times,reg.src,reg.dest,reg.cells,reg.step,reg.recs,reg.ptr,
      cur,sub,list.times,eqP,eqQ,record,and_self,
      Nat.mod_eq_of_lt f0,      Nat.mod_eq_of_lt f1,      Nat.mod_eq_of_lt f2,
      Nat.mod_eq_of_lt f3,      Nat.mod_eq_of_lt f4,      Nat.mod_eq_of_lt f5,
      Nat.mod_eq_of_lt f6,      Nat.mod_eq_of_lt f7,      Nat.mod_eq_of_lt f8,
      Nat.mod_eq_of_lt f9,      Nat.mod_eq_of_lt f10,      Nat.mod_eq_of_lt f11,
      Nat.mod_eq_of_lt f12,      Nat.mod_eq_of_lt f13]

end XYSort.RAM.Bins
end

-- Solutions.BinBuild
section
namespace XYSort.RAM.Bins
open MS
variable {M n m : ℕ} {e : Fin m → Fin M} {P : Program} {s z : Data} {U V : Fin M → Cell n}
    {tag : Fin M → Fin (matchingCount n)}
def RecFrame (n : ℕ) (s z : Data) :=
  ∀ j, (j<214*n^5 ∨ 215*n^5≤j) → (j<219*n^5 ∨ 220*n^5≤j) → z.mem j=s.mem j

theorem ListAt.move (list : ListAt s n e) (sp : Space P n M m)
    (mem : ∀ j, 217*n^5≤j → j<219*n^5 → z.mem j=s.mem j) : ListAt z n e := by
  obtain ⟨_,_,_,_,_,_,_⟩ := sp
  refine ⟨list.sorted,?_,?_,?_⟩
  · intro i;rw [mem _ (by omega) (by omega),list.times]
  · intro i;rw [mem _ (by omega) (by omega),list.inverse]
  · intro t ht;rw [mem _ (by omega) (by omega),list.absent _ ht]

def RecPrefix (s : Data) (U V : Fin M → Cell n) (e : Fin m → Fin M) (k : ℕ) :=
  ∀ i : Fin m, i.val<k → s.mem (219*n^5+i.val)=record n i.val ∧
    s.mem (record n i.val)=(indexCell n (U (e i))).val ∧
    s.mem (record n i.val+1)=(indexCell n (V (e i))).val

variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
set_option maxHeartbeats 1000000 in
theorem step_run (sp : Space P n M m) (reg : Regs n M m s)
    (links : Gap.Links s tag U V) (list : ListAt s n e) (i : Fin m) (cur : s.reg 24=1+i.val)
    (pre : RecPrefix s U V e i.val) :
    ∃ z, Exec P X Y tape recordStep s 18 z ∧ (∀ j,j<25 ∨ 30<j → z.reg j=s.reg j) ∧
      RecFrame n s z ∧ RecPrefix z U V e (i.val+1) := by
  obtain ⟨a,ea,ma,sa,va,ua,ptr,idx,b⟩ := lookup_run P X Y tape s sp reg links list i cur
  let t := dropTape tape 15
  let z := calculate P X Y t a storeRec
  have wr (j : ℕ) : z.mem j =
      if j=record n i.val+1 then (indexCell n (V (e i))).val else
      if j=record n i.val then (indexCell n (U (e i))).val else
      if j=219*n^5+i.val then record n i.val else s.mem j := by
    simp only [z,storeRec,calculate,Prim.eval,Data.store,b,va,ua,ptr,idx,ma]
  have rr := record_range sp i
  have third := sp.third
  have fifth := sp.fifth
  have size := sp.len.trans sp.rows
  refine ⟨z,.seq ea (straight_exec P X Y storeRec t a),sa,?_,?_⟩
  · intro j hj g;rw [wr];split_ifs <;> first | rfl | omega
  · intro j hj
    have rg := record_range sp j
    rw [wr,wr,wr]
    by_cases h : j=i
    · subst j
      split_ifs <;> first | exact ⟨rfl,rfl,rfl⟩ | omega
    · have ne : record n j.val≠record n i.val := fun eq => h (Fin.ext (record_inj eq))
      have ne' := record_skip (n:=n) j.val i.val
      have ne'' := (record_skip (n:=n) i.val j.val).symm
      simp only [if_neg (show 219*n^5+j.val≠record n i.val+1 by omega),
        if_neg (show 219*n^5+j.val≠record n i.val by omega),
        if_neg (show 219*n^5+j.val≠219*n^5+i.val by omega),if_neg ne'',if_neg ne,
        if_neg (show record n j.val≠219*n^5+i.val by omega),
        if_neg (show record n j.val+1≠record n i.val+1 by omega),if_neg ne',
        if_neg (show record n j.val+1≠219*n^5+i.val by omega)]
      exact pre j (by omega)

set_option maxHeartbeats 1000000 in
theorem build_run (sp : Space P n M m) (reg : Regs n M m s)
    (links : Gap.Links s tag U V) (list : ListAt s n e) (cur : s.reg 24=1) (init : s.reg 36=0) :
    ∃ z, Exec P X Y tape build s (21*m+2) z ∧ Stable s z ∧
      Regs n M m z ∧ z.reg 36=0 ∧ RecFrame n s z ∧ Records z U V e := by
  have third := sp.third
  have fifth := sp.fifth
  have size := sp.len.trans sp.rows
  have rad := sp.room
  have small := sp.small
  have hn := sp.hn
  let I (k : ℕ) (a : Data) := Stable s a ∧ Regs n M m a ∧ a.reg 36=0 ∧
    RecFrame n s a ∧ RecPrefix a U V e k
  have start : I 0 s := ⟨fun _ _ => rfl,reg,init,fun _ _ _ => rfl,fun _ h => False.elim (by omega)⟩
  obtain ⟨z,ez,_,_,_,st,regs,r36,fr,done⟩ :=
    exec_range P X Y tape s recordStep I 18 (cur:=24) (last:=35) (one:=1) (base:=1) (m:=m)
      (by decide) (by decide) (by omega) (by omega) cur (by rw [reg.len];omega) reg.base.2.1 start (by
        rintro j hj a t c l u ⟨keep,cols,r36,frame,old⟩
        have li := Request.links_move (z:=a) links sp.rows (by omega)
          (fun p hp => frame _ (by unfold Request.ptrP at hp;omega) (by unfold Request.ptrP at hp;omega))
        have ls := list.move (z:=a) sp (fun p hp hi => frame _ (by omega) (by omega))
        obtain ⟨b,eb,sb,fb,out⟩ := step_run P X Y t a sp cols li ls ⟨j,hj⟩ c old
        have k : Keep a b := fun r hr => sb _ (by omega)
        refine ⟨b,eb,(sb _ (by decide)).trans c,(sb _ (by decide)).trans l,
          (sb _ (by decide)).trans u,(keep.trans k.stable).bump _ _,(cols.keep k).bump _ _,
          (sb _ (by decide)).trans r36,fun r h g => (fb r h g).trans (frame r h g),out⟩)
  exact ⟨z,ez,st,regs,r36,fr,fun i => done i i.isLt⟩

end XYSort.RAM.Bins
end

-- Solutions.BinTest
section
namespace XYSort.RAM.Bins
open MS GapQueries Endpt
variable {M n m : ℕ} {e : Fin m → Fin M} {δ : Fin M → ℝ}
    {P : Program} {s z : Data} {U V : Fin M → Cell n} {ε : ℝ}
def Head (n : ℕ) (L : Layout e δ) (i : Fin m) (s : Data) :=
  s.reg 36=L.idx i+1 ∧ s.reg 11=record n (L.lo (L.idx i)) ∧ s.reg 26=L.lo (L.idx i)

def Front (n : ℕ) (L : Layout e δ) (k : ℕ) (s : Data) :=
  (k=0 → s.reg 36=0) ∧ ∀ i : Fin m, i.val+1=k → Head n L i s

def Same (s z : Data) := ∀ j, j<100 → (j<2 ∨ j=9 ∨ 11≤j ∧ j≠25) → z.reg j=s.reg j

theorem Same.keep (h : Same s z) : Keep s z := fun j hj => h j (by omega) (by omega)

theorem Front.move {L : Layout e δ} {k : ℕ} (f : Front n L k s) (h : Same s z) :
    Front n L k z := by
  refine ⟨fun hk => (h _ (by decide) (by decide)).trans (f.1 hk),?_⟩
  intro i hi
  obtain ⟨r,a,b⟩ := f.2 i hi
  exact ⟨(h _ (by decide) (by decide)).trans r,(h _ (by decide) (by decide)).trans a,
    (h _ (by decide) (by decide)).trans b⟩

variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
theorem fetch_run (sp : Space P n M m) (r : Regs n M m s) (rec : Records s U V e)
    (i : Fin m) (cur : s.reg 24=1+i.val) :
    ∃ z, Exec P X Y tape (straight fetch) s 3 z ∧ z.mem=s.mem ∧ Same s z ∧
      z.reg 10=record n i.val ∧ z.reg 25=i.val := by
  have rr := record_range sp i
  obtain ⟨_,_,_,_,_,_,_⟩ := sp
  have sub : (1+i.val+radix P n-1)%radix P n=i.val := by
    rw [show 1+i.val+radix P n-1=i.val+radix P n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  refine ⟨_,straight_exec P X Y fetch tape s,rfl,?_,?_⟩
  · intro j _ h
    simp only [fetch,calculate,Prim.eval,Data.write,show j≠10 by omega,show j≠25 by omega,if_false]
  · simp [fetch,calculate,Prim.eval,Data.write,Op.eval,cur,r.base.2.1,sub,r.ptr,(rec i).1,
      Nat.mod_eq_of_lt (show 219*n^5+i.val<radix P n by omega),
      Nat.mod_eq_of_lt (show record n i.val<radix P n by omega)]

private theorem new_run (sp : Space P n M m) (r : Regs n M m s)
    (L : Layout e δ) (i : Fin m) (idx : s.reg 25=i.val) (ptr : s.reg 10=record n i.val)
    (new : s.reg 36=L.idx i) (start : i.val=L.lo (L.idx i)) :
    ∃ z, Exec P X Y tape (straight newBin) s 3 z ∧ z.mem=s.mem ∧ Keep s z ∧
      z.reg 25=i.val ∧ Head n L i z := by
  have rr := record_range sp i
  obtain ⟨_,_,_,_,_,_,_⟩ := sp
  have := L.lt i
  have := L.size
  refine ⟨_,straight_exec P X Y newBin tape s,rfl,?_,idx,?_,?_,?_⟩
  · intro j hj
    simp only [newBin,calculate,Prim.eval,Data.write,show j≠11 by omega,
      show j≠26 by omega,show j≠36 by omega,if_false]
  · change (s.reg 36+s.reg 1)%radix P n=_
    rw [new,r.base.2.1,Nat.mod_eq_of_lt (by omega)]
  · change (s.reg 10+s.reg 9)%radix P n=_
    rw [ptr,r.base.2.2,add_zero,Nat.mod_eq_of_lt (by omega),←start]
  · change (s.reg 25+s.reg 9)%radix P n=_
    rw [idx,r.base.2.2,add_zero,Nat.mod_eq_of_lt (by omega),←start]

set_option maxHeartbeats 1500000 in
theorem choose_run (sp : Space P n M m) (r : Regs n M m s) (rec : Records s U V e)
    (cap : queryArity*n^2<radix P n) (pert : Perturbation X Y queryArity ε)
    (L : Layout e (gapsAt U V (perturbX X ε) (perturbY Y ε))) (i : Fin m)
    (idx : s.reg 25=i.val) (ptr : s.reg 10=record n i.val) (front : Front n L i.val s) :
    ∃ t ≤ queryTime+8, ∃ z, Exec P X Y tape choose s t z ∧ z.mem=s.mem ∧ Keep s z ∧
      z.reg 25=i.val ∧ Head n L i z := by
  have zero := r.base.2.2
  by_cases first : i.val=0
  · have start : i.val=L.lo (L.idx i) := by have := L.idx_le i;omega
    have h := front.1 first
    obtain ⟨z,ez,mz,sz,rz,hz⟩ := new_run P X Y (dropTape tape 1) s sp r L i idx ptr
      (h.trans (L.first_idx i first).symm) start
    exact ⟨4,by omega,z,.ifTrue (by omega) ez,mz,sz,rz,hz⟩
  let j : Fin m := ⟨i.val-1,by omega⟩
  have next : j.val+1=i.val := by dsimp only [j];omega
  obtain ⟨num,addr,lo⟩ := front.2 j next
  obtain ⟨l,hl,_,vl⟩ := L.first _ (L.lt j)
  have r11 : s.reg 11=record n l.val := by rw [addr,hl]
  let t := dropTape tape 1
  obtain ⟨a,ea,ma,sa,test⟩ :=
    Paths.within_run P X Y t s r.base (by have := sp.hn;omega) cap pert (rec.readable sp) i l ptr r11
  change a.reg 7=0 ↔ gapsAt U V (perturbX X ε) (perturbY Y ε) (e i) <
    2*gapsAt U V (perturbX X ε) (perturbY Y ε) (e l) at test
  rw [←vl,L.test _ _ next] at test
  have k : Keep s a := fun b hb => sa b (by omega) (by omega)
  have a25 := (sa 25 (by decide) (by decide)).trans idx
  have a9 := (sa 9 (by decide) (by decide)).trans zero
  have a36 := (sa 36 (by decide) (by decide)).trans num
  have ne : ¬s.reg 36≤s.reg 9 := by omega
  by_cases same : L.idx i=L.idx j
  · have ok := test.mpr same
    have head : Head n L i a := by
      rw [Head,same]
      exact ⟨a36,(sa _ (by decide) (by decide)).trans addr,(sa _ (by decide) (by decide)).trans lo⟩
    exact ⟨1+(queryTime+1)+1,by omega,a,.ifFalse ne (.seq ea (.ifTrue (by omega) .skip)),
      ma,k,a25,head⟩
  · have go : ¬a.reg 7≤a.reg 9 := by have := mt test.mp same;omega
    have succ : L.idx i=L.idx j+1 := by obtain ⟨_,_⟩ := L.step j i next;omega
    obtain ⟨z,ez,mz,sz,rz,hz⟩ :=
      new_run P X Y (dropTape (dropTape t queryTime) 1) a sp (r.keep k) L i a25
        ((sa _ (by decide) (by decide)).trans ptr) (a36.trans succ.symm) ((L.change_at _ _ next).mp succ)
    exact ⟨1+(queryTime+(1+3+1))+1,by omega,z,.ifFalse ne (.seq ea (.ifFalse go ez)),
      mz.trans ma,k.trans sz,rz,hz⟩

end XYSort.RAM.Bins
end

-- Solutions.BinEmit
section
namespace XYSort.RAM.Bins
open MS GapQueries Endpt
variable {M n m : ℕ} {e : Fin m → Fin M} {δ : Fin M → ℝ}
    {P : Program} {s z : Data} {U V : Fin M → Cell n} {ε : ℝ}
def Prefix (n : ℕ) (L : Layout e δ) (k : ℕ) (s : Data) :=
  ∀ i : Fin m, i.val<k →
    s.mem (220*n^5+i.val)=L.idx i ∧
    s.mem (221*n^5+L.idx i)=L.lo (L.idx i) ∧
    (i.val+1=L.lo (L.idx i+1) → s.mem (222*n^5+L.idx i)=L.lo (L.idx i+1))

theorem Prefix.finish (L : Layout e δ) (p : Prefix n L m s) (f : Front n L m s) :
    IndexAt s n L := by
  refine ⟨?_,fun i => (p _ i.isLt).1,?_,?_⟩
  · by_cases h : m=0
    · rw [f.1 h];have := L.size;omega
    let i : Fin m := ⟨m-1,by omega⟩
    have next : i.val+1=m := by dsimp only [i];omega
    exact (f.2 i next).1.trans (L.terminal i next)
  · intro b hb
    obtain ⟨i,_,hi,_⟩ := L.first b hb
    change L.idx i=b at hi
    rw [←hi];exact (p i i.isLt).2.1
  · intro b hb
    have le := L.bound (b+1)
    have lo := L.at_lo b hb
    let i : Fin m := ⟨L.lo (b+1)-1,by omega⟩
    have eq : i.val+1=L.lo (b+1) := by dsimp only [i];omega
    have low : b≤L.idx i := (L.upto b i).mp (by omega)
    have high : ¬b+1≤L.idx i := fun h => by have := (L.upto (b+1) i).mpr h;omega
    have same : L.idx i=b := by omega
    rw [←same] at eq ⊢
    exact (p i i.isLt).2.2 eq

variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
set_option maxHeartbeats 1500000 in
theorem put_run (sp : Space P n M m) (r : Regs n M m s)
    (L : Layout e δ) (i : Fin m) (cur : s.reg 24=1+i.val) (idx : s.reg 25=i.val)
    (head : Head n L i s) (pre : Prefix n L i.val s) :
    ∃ z, Exec P X Y tape (straight put) s 7 z ∧ Keep s z ∧ Frame s z (220*n^5) (3*n^5) ∧
      Front n L (i.val+1) z ∧ Prefix n L (i.val+1) z := by
  let z := calculate P X Y tape s put
  have hi := (L.lt i).trans_le L.size
  obtain ⟨_,_,_,_,_,_,_⟩ := sp
  have sub : (L.idx i+1+radix P n-1)%radix P n=L.idx i := by
    rw [show L.idx i+1+radix P n-1=L.idx i+radix P n by omega,Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  have mem (j : ℕ) : z.mem j =
      if j=222*n^5+L.idx i then 1+i.val else
      if j=221*n^5+L.idx i then L.lo (L.idx i) else
      if j=220*n^5+i.val then L.idx i else s.mem j := by
    simp (config := {decide := true}) only [z,put,calculate,Prim.eval,Data.store,Data.write,Op.eval,
      if_true,if_false,head.1,head.2.2,r.base.2.1,r.bins,r.start,r.stop,sub,cur,idx,
      Nat.mod_eq_of_lt (show 220*n^5+i.val<radix P n by omega),
      Nat.mod_eq_of_lt (show 221*n^5+L.idx i<radix P n by omega),
      Nat.mod_eq_of_lt (show 222*n^5+L.idx i<radix P n by omega)]
  refine ⟨z,straight_exec P X Y put tape s,?_,?_,⟨by omega,?_⟩,?_⟩
  · intro j hj
    simp only [z,put,calculate,Prim.eval,Data.store,Data.write,show j≠27 by omega,show j≠28 by omega,
      show j≠29 by omega,show j≠30 by omega,if_false]
  · intro j hj;rw [mem];split_ifs <;> first | rfl | omega
  · intro j hj
    have eq : j=i := Fin.ext (by omega)
    rw [eq]
    exact head
  · intro j hj
    have lj := (L.lt j).trans_le L.size
    rw [mem,mem,mem]
    refine ⟨?_,?_,?_⟩
    · by_cases h : j=i
      · subst j;split_ifs <;> first | rfl | omega
      · split_ifs <;> first | exact (pre j (by omega)).1 | omega
    · by_cases h : L.idx j=L.idx i
      · rw [h]; split_ifs <;> first | rfl | omega
      · have ne : j≠i := fun he => h (he ▸ rfl)
        split_ifs <;> first | exact (pre j (by omega)).2.1 | omega
    · intro eq
      by_cases h : j=i
      · subst j;rw [if_pos rfl];omega
      have lt : j.val < i.val := by omega
      have ne : L.idx j+1≤L.idx i := (L.upto _ i).mp (by omega)
      rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)]
      exact (pre j lt).2.2 eq

theorem binStep_run (sp : Space P n M m) (r : Regs n M m s) (rec : Records s U V e)
    (cap : queryArity*n^2<radix P n) (pert : Perturbation X Y queryArity ε)
    (L : Layout e (gapsAt U V (perturbX X ε) (perturbY Y ε))) (i : Fin m)
    (cur : s.reg 24=1+i.val) (front : Front n L i.val s) (pre : Prefix n L i.val s) :
    ∃ t ≤ queryTime+18, ∃ z, Exec P X Y tape binStep s t z ∧ Keep s z ∧
      Frame s z (220*n^5) (3*n^5) ∧ Front n L (i.val+1) z ∧ Prefix n L (i.val+1) z := by
  obtain ⟨a,ea,ma,sa,ptr,idx⟩ := fetch_run P X Y tape s sp r rec i cur
  have rec' := rec.move (z:=a) sp (fun j _ => congrFun ma j)
  let t := dropTape tape 3
  obtain ⟨u,hu,b,eb,mb,sb,b25,head⟩ :=
    choose_run P X Y t a sp (r.keep sa.keep) rec' cap pert L i idx ptr (front.move sa)
  have k := sa.keep.trans sb
  have pre' : Prefix n L i.val b := by unfold Prefix;rw [mb,ma];exact pre
  obtain ⟨z,ez,sz,fr,out⟩ :=
    put_run P X Y (dropTape t u) b sp (r.keep k) L i ((k _ (by decide)).trans cur) b25 head pre'
  exact ⟨3+(u+7),by omega,z,.seq ea (.seq eb ez),k.trans sz,
    fun j hj => (fr _ hj).trans (congrFun (mb.trans ma) j),out⟩

end XYSort.RAM.Bins
end

-- Solutions.BinLoop
section
namespace XYSort.RAM.Bins
open MS GapQueries Endpt Finset
variable {M n m : ℕ} {e : Fin m → Fin M} {δ : Fin M → ℝ}
    {P : Program} {s z : Data} {U V : Fin M → Cell n} {ε : ℝ}
theorem Front.bump {L : Layout e δ} {k : ℕ} (h : Front n L k s) (B j : ℕ) :
    Front n L k (s.write B 24 j) := ⟨h.1,h.2⟩

def Busy (n : ℕ) (L : Layout e δ) (s : Data) (k : ℕ) (z : Data) :=
  Stable s z ∧ Regs n M m z ∧ Frame s z (220*n^5) (3*n^5) ∧ Front n L k z ∧ Prefix n L k z

variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
set_option maxHeartbeats 950000 in
theorem binLoop_run (sp : Space P n M m) (r : Regs n M m s) (rec : Records s U V e)
    (cap : queryArity*n^2<radix P n) (pert : Perturbation X Y queryArity ε)
    (L : Layout e (gapsAt U V (perturbX X ε) (perturbY Y ε))) (r36 : s.reg 36=0) :
    ∃ t ≤ (queryTime+21)*m+3, ∃ z, Exec P X Y tape (.seq (.const 24 1) binLoop) s t z ∧
      Stable s z ∧ Regs n M m z ∧ Frame s z (220*n^5) (3*n^5) ∧ IndexAt z n L := by
  have size := sp.len.trans sp.rows
  have small := sp.small
  have hn := sp.hn
  have fifth := sp.fifth
  have third := sp.third
  have room := sp.room
  let a := s.write (radix P n) 24 1
  have ea : Exec P X Y tape (.const 24 1) s 1 a := .prim _
  have start : Busy n L s 0 a := ⟨Stable.bump (fun _ _ => rfl : Stable s s) _ _,
    r.bump _ _,fun _ _ => rfl,⟨fun _ => r36,fun _ h => False.elim (by omega)⟩,
    fun _ h => False.elim (by omega)⟩
  obtain ⟨u,z,ez,_,hu,_,_,_,keep,reg,fr,front,out⟩ :=
    exec_range_bounds P X Y (dropTape tape 1) a binStep (Busy n L s) (fun _ => 0)
      (fun _ => queryTime+18) (cur:=24) (last:=35) (one:=1) (base:=1) (m:=m)
      (by decide) (by decide) (by omega) (by omega) (Nat.mod_eq_of_lt (by omega))
      (show s.reg 35=1+m-1 by rw [r.len];omega) r.base.2.1 start (by
        rintro j hj b t cur last unit ⟨k,r',f,head,pre⟩
        have re := rec.move (z:=b) sp (fun i hi => f i (Or.inl hi))
        obtain ⟨v,hv,d,ed,kd,fd,hd,pd⟩ :=
          binStep_run P X Y t b sp r' re cap pert L ⟨j,hj⟩ cur head pre
        exact ⟨v,d,ed,Nat.zero_le _,hv,(kd _ (by decide)).trans cur,(kd _ (by decide)).trans last,
          (kd _ (by decide)).trans unit,(k.trans kd.stable).bump _ _,(r'.keep kd).bump _ _,
          fun i hi => (fd _ hi).trans (f _ hi),hd.bump _ _,pd⟩)
  rw [rangeCost_const,show queryTime+18+3=queryTime+21 by omega] at hu
  exact ⟨1+u,by omega,z,.seq ea ez,keep,reg,fr,Prefix.finish L out front⟩

def Prior (L : Layout e δ) (k b : ℕ) :=
  (k=0 → b=0) ∧ ∀ j : Fin M, j.val+1=k → b=L.bin j

theorem Prior.inheritAt (L : Layout e δ) (t : Fin M) (b : ℕ) (h : Prior L t.val b)
    (ht : t∉listed e) : b=L.bin t := by
  by_cases seen : ∃ j ∈ listed e, j≤t
  · let A := (listed e).filter fun j => j≤t
    have ne : A.Nonempty := by
      obtain ⟨j,hj,le⟩ := seen
      exact ⟨j,mem_filter.mpr ⟨hj,le⟩⟩
    let j := A.max' ne
    obtain ⟨mem,le⟩ := mem_filter.mp (A.max'_mem ne)
    have last (k) (hk : k∈listed e) (lk : k≤t) : k≤j :=
      le_max' A k (mem_filter.mpr ⟨hk,lk⟩)
    have lt : j<t := lt_of_le_of_ne le (fun eq => ht (eq ▸ mem))
    let u : Fin M := ⟨t.val-1,by omega⟩
    have next : u.val+1=t.val := by dsimp only [u];omega
    rw [h.2 u next,←L.inheritBin t j mem le last]
    exact (L.inheritBin u j mem (by omega) (fun k hk lk => last k hk (by omega))).symm
  · rw [L.prefix_zero t seen]
    by_cases z : t.val=0
    · exact h.1 z
    let u : Fin M := ⟨t.val-1,by omega⟩
    have next : u.val+1=t.val := by dsimp only [u];omega
    rw [h.2 u next]
    exact L.prefix_zero u (by rintro ⟨j,hj,le⟩; exact seen ⟨j,hj,by omega⟩)

end XYSort.RAM.Bins
end

-- Solutions.BinTimeline
section
namespace XYSort.RAM.Bins
open MS Finset
variable {M n m : ℕ} {e : Fin m → Fin M} {δ : Fin M → ℝ}
    {P : Program} {s z : Data} {U V : Fin M → Cell n} {ε : ℝ}
theorem IndexAt.move {L : Layout e δ} (o : IndexAt s n L) (sp : Space P n M m)
    (reg : z.reg 36=s.reg 36) (mem : ∀ j<223*n^5, z.mem j=s.mem j) : IndexAt z n L := by
  obtain ⟨_,_,_,_,_,_,_⟩ := sp
  have := L.size
  refine ⟨reg.trans o.count,?_,?_,?_⟩
  · intro i;rw [mem _ (by omega),o.bins]
  · intro b hb;rw [mem _ (by omega),o.start _ hb]
  · intro b hb;rw [mem _ (by omega),o.stop _ hb]

variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
private theorem read_run (sp : Space P n M m) (reg : Regs n M m s)
    (list : ListAt s n e) (t : Fin M) (cur : s.reg 24=1+t.val) :
    ∃ z, Exec P X Y tape (straight readTime) s 4 z ∧ z.mem=s.mem ∧
      (∀ j,j≠26 → j≠27 → z.reg j=s.reg j) ∧
      z.reg 26=s.mem (217*n^5+t.val) ∧ z.reg 27=223*n^5+t.val := by
  obtain ⟨_,_,_,_,_,_,_⟩ := sp
  have sub : (1+t.val+radix P n-1)%radix P n=t.val := by
    rw [show 1+t.val+radix P n-1=t.val+radix P n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  have fit : s.mem (217*n^5+t.val)<radix P n := by
    by_cases h : t∈listed e
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      rw [list.inverse];omega
    · rw [list.absent _ h];omega
  refine ⟨_,straight_exec P X Y readTime tape s,rfl,?_,?_⟩
  · intro j h g;simp only [readTime,calculate,Prim.eval,Data.write,h,g,if_false]
  · simp [readTime,calculate,Prim.eval,Data.write,Op.eval,reg.inv,reg.all,reg.base.2.1,cur,sub,
      Nat.mod_eq_of_lt (show 217*n^5+t.val<radix P n by omega),
      Nat.mod_eq_of_lt (show 223*n^5+t.val<radix P n by omega),Nat.mod_eq_of_lt fit]

private theorem select_run (sp : Space P n M m) (reg : Regs n M m s)
    (L : Layout e δ) (list : ListAt s n e) (o : IndexAt s n L) (t : Fin M)
    (r26 : s.reg 26=s.mem (217*n^5+t.val)) (last : Prior L t.val (s.reg 25)) :
    ∃ u ≤ 5, ∃ z, Exec P X Y tape select s u z ∧ z.mem=s.mem ∧
      (∀ j,j≠25 → j≠26 → z.reg j=s.reg j) ∧ z.reg 25=L.bin t := by
  obtain ⟨_,_,_,_,_,_,_⟩ := sp
  have zero := reg.base.2.2
  by_cases ht : t∈listed e
  · obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    have size := (L.lt i).trans_le L.size
    rw [list.inverse] at r26
    have sub : (1+i.val+radix P n-1)%radix P n=i.val := by
      rw [show 1+i.val+radix P n-1=i.val+radix P n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    refine ⟨5,le_rfl,_,.ifFalse (by omega) (straight_exec P X Y update (dropTape tape 1) s),rfl,?_,?_⟩
    · intro j h g;simp only [update,calculate,Prim.eval,Data.write,h,g,if_false]
    · change _=L.idx i
      simp [update,calculate,Prim.eval,Data.write,Op.eval,reg.bins,reg.base.2.1,r26,sub,
        Nat.mod_eq_of_lt (show 220*n^5+i.val<radix P n by omega),o.bins,
        Nat.mod_eq_of_lt (show L.idx i<radix P n by omega)]
  · rw [list.absent _ ht] at r26
    exact ⟨1,by decide,s,.ifTrue (by omega) .skip,rfl,fun _ _ _ => rfl,Prior.inheritAt L t _ last ht⟩

theorem timeStep_run (sp : Space P n M m) (reg : Regs n M m s)
    (L : Layout e δ) (list : ListAt s n e) (o : IndexAt s n L) (t : Fin M)
    (cur : s.reg 24=1+t.val) (last : Prior L t.val (s.reg 25)) :
    ∃ u ≤ 10, ∃ z, Exec P X Y tape timeStep s u z ∧ Keep s z ∧ z.reg 36=s.reg 36 ∧
      z.reg 25=L.bin t ∧ ∀ j, z.mem j=if j=223*n^5+t.val then L.bin t else s.mem j := by
  obtain ⟨a,ea,ma,sa,r26,r27⟩ := read_run P X Y tape s sp reg list t cur
  have ka : Keep s a := fun j hj => sa _ (by omega) (by omega)
  have l := list.move (z:=a) sp (fun j _ _ => congrFun ma j)
  have idx := o.move (z:=a) sp (sa _ (by decide) (by decide)) (fun j _ => congrFun ma j)
  obtain ⟨u,hu,b,eb,mb,sb,bt⟩ := select_run P X Y (dropTape tape 4) a sp (reg.keep ka)
    L l idx t (by rw [ma];exact r26) (by rw [sa _ (by decide) (by decide)];exact last)
  have kb : Keep a b := fun j hj => sb _ (by omega) (by omega)
  refine ⟨4+(u+1),by omega,_,.seq ea (.seq eb (.prim (.store 27 25))),ka.trans kb,
    (sb _ (by decide) (by decide)).trans (sa _ (by decide) (by decide)),bt,?_⟩
  intro j
  simp only [Prim.eval,Data.store,sb 27 (by decide) (by decide),r27,bt,mb,ma]

set_option maxHeartbeats 1000000 in
theorem timeline_run (sp : Space P n M m) (reg : Regs n M m s)
    (L : Layout e δ) (list : ListAt s n e) (o : IndexAt s n L) :
    ∃ u ≤ 13*M+4, ∃ z, Exec P X Y tape timeline s u z ∧ Stable s z ∧ z.reg 36=s.reg 36 ∧
      Frame s z (223*n^5) (n^5) ∧ ∀ t, z.mem (223*n^5+t.val)=L.bin t := by
  let a := calculate P X Y tape s [.const 24 1,.const 25 0]
  have ea : Exec P X Y tape (straight [.const 24 1,.const 25 0]) s 2 a :=
    straight_exec P X Y [.const 24 1,.const 25 0] tape s
  have stay (j : ℕ) (h : j≠24) (g : j≠25) : a.reg j=s.reg j := by
    simp only [a,calculate,Prim.eval,Data.write,h,g,if_false]
  let I (k : ℕ) (b : Data) := Stable s b ∧ Regs n M m b ∧ b.reg 36=s.reg 36 ∧
    Frame s b (223*n^5) (n^5) ∧ Prior L k (b.reg 25) ∧
    ∀ t : Fin M, t.val<k → b.mem (223*n^5+t.val)=L.bin t
  have start : I 0 a :=
    ⟨fun j hj => stay _ (by omega) (by omega),reg.move (fun j hj => stay _ (by omega) (by omega)),
      rfl,fun _ _ => rfl,⟨fun _ => Nat.zero_mod _,fun _ h => False.elim (by omega)⟩,
      fun _ h => False.elim (by omega)⟩
  have rad := sp.room
  have size := sp.rows
  have small := sp.small
  have hn := sp.hn
  have fifth := sp.fifth
  have third := sp.third
  obtain ⟨u,z,ez,_,hu,_,_,_,k,_,r36,fr,_,out⟩ :=
    exec_range_bounds P X Y (dropTape tape 2) a timeStep I (fun _ => 0) (fun _ => 10)
      (cur:=24) (last:=34) (one:=1) (base:=1) (m:=M) (by decide) (by decide) (by omega)
      (by omega) (Nat.mod_eq_of_lt (by omega)) (show s.reg 34=1+M-1 by rw [reg.rows];omega)
      reg.base.2.1 start (by
        rintro j hj b t c l unit ⟨keep,r,rb,f,prev,pre⟩
        have li := list.move (z:=b) sp (fun x _ h => f _ (by omega))
        have ix := o.move sp rb (fun x h => f _ (Or.inl h))
        obtain ⟨v,hv,d,ed,kd,d36,d25,md⟩ := timeStep_run P X Y t b sp r L li ix ⟨j,hj⟩ c prev
        dsimp only at md
        refine ⟨v,d,ed,Nat.zero_le _,hv,(kd _ (by decide)).trans c,(kd _ (by decide)).trans l,
          (kd _ (by decide)).trans unit,(keep.trans kd.stable).bump _ _,(r.keep kd).bump _ _,
          d36.trans rb,?_,⟨by omega,?_⟩,?_⟩
        · intro x hx
          change d.mem x=_
          rw [md,if_neg (by omega),f _ hx]
        · intro i hi
          have eq : i=⟨j,hj⟩ := Fin.ext (show i.val=j by omega)
          rw [eq];exact d25
        · intro i hi
          change d.mem _=_
          rw [md]
          split
          · have eq : i=⟨j,hj⟩ := Fin.ext (show i.val=j by omega)
            rw [eq]
          · exact pre _ (by omega))
  rw [rangeCost_const] at hu
  exact ⟨2+u,by omega,z,.seq ea ez,k,r36,fr,fun t => out _ t.isLt⟩

end XYSort.RAM.Bins
end

-- Solutions.BinMachine
section
namespace XYSort.RAM.Bins
open MS GapQueries Endpt
variable {M n m : ℕ} {e : Fin m → Fin M} {δ : Fin M → ℝ} {s z : Data}
    {U V : Fin M → Cell n} {ε : ℝ} {tag : Fin M → Fin (matchingCount n)}
def Outside (n : ℕ) (s z : Data) :=
  ∀ j, (j<214*n^5 ∨ 215*n^5≤j) → (j<219*n^5 ∨ 224*n^5≤j) → z.mem j=s.mem j

theorem Outside.list {P : Program} (h : Outside n s z)
    (sp : Space P n M m) (l : ListAt s n e) : ListAt z n e :=
  l.move sp (fun j lo hi => h _ (by omega) (by omega))

theorem Stable.base (h : Stable s z) (b : Base n s) : Base n z :=
  ⟨(h _ (by decide)).trans b.1,(h _ (by decide)).trans b.2.1,(h _ (by decide)).trans b.2.2⟩

variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
set_option maxHeartbeats 1400000 in
theorem run_layout (sp : Space P n M m) (base : Base n s) (rows : s.reg 34=M) (len : s.reg 35=m)
    (links : Gap.Links s tag U V) (list : ListAt s n e)
    (cap : queryArity*n^2<radix P n) (pert : Perturbation X Y queryArity ε)
    (L : Layout e (gapsAt U V (perturbX X ε) (perturbY Y ε))) :
    ∃ t≤cost*n^2, ∃ z, Exec P X Y tape cmd s t z ∧
      Stable s z ∧ Outside n s z ∧ Output z U V e L := by
  obtain ⟨a,ea,sa,ma,r,cur,init⟩ := setup_run P X Y tape s sp base len rows
  have hn := sp.hn
  have sz := sp.rows
  have size := sp.len.trans sz
  have small := sp.small
  have li := Request.links_move (z:=a) links sz (by omega) (fun j _ => congrFun ma j)
  have ls := list.move (z:=a) sp (fun j _ _ => congrFun ma j)
  let ta := dropTape tape 25
  obtain ⟨b,eb,sb,rb,b36,fb,rec⟩ := build_run P X Y ta a sp r li ls cur init
  let tb := dropTape ta (21*m+2)
  obtain ⟨t,ht,c,ec,sc,rc,fc,ix⟩ := binLoop_run P X Y tb b sp rb rec cap pert L b36
  have lc := ls.move (z:=c) sp (fun j low high =>
    (fc j (by omega)).trans (fb j (by omega) (by omega)))
  obtain ⟨u,hu,z,ez,k,eq,f,all⟩ := timeline_run P X Y (dropTape tb t) c sp rc L lc ix
  refine ⟨25+(21*m+2+(t+u)),?_,z,.seq ea (.seq eb (.seq ec ez)),((sa.trans sb).trans sc).trans k,
    ?_,rec.move sp (fun j hj => (f _ (by omega)).trans (fc _ (Or.inl hj))),
    ix.move sp eq (fun j hj => f _ (Or.inl hj)),all⟩
  · have := Nat.mul_le_mul_left (queryTime+21) size
    unfold cost
    rw [Nat.add_mul (queryTime) 21,Nat.add_mul (queryTime) 21] at this
    rw [Nat.add_mul (queryTime) 21] at ht
    rw [Nat.add_mul]
    omega
  · intro j hj gi
    exact (f _ (by omega)).trans ((fc _ (by omega)).trans
      ((fb _ hj (by omega)).trans (congrFun ma _)))

end XYSort.RAM.Bins
end

-- Solutions.DigitVote
section
namespace XYSort.RAM.Paths
open GapQueries MS Endpt
variable {n m t : ℕ} {X Y : Fin n → ℝ} {P : Program} {s z u : Data}
namespace Context
variable (C : Context P X Y m t)
noncomputable def valAt :=
  residual (gapsAt C.U C.V (perturbX X C.ε) (perturbY Y C.ε)) C.rep t

def Readable (s : Data) := Stored (radix P n) s C.U C.V C.addr C.rep t

theorem readable_copy {C : Context P X Y m t} (h : C.Readable s) (mem : z.mem=s.mem) :
    C.Readable z := ⟨h.room,h.size,by rw [mem];exact h.first,by rw [mem];exact h.second,
      by intro i hi j;rw [mem,h.link i hi]⟩

end Context
def Clean (s z : Data) := z.mem=s.mem ∧
  ∀ j, j < 100 → (j < 2 ∨ j=9 ∨ 13 ≤ j) → z.reg j=s.reg j

theorem Clean.base (k : Clean s z) (b : Base n s) : Base n z := by
  exact ⟨(k.2 0 (by decide) (by decide)).trans b.1,(k.2 1 (by decide) (by decide)).trans b.2.1,
    (k.2 9 (by decide) (by decide)).trans b.2.2⟩

theorem vote_flags {x y w : ℕ} (hx : x < 40) (hy : y < 40) (hw : w < 40) :
    ClockSafe (vote t x y w) ∧ ClockDeterministic (vote t x y w) := by
  refine ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(midpoint_flags _).1⟩,
    Bool.and_eq_true_iff.mpr ⟨?_,(midpoint_flags _).2⟩⟩
  simp [straight,setThree,Cmd.clockDeterministic,Prim.clockDeterministic,clockOrdinary]
  omega

set_option maxHeartbeats 700000 in
theorem vote_run (C : Context P X Y m t) (tape : ℕ → Fin (radix P n))
    (base : Base n s) (read : C.Readable s) {x y w : ℕ}
    (_hx : 13≤x) (hy : 13≤y) (hw : 13≤w)
    {i l u : Fin m} (rx : s.reg x=C.addr i) (ry : s.reg y=C.addr l) (rw' : s.reg w=C.addr u) :
    ∃ z, Exec P X Y tape (vote t x y w) s (queryCost t) z ∧ Clean s z ∧
      (z.reg 7=0 ↔ C.valAt l + C.valAt u < C.valAt i + C.valAt i) := by
  let a := calculate P X Y tape s (setThree x y w)
  have first : Exec P X Y tape (straight (setThree x y w)) s 3 a :=
    straight_exec P X Y _ _ _
  have keep : Clean s a := by
    refine ⟨rfl,?_⟩
    intro j _ h
    simp [a,setThree,calculate,Prim.eval,Data.write,show j≠10 by omega,
      show j≠11 by omega,show j≠12 by omega]
  have r : a.reg 10=C.addr i ∧ a.reg 11=C.addr l ∧ a.reg 12=C.addr u := by
    have := read.room i
    have := read.room l
    have := read.room u
    simp [a,setThree,calculate,Prim.eval,Data.write,Op.eval,show y≠10 by omega,
      show w≠10 by omega,show w≠11 by omega,base.2.2,rx,ry,rw',
      Nat.mod_eq_of_lt (by omega : C.addr i < radix P n),
      Nat.mod_eq_of_lt (by omega : C.addr l < radix P n),
      Nat.mod_eq_of_lt (by omega : C.addr u < radix P n)]
  obtain ⟨z,ez,mem,k,ans⟩ := midpoint_run P X Y (dropTape tape 3) a (keep.base base)
    C.hn C.cap C.pert C.ht (Context.readable_copy read keep.1) i l u r.1 r.2.1 r.2.2
  exact ⟨z,.seq first ez,⟨mem.trans keep.1,fun j hj h =>
    (k _ hj (by omega)).trans (keep.2 j hj h)⟩,ans⟩

theorem contest_run (C : Context P X Y m t) (tape : ℕ → Fin (radix P n))
    (base : Base n s) (read : C.Readable s) {i j : Fin m}
    (a : s.reg 13=C.addr i) (b : s.reg 14=C.addr j) (hi : Bool) :
    ∃ z, Exec P X Y tape (contest t hi) s (queryCost t) z ∧ Clean s z ∧
      (z.reg 7=0 ↔ better hi (C.valAt i) (C.valAt j)) := by
  cases hi
  · obtain ⟨z,run,keep,h⟩ := vote_run C tape base read (by decide) (by decide) (by decide) a b b
    refine ⟨z,run,keep,?_⟩
    rw [h];simp [better];constructor <;> intro hh <;> linarith
  · obtain ⟨z,run,keep,h⟩ := vote_run C tape base read (by decide) (by decide) (by decide) b a a
    refine ⟨z,run,keep,?_⟩
    rw [h];simp [better];constructor <;> intro hh <;> linarith

end XYSort.RAM.Paths
end

-- Solutions.DigitPeak
section
namespace XYSort.RAM.Paths
open MS
variable {n m t : ℕ} {P : Program} {X Y : Fin n → ℝ} {s z : Data}
  {C : Context P X Y m t} {S : Set (Fin m)} {hi : Bool} {v : ℕ}
def Peak (C : Context P X Y m t) (hi : Bool) (S : Set (Fin m)) (v : ℕ) :=
  (S=∅ ∧ v=0) ∨ ∃ i ∈ S, v=C.addr i ∧ ∀ j ∈ S, ¬ better hi (C.valAt i) (C.valAt j) ∧ (C.valAt i = C.valAt j → i ≤ j)

theorem Peak.here (h : Peak C hi S v) (e : v=0) (j : Fin m) :
    Peak C hi (insert j S) (C.addr j) := by
  rcases h with ⟨rfl,_⟩|⟨i,_,a,_⟩
  · refine Or.inr ⟨j,by simp,rfl,?_⟩
    intro k hk
    simp at hk
    subst k
    cases hi <;> simp [better]
  · have := C.positive i;omega

theorem update_peak (i j : Fin m) (_mem : i∈S)
    (best : ∀ k ∈ S, ¬ better hi (C.valAt i) (C.valAt k) ∧ (C.valAt i = C.valAt k → i ≤ k))
    (win : better hi (C.valAt i) (C.valAt j)) :
    Peak C hi (insert j S) (C.addr j) := by
  refine Or.inr ⟨j,Set.mem_insert _ _,rfl,?_⟩
  intro k hk
  rcases Set.mem_insert_iff.mp hk with rfl|hk
  · cases hi <;> simp [better]
  · have old := (best k hk).1
    have strict : C.valAt j ≠ C.valAt k := by
      cases hi <;> simp only [better,Bool.false_eq_true,if_false,if_true,not_lt] at old win <;> linarith
    refine ⟨?_, fun e => (strict e).elim⟩
    cases hi <;> simp only [better,Bool.false_eq_true,if_false,if_true,not_lt] at * <;> linarith

theorem keep_peak (i j : Fin m) (mem : i∈S)
    (best : ∀ k ∈ S, ¬ better hi (C.valAt i) (C.valAt k) ∧ (C.valAt i = C.valAt k → i ≤ k))
    (lose : ¬ better hi (C.valAt i) (C.valAt j)) (next : ∀ x ∈ S, x ≤ j) :
    Peak C hi (insert j S) (C.addr i) := by
  refine Or.inr ⟨i,Set.mem_insert_of_mem _ mem,rfl,?_⟩
  intro k hk
  rcases Set.mem_insert_iff.mp hk with rfl|hk
  · exact ⟨lose,fun _ => next i mem⟩
  · exact best k hk

theorem take_flags (t : ℕ) (hi : Bool) :
    ClockSafe (takeCandidate t hi) ∧ ClockDeterministic (takeCandidate t hi) := by
  have h : ClockSafe (contest t hi) ∧ ClockDeterministic (contest t hi) := by
    cases hi <;> exact vote_flags (by decide) (by decide) (by decide)
  exact ⟨Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨h.1,rfl⟩⟩,
    Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr
      ⟨rfl,Bool.and_eq_true_iff.mpr ⟨h.2,rfl⟩⟩⟩⟩

def KeptVars (s z : Data) :=
  z.mem=s.mem ∧ ∀ j, j<100 → (j<2 ∨ j=9 ∨ 14≤j) → z.reg j=s.reg j

set_option maxHeartbeats 850000 in
theorem take_run (tape : ℕ → Fin (radix P n)) (base : Base n s) (read : C.Readable s)
    (peak : Peak C hi S (s.reg 13)) {j : Fin m} (src : s.reg 14=C.addr j) (next : ∀ x ∈ S, x ≤ j) :
    ∃ v ≤ queryCost t+4, ∃ z, Exec P X Y tape (takeCandidate t hi) s v z ∧ KeptVars s z ∧
      Peak C hi (insert j S) (z.reg 13) := by
  have room : C.addr j < radix P n := by have := read.room j;omega
  have r9 := base.2.2
  by_cases h : s.reg 13=0
  · refine ⟨2,by omega,_,.ifTrue (by omega) (.prim (.bin 13 .add 14 9)),
      ⟨rfl,fun k _ hk => if_neg (by omega)⟩,?_⟩
    change Peak C hi _ ((s.reg 14 + s.reg 9)%radix P n)
    rw [r9,src,add_zero,Nat.mod_eq_of_lt room]
    exact peak.here h j
  obtain ⟨i,mem,old,best⟩ := peak.resolve_left (fun a => h a.2)
  obtain ⟨z,run,keep,key⟩ := contest_run C (dropTape tape 1) base read old src hi
  have z9 := (keep.2 9 (by decide) (by decide)).trans r9
  have z14 := (keep.2 14 (by decide) (by decide)).trans src
  by_cases fire : z.reg 7=0
  · refine ⟨1+(queryCost t+2)+1,by omega,_,
      .ifFalse (by omega) (.seq run (.ifTrue (by omega) (.prim (.bin 13 .add 14 9)))),
      ⟨keep.1,fun k hk h' => Eq.trans (if_neg (show k≠13 by omega)) (keep.2 k hk (by omega))⟩,?_⟩
    change Peak C hi _ ((z.reg 14 + z.reg 9)%radix P n)
    rw [z14,z9,add_zero,Nat.mod_eq_of_lt room]
    exact update_peak i j mem best (key.mp fire)
  · refine ⟨1+(queryCost t+2)+1,by omega,z,
      .ifFalse (by omega) (.seq run (.ifFalse (by omega) .skip)),
      ⟨keep.1,fun k hk h' => keep.2 k hk (by omega)⟩,?_⟩
    rw [keep.2 13 (by decide) (by decide),old]
    exact keep_peak i j mem best (mt key.mpr fire) next

end XYSort.RAM.Paths
end

-- Solutions.DigitRange
section
namespace XYSort.RAM.Paths
open MS
variable {n m t a k : ℕ} {P : Program} {X Y : Fin n → ℝ} {s z : Data}
  {C : Context P X Y m t} {f : Fin m → ℕ} {hi : Bool} {i : Fin m}
structure View (C : Context P X Y m t) (a : ℕ) (f : Fin m → ℕ) (s : Data) : Prop where
  read : C.Readable s
  room : a+m+m < radix P n
  tags : ∀ j, f j < radix P n
  atLabel : ∀ j, s.mem (a+j.val)=f j
  atPtr : ∀ j : Fin m, s.mem (a+j.val+m)=C.addr j

theorem View.copy (v : View C a f s) (e : z.mem=s.mem) : View C a f z :=
  ⟨Context.readable_copy v.read e,v.room,v.tags,fun j => (congrFun e _).trans (v.atLabel j),
    fun j => (congrFun e _).trans (v.atPtr j)⟩

theorem hit_flags {c : Cmd} (h : ClockSafe c ∧ ClockDeterministic c) :
    ClockSafe (hitOnly c) ∧ ClockDeterministic (hitOnly c) :=
  ⟨Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨h.1,rfl⟩,rfl⟩⟩,
    Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨h.2,rfl⟩⟩,rfl⟩⟩⟩⟩

theorem peak_flags : ClockSafe (peakStep t hi) ∧ ClockDeterministic (peakStep t hi) :=
  hit_flags ⟨Bool.and_eq_true_iff.mpr ⟨rfl,(take_flags t hi).1⟩,
    Bool.and_eq_true_iff.mpr ⟨rfl,(take_flags t hi).2⟩⟩

theorem hit_skip (v : View C a f s) (tape : ℕ → Fin (radix P n)) (c : Cmd)
    (cur : s.reg 18=a+i.val) (miss : f i≠s.reg 16) :
    ∃ u ≤ 4, ∃ y, Exec P X Y tape (hitOnly c) s u y ∧ y.mem=s.mem ∧
      ∀ j, j≠8 → y.reg j=s.reg j := by
  let y := s.write (radix P n) 8 (s.mem (s.reg 18))
  have y8 : y.reg 8=f i := by
    simp [y,Data.write,cur,v.atLabel,Nat.mod_eq_of_lt (v.tags i)]
  have y16 : y.reg 16=s.reg 16 := rfl
  have first : Exec P X Y tape (.load 8 18) s 1 y := .prim _
  by_cases cmp : y.reg 8≤y.reg 16
  · exact ⟨4,le_rfl,y,.seq first (.ifTrue cmp (.ifFalse (by omega) .skip)),rfl,
      fun _ h => if_neg h⟩
  · exact ⟨3,by decide,y,.seq first (.ifFalse cmp .skip),rfl,fun _ h => if_neg h⟩

def prefetch (B : ℕ) (s : Data) :=
  ((s.write B 8 (s.mem (s.reg 18))).write B 14 (s.reg 18+s.reg 17)).write B 14
    (s.mem ((s.reg 18+s.reg 17)%B))

theorem prefetch_run (v : View C a f s) (tape : ℕ → Fin (radix P n)) {c : Cmd} {p : ℕ}
    (cur : s.reg 18=a+i.val) (hit : f i=s.reg 16)
    (body : Exec P X Y (dropTape (dropTape (dropTape (dropTape tape 1) 1) 1) 2)
      c (prefetch (radix P n) s) p z) :
    Exec P X Y tape (hitOnly (.seq getPtr c)) s (1+(1+(1+(2+p)))) z := by
  let y := s.write (radix P n) 8 (s.mem (s.reg 18))
  have y8 : y.reg 8=f i := by
    simp [y,Data.write,cur,v.atLabel,Nat.mod_eq_of_lt (v.tags i)]
  have eq : y.reg 8=y.reg 16 := y8.trans hit
  exact .seq (show Exec P X Y tape (.load 8 18) s 1 y from .prim _)
    (.ifTrue eq.le (.ifTrue eq.ge (.seq (.seq (.prim (.bin 14 .add 18 17))
      (.prim (.load 14 14))) body)))

theorem prefetch_addr (v : View C a f s) (cur : s.reg 18=a+i.val) (size : s.reg 17=m) :
    (prefetch (radix P n) s).reg 14=C.addr i := by
  have h := v.read.room i
  have r := v.room
  simp [prefetch,Data.write,cur,size,Nat.mod_eq_of_lt (by omega : a+i.val+m < radix P n),
    v.atPtr,Nat.mod_eq_of_lt (by omega : C.addr i < radix P n)]

def seen (f : Fin m → ℕ) (k j : ℕ) : Set (Fin m) := {i | i.val<j ∧ f i=k}

theorem seen_hit (e : f i=k) : seen f k (i.val+1) = insert i (seen f k i.val) := by
  ext j
  simp only [seen,Set.mem_ofPred_eq,Set.mem_insert_iff]
  by_cases h : j=i
  · subst j;simp [e]
  · have : j.val≠i.val := mt Fin.ext h
    omega

theorem seen_miss (e : f i≠k) : seen f k (i.val+1) = seen f k i.val := by
  ext j
  simp only [seen,Set.mem_ofPred_eq]
  by_cases h : j=i
  · subst j;simp [e]
  · have : j.val≠i.val := mt Fin.ext h
    omega

def Preserve (s z : Data) :=
  z.mem=s.mem ∧ ∀ j, j < 100 → (j<2 ∨ j=9 ∨ 15≤j) → z.reg j=s.reg j

theorem peak_step (v : View C a f s) (tape : ℕ → Fin (radix P n))
    (base : Base n s) (cur : s.reg 18=a+i.val) (size : s.reg 17=m)
    (key : s.reg 16=k) (h : Peak C hi (seen f k i.val) (s.reg 13)) :
    ∃ u ≤ queryCost t+9, ∃ z, Exec P X Y tape (peakStep t hi) s u z ∧ Preserve s z ∧
      Peak C hi (seen f k (i.val+1)) (z.reg 13) := by
  by_cases e : f i=k
  · let y := prefetch (radix P n) s
    let w := dropTape (dropTape (dropTape (dropTape tape 1) 1) 1) 2
    obtain ⟨p,hp,z,run,keep,new⟩ := take_run w (s:=y) (show Base n y from base)
      (show C.Readable y from Context.readable_copy v.read rfl) h (prefetch_addr v cur size) (fun _ hx => Fin.le_of_lt hx.1)
    refine ⟨_,?_,z,prefetch_run v tape cur (e.trans key.symm) run,⟨keep.1,?_⟩,?_⟩
    · omega
    · intro j hj h'
      rw [keep.2 _ hj (by omega)]
      simp [y,prefetch,Data.write,show j≠14 by omega,show j≠8 by omega]
    · rw [seen_hit e];exact new
  · obtain ⟨u,hu,y,ey,mem,r⟩ := hit_skip v tape (.seq getPtr (takeCandidate t hi)) cur (by omega)
    refine ⟨u,by omega,y,ey,⟨mem,fun j _ h' => r j (by omega)⟩,?_⟩
    rw [seen_miss e,r 13 (by decide)]; exact h

end XYSort.RAM.Paths
end

-- Solutions.DigitScan
section
namespace XYSort.RAM.Paths
open MS
variable {n m t a k : ℕ} {P : Program} {X Y : Fin n → ℝ} {s z : Data}
  {C : Context P X Y m t} {f : Fin m → ℕ} {hi : Bool}
def peakTime (t m : ℕ) := (queryCost t+12)*m+2

def Hold (s z : Data) := z.mem=s.mem ∧
  ∀ j, j<100 → (j<2 ∨ j=9 ∨ 15≤j) → j≠18 → z.reg j=s.reg j

theorem Hold.base (k : Hold s z) (b : Base n s) : Base n z :=
  ⟨(k.2 0 (by decide) (by decide) (by decide)).trans b.1,
   (k.2 1 (by decide) (by decide) (by decide)).trans b.2.1,
   (k.2 9 (by decide) (by decide) (by decide)).trans b.2.2⟩

theorem peakLoop_flags : ClockSafe (peakLoop t hi) ∧ ClockDeterministic (peakLoop t hi) :=
  ⟨Bool.and_eq_true_iff.mpr ⟨peak_flags.1,rfl⟩,
   Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨peak_flags.2,rfl⟩⟩⟩

set_option maxHeartbeats 1000000 in
theorem peak_loop (v : View C a f s) (tape : ℕ → Fin (radix P n))
    (base : Base n s) (ha : 0<a) (size : s.reg 17=m)
    (cur : s.reg 18=a) (last : s.reg 19=a+m-1)
    (key : s.reg 16=k) (init : s.reg 13=0) (hi : Bool) :
    ∃ u ≤ peakTime t m, ∃ z, Exec P X Y tape (peakLoop t hi) s u z ∧ Hold s z ∧
      Peak C hi {i | f i=k} (z.reg 13) := by
  let I := fun j b => Hold s b ∧ Peak C hi (seen f k j) (b.reg 13)
  have start : I 0 s := ⟨⟨rfl,fun _ _ _ _ => rfl⟩,Or.inl ⟨by ext;simp [seen],init⟩⟩
  have room := v.room
  obtain ⟨u,z,run,_,bound,_,_,_,keep,new⟩ := exec_range_bounds (cur:=18) (last:=19) (one:=1)
    (base:=a) (m:=m) P X Y tape s (peakStep t hi) I (fun _ => 0) (fun _ => queryCost t+9)
    (by decide) (by decide) (by omega) (by omega) cur last base.2.1 start (by
      intro j hj b w now stop one inv
      have h := inv.1
      obtain ⟨p,hp,y,ey,ky,best⟩ := peak_step (i:=⟨j,hj⟩) (v.copy h.1) w
        (h.base base) now ((h.2 17 (by decide) (by decide) (by decide)).trans size)
        ((h.2 16 (by decide) (by decide) (by decide)).trans key) inv.2
      refine ⟨p,y,ey,Nat.zero_le _,hp,(ky.2 18 (by decide) (by decide)).trans now,
        (ky.2 19 (by decide) (by decide)).trans stop,(ky.2 1 (by decide) (by decide)).trans one,
        ⟨ky.1.trans h.1,fun l hl ok diff => ?_⟩,best⟩
      exact Eq.trans (if_neg diff) ((ky.2 l hl ok).trans (h.2 l hl ok diff)))
  rw [rangeCost_const] at bound
  have eq : seen f k m = {i | f i=k} := by ext i; simp [seen]
  rw [eq] at new
  exact ⟨u,bound,z,run,keep,new⟩

end XYSort.RAM.Paths
end

-- Solutions.DigitLimits
section
namespace XYSort.RAM.Paths
open MS
variable {n m t a k : ℕ} {P : Program} {X Y : Fin n → ℝ} {s z : Data}
  {C : Context P X Y m t} {f : Fin m → ℕ}
theorem reset_flags (hi : Bool) :
    ClockSafe (reset t hi) ∧ ClockDeterministic (reset t hi) :=
  ⟨Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨rfl,peakLoop_flags.1⟩⟩,
   Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨rfl,peakLoop_flags.2⟩⟩⟩

theorem limits_flags : ClockSafe (limits t) ∧ ClockDeterministic (limits t) :=
  ⟨Bool.and_eq_true_iff.mpr ⟨(reset_flags false).1,Bool.and_eq_true_iff.mpr
    ⟨rfl,(reset_flags true).1⟩⟩,Bool.and_eq_true_iff.mpr ⟨(reset_flags false).2,
      Bool.and_eq_true_iff.mpr ⟨rfl,(reset_flags true).2⟩⟩⟩

structure Params (a m k : ℕ) (s : Data) : Prop where
  start : s.reg 20=a
  last : s.reg 19=a+m-1
  size : s.reg 17=m
  key : s.reg 16=k

theorem reset_run (v : View C a f s) (tape : ℕ → Fin (radix P n))
    (base : Base n s) (ha : 0<a) (p : Params a m k s) (hi : Bool) :
    ∃ u ≤ peakTime t m+2, ∃ z, Exec P X Y tape (reset t hi) s u z ∧ Hold s z ∧
      Peak C hi {i | f i=k} (z.reg 13) := by
  let b := (s.write (radix P n) 18 (s.reg 20+s.reg 9)).write (radix P n) 13 0
  have room := v.room
  have cur : b.reg 18=a := by simp [b,Data.write,p.start,base.2.2,Nat.mod_eq_of_lt (by omega : a<radix P n)]
  obtain ⟨u,hu,y,run,keep,peak⟩ := peak_loop (s:=b) (v.copy rfl)
    (dropTape (dropTape tape 1) 1) base ha p.size cur p.last p.key (Nat.zero_mod _) hi
  refine ⟨1+(1+u),by omega,y,.seq (.prim (.bin 18 .add 20 9)) (.seq (.prim (.const 13 0)) run),
    ⟨keep.1,?_⟩,peak⟩
  intro j hj ok diff
  rw [keep.2 j hj ok diff]
  simp [b,Data.write,diff,show j≠13 by omega]

def Fixed (s z : Data) := ∀ j, j<100 → (j<2 ∨ j=9 ∨ 16≤j) → j≠18 → z.reg j=s.reg j

theorem Fixed.params (h : Fixed s z) (p : Params a m k s) : Params a m k z :=
  ⟨(h 20 (by decide) (by decide) (by decide)).trans p.start,
   (h 19 (by decide) (by decide) (by decide)).trans p.last,
   (h 17 (by decide) (by decide) (by decide)).trans p.size,
   (h 16 (by decide) (by decide) (by decide)).trans p.key⟩

theorem Fixed.base (h : Fixed s z) (b : Base n s) : Base n z :=
  ⟨(h 0 (by decide) (by decide) (by decide)).trans b.1,
   (h 1 (by decide) (by decide) (by decide)).trans b.2.1,
   (h 9 (by decide) (by decide) (by decide)).trans b.2.2⟩

theorem limits_run (v : View C a f s) (tape : ℕ → Fin (radix P n))
    (base : Base n s) (ha : 0<a) (p : Params a m k s) :
    ∃ u ≤ 2*peakTime t m+5, ∃ z, Exec P X Y tape (limits t) s u z ∧
      z.mem=s.mem ∧ Fixed s z ∧ Peak C false {i | f i=k} (z.reg 15) ∧
        Peak C true {i | f i=k} (z.reg 13) := by
  obtain ⟨u,hu,y,ey,keep,lo⟩ := reset_run v tape base ha p false
  let b := y.write (radix P n) 15 (y.reg 13+y.reg 9)
  have fit : y.reg 13 < radix P n := by
    rcases lo with ⟨_,h⟩|⟨i,_,h,_⟩
    · rw [h];exact radix_pos _ _
    · have := v.read.room i;omega
  have r15 : b.reg 15=y.reg 13 := by
    simp [b,Data.write,(keep.base base).2.2,Nat.mod_eq_of_lt fit]
  have hold : Fixed s b := by
    intro j hj ok diff
    exact Eq.trans (if_neg (by omega : j≠15)) (keep.2 j hj (by omega) diff)
  obtain ⟨r,hr,z,ez,hz,top⟩ := reset_run (s:=b) (v.copy keep.1)
    (dropTape (dropTape tape u) 1) (hold.base base) ha (hold.params p) true
  refine ⟨u+(1+r),by omega,z,.seq ey (.seq (.prim (.bin 15 .add 13 9)) ez),
    hz.1.trans keep.1,fun j hj ok diff => (hz.2 j hj (by omega) diff).trans (hold j hj ok diff),?_,top⟩
  rw [hz.2 15 (by decide) (by decide) (by decide),r15]
  exact lo

end XYSort.RAM.Paths
end

-- Solutions.DigitChild
section
namespace XYSort.RAM.Paths
open MS
variable {n m t a k K : ℕ} {P : Program} {X Y : Fin n → ℝ} {s z : Data}
  {C : Context P X Y m t} {f : Fin m → ℕ} {i : Fin m}
structure Extremes (C : Context P X Y m t) (f : Fin m → ℕ) (k : ℕ) where
  lo : ℕ
  high : ℕ
  low : Peak C false {i | f i=k} lo
  top : Peak C true {i | f i=k} high

noncomputable def valueOf (C : Context P X Y m t) (x : ℕ) :=
  open Classical in
  if h : ∃ i, C.addr i=x then C.valAt h.choose else 0

theorem at_addr (inj : Function.Injective C.addr) (j : Fin m) :
    valueOf C (C.addr j) = C.valAt j := by
  unfold valueOf
  rw [dif_pos (show ∃ i, C.addr i=C.addr j from ⟨j,rfl⟩)]
  exact congrArg C.valAt (inj (Classical.choose_spec (show ∃ i, C.addr i=C.addr j from ⟨j,rfl⟩)))

noncomputable def Extremes.child (e : Extremes C f k) (K : ℕ) (i : Fin m) :=
  if K ≤ k then e.lo
  else if valueOf C e.lo + valueOf C e.high < C.valAt i + C.valAt i then k+k+1 else k+k

theorem Extremes.resolve (e : Extremes C f k) (h : f i=k) :
    ∃ l u : Fin m, e.lo=C.addr l ∧ e.high=C.addr u ∧ f l=k ∧ f u=k ∧
      ∀ j, f j=k → C.valAt l ≤ C.valAt j ∧ C.valAt j ≤ C.valAt u := by
  have ne : {i | f i=k} ≠ (∅ : Set (Fin m)) := Set.nonempty_iff_ne_empty.mp ⟨i,h⟩
  obtain ⟨l,hl,low,lo⟩ := e.low.resolve_left (fun x => ne x.1)
  obtain ⟨u,hu,top,up⟩ := e.top.resolve_left (fun x => ne x.1)
  exact ⟨l,u,low,top,hl,hu,fun j hj => ⟨le_of_not_gt (lo j hj).1,le_of_not_gt (up j hj).1⟩⟩

theorem branch_flags : ClockSafe (branchCmd t) ∧ ClockDeterministic (branchCmd t) := by
  have h := vote_flags (t:=t) (x:=14) (y:=15) (w:=13) (by decide) (by decide) (by decide)
  exact ⟨Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨h.1,rfl⟩⟩,
    Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr
      ⟨h.2,rfl⟩⟩⟩⟩

set_option maxHeartbeats 1000000 in
theorem branch_run (tape : ℕ → Fin (radix P n)) (base : Base n s) (read : C.Readable s)
    (inj : Function.Injective C.addr) (e : Extremes C f k) (hit : f i=k)
    (x : s.reg 14=C.addr i) (l : s.reg 15=e.lo) (u : s.reg 13=e.high)
    (key : s.reg 16=k) (stop : s.reg 21=K) (space : k+k+1 < radix P n) :
    ∃ r ≤ queryCost t+5, ∃ z, Exec P X Y tape (branchCmd t) s r z ∧ Clean s z ∧
      z.reg 8=e.child K i := by
  obtain ⟨j,b,lo,top,_,_,_⟩ := e.resolve hit
  by_cases leaf : K≤k
  · refine ⟨2,by omega,_,.ifTrue (by omega) (.prim (.bin 8 .add 15 9)),
      ⟨rfl,fun a _ ok => if_neg (by omega)⟩,?_⟩
    change (s.reg 15+s.reg 9)%radix P n=_
    have := read.room j
    rw [Extremes.child,if_pos leaf,base.2.2,l,lo,add_zero,Nat.mod_eq_of_lt (by omega)]
  obtain ⟨y,ey,keep,ans⟩ := vote_run C (dropTape tape 1) base read
    (by decide) (by decide) (by decide) x (l.trans lo) (u.trans top)
  let z := y.write (radix P n) 8 (y.reg 16+y.reg 16)
  have y16 := (keep.2 16 (by decide) (by decide)).trans key
  have z8 : z.reg 8=k+k := by simp [z,Data.write,y16,Nat.mod_eq_of_lt (by omega : k+k < radix P n)]
  have z7 : z.reg 7=y.reg 7 := rfl
  have z9 : z.reg 9=0 := (keep.base base).2.2
  have z1 : z.reg 1=1 := (keep.base base).2.1
  have first : Exec P X Y (dropTape (dropTape tape 1) (queryCost t)) (.bin 8 .add 16 16) y 1 z :=
    .prim _
  have h : Clean s z := ⟨keep.1,fun j hj ok => Eq.trans (if_neg (by omega : j≠8)) (keep.2 j hj ok)⟩
  rw [show e.child K i = (if y.reg 7=0 then k+k+1 else k+k) by
    simp only [Extremes.child,leaf,if_false,lo,top,at_addr inj,ans]]
  by_cases side : y.reg 7=0
  · refine ⟨1+(queryCost t+(1+2))+1,by omega,_,
      .ifFalse (by omega) (.seq ey (.seq first (.ifTrue (by omega) (.prim (.bin 8 .add 8 1))))),
      ⟨h.1,fun j hj ok => Eq.trans (if_neg (by omega : j≠8)) (h.2 j hj ok)⟩,?_⟩
    change (z.reg 8+z.reg 1)%radix P n=_
    rw [z8,z1,if_pos side,Nat.mod_eq_of_lt space]
  · exact ⟨1+(queryCost t+(1+2))+1,by omega,z,
      .ifFalse (by omega) (.seq ey (.seq first (.ifFalse (by omega) .skip))),h,
      by rw [if_neg side,z8]⟩

end XYSort.RAM.Paths
end

-- Solutions.DigitEdit
section
namespace XYSort.RAM.Paths
open MS
variable {n m t a k K : ℕ} {P : Program} {X Y : Fin n → ℝ} {s z : Data}
  {C : Context P X Y m t} {f g : Fin m → ℕ} {i : Fin m}
noncomputable def Extremes.edit (e : Extremes C f k) (K : ℕ) (i : Fin m) :=
  if f i=k then e.child K i else f i

noncomputable def Extremes.progress (e : Extremes C f k) (K j : ℕ) (i : Fin m) :=
  if i.val<j then e.edit K i else f i

theorem Extremes.fits (e : Extremes C f k) (v : View C a f s)
    (space : k+k+1 < radix P n) (K : ℕ) (i : Fin m) :
    e.edit K i < radix P n := by
  by_cases hit : f i=k
  · obtain ⟨l,u,lo,_⟩ := e.resolve hit
    have := v.read.room l
    rw [edit,if_pos hit,child]
    split_ifs <;> omega
  · rw [edit,if_neg hit];exact v.tags i

theorem View.change (v : View C a f s) (frame : Frame s z a m)
    (labels : ∀ j, z.mem (a+j.val)=g j) (fit : ∀ j, g j < radix P n)
    (sep : ∀ i, C.addr i+1+t < a) : View C a g z := by
  have small (i) := sep i
  refine ⟨⟨v.read.room,v.read.size,?_,?_,?_⟩,v.room,fit,labels,?_⟩
  · intro j;rw [frame _ (Or.inl (by have := small j;omega)),v.read.first]
  · intro j;rw [frame _ (Or.inl (by have := small j;omega)),v.read.second]
  · intro j hj l
    rw [frame _ (Or.inl (by have := small l;omega)),v.read.link _ hj]
  · intro j
    rw [frame _ (Or.inr (by omega)),v.atPtr]

theorem edit_flags : ClockSafe (editStep t) ∧ ClockDeterministic (editStep t) :=
  hit_flags ⟨Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨branch_flags.1,rfl⟩⟩,
    Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨branch_flags.2,rfl⟩⟩⟩

def Same (s z : Data) := ∀ j, j < 100 → (j<2 ∨ j=9 ∨ j=13 ∨ 15≤j) → z.reg j=s.reg j

set_option maxHeartbeats 900000 in
theorem edit_step (v : View C a g s) (tape : ℕ → Fin (radix P n))
    (base : Base n s) (cur : s.reg 18=a+i.val) (size : s.reg 17=m)
    (key : s.reg 16=k) (stop : s.reg 21=K) (space : k+k+1 < radix P n)
    (inj : Function.Injective C.addr) (e : Extremes C f k) (old : g i=f i)
    (l : s.reg 15=e.lo) (u : s.reg 13=e.high) :
    ∃ r ≤ queryCost t+11, ∃ z, Exec P X Y tape (editStep t) s r z ∧ Same s z ∧
      ∀ j, z.mem j=if j=a+i.val then e.edit K i else s.mem j := by
  by_cases hit : f i=k
  · let y := prefetch (radix P n) s
    let w := dropTape (dropTape (dropTape (dropTape tape 1) 1) 1) 2
    obtain ⟨p,hp,z,run,keep,new⟩ := branch_run w (s:=y) (show Base n y from base)
      (Context.readable_copy v.read rfl) inj e hit (prefetch_addr v cur size) l u key stop space
    refine ⟨1+(1+(1+(2+(p+1)))),by omega,z.store 18 8,
      prefetch_run v tape cur (old.trans (hit.trans key.symm)) (.seq run (.prim (.store 18 8))),?_,?_⟩
    · intro j hj ok
      change z.reg j=_
      rw [keep.2 _ hj (by omega)]
      simp [y,prefetch,Data.write,show j≠8 by omega,show j≠14 by omega]
    · intro j
      have z18 := (keep.2 18 (by decide) (by decide)).trans (show y.reg 18=a+i.val from cur)
      have mem : z.mem=s.mem := keep.1
      simp only [Data.store,z18,new,mem,Extremes.edit,if_pos hit]
  · obtain ⟨r,hr,z,ez,mem,same⟩ :=
      hit_skip v tape (.seq getPtr (.seq (branchCmd t) (.store 18 8))) cur (by omega)
    refine ⟨r,by omega,z,ez,fun j _ ok => same _ (by omega),?_⟩
    intro j
    rw [mem,Extremes.edit,if_neg hit]
    split
    · subst j;exact (v.atLabel _).trans old
    · rfl

end XYSort.RAM.Paths
end

-- Solutions.DigitSweep
section
namespace XYSort.RAM.Paths
open MS
variable {n m t a k K : ℕ} {P : Program} {X Y : Fin n → ℝ} {s z : Data}
  {C : Context P X Y m t} {f g : Fin m → ℕ} {i : Fin m}
def sweepCost (t m : ℕ) := 1+((queryCost t+14)*m+2)

theorem sweep_flags : ClockSafe (sweep t) ∧ ClockDeterministic (sweep t) :=
  ⟨Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨edit_flags.1,rfl⟩⟩,
    Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr
      ⟨rfl,Bool.and_eq_true_iff.mpr ⟨edit_flags.2,rfl⟩⟩⟩⟩

theorem progress_next {e : Extremes C f k} (view : View C a (e.progress K i.val) s)
    (mem : ∀ j, z.mem j=if j=a+i.val then e.edit K i else s.mem j) :
    ∀ j, z.mem (a+j.val) = e.progress K (i.val+1) j := by
  intro j
  rw [mem]
  by_cases eq : j=i
  · subst j; simp [Extremes.progress]
  · have ne : j.val≠i.val := mt Fin.ext eq
    rw [if_neg (by omega),view.atLabel]
    simp only [Extremes.progress,show j.val < i.val+1 ↔ j.val < i.val by omega]

set_option maxHeartbeats 1100000 in
theorem sweep_run (v : View C a f s) (tape : ℕ → Fin (radix P n))
    (base : Base n s) (ha : 0<a) (p : Params a m k s)
    (sep : ∀ i, C.addr i+1+t < a) (stop : s.reg 21=K) (space : k+k+1 < radix P n)
    (inj : Function.Injective C.addr) (e : Extremes C f k)
    (l : s.reg 15=e.lo) (u : s.reg 13=e.high) :
    ∃ r ≤ sweepCost t m, ∃ z, Exec P X Y tape (sweep t) s r z ∧ Fixed s z ∧
      Frame s z a m ∧ View C a (e.edit K) z := by
  let I := fun j z => Fixed s z ∧ z.reg 13=e.high ∧ z.reg 15=e.lo ∧ Frame s z a m ∧
    ∀ b : Fin m, z.mem (a+b.val)=e.progress K j b
  let b := s.write (radix P n) 18 (s.reg 20+s.reg 9)
  have room := v.room
  have b18 : b.reg 18=a := by
    simp [b,Data.write,p.start,base.2.2,Nat.mod_eq_of_lt (by omega : a<radix P n)]
  have start : I 0 b := by
    refine ⟨fun j _ _ h => if_neg h,u,l,fun _ _ => rfl,?_⟩
    intro j
    change s.mem _=_
    rw [v.atLabel]
    simp [Extremes.progress]
  obtain ⟨r,z,run,_,bound,_,_,_,fixed,_,_,frame,labels⟩ :=
    exec_range_bounds (cur:=18) (last:=19) (one:=1) (base:=a) (m:=m) P X Y
      (dropTape tape 1) b (editStep t) I (fun _ => 0) (fun _ => queryCost t+11)
      (by decide) (by decide) (by omega) (by omega) b18 p.last base.2.1 start (by
        intro j hj y w now last one inv
        obtain ⟨h,r13,r15,fr,lab⟩ := inv
        let i : Fin m := ⟨j,hj⟩
        have vis := v.change fr lab (by
          intro q
          rw [Extremes.progress]
          split
          · exact e.fits v space _ _
          · exact v.tags _) sep
        have py := h.params p
        obtain ⟨v',hv,b',eb,keep,mem⟩ := edit_step (i:=i) vis w (h.base base) now py.size py.key
          ((h 21 (by decide) (by decide) (by decide)).trans stop)
          space inj e (by simp [Extremes.progress,i]) r15 r13
        refine ⟨v',b',eb,Nat.zero_le _,hv,(keep 18 (by decide) (by decide)).trans now,
          (keep 19 (by decide) (by decide)).trans last,(keep 1 (by decide) (by decide)).trans one,
          fun q hq ok diff => Eq.trans (if_neg diff) ((keep q hq (by omega)).trans (h q hq ok diff)),
          (keep 13 (by decide) (by decide)).trans r13,(keep 15 (by decide) (by decide)).trans r15,
          ?_,?_⟩
        · intro x hx
          change b'.mem x=s.mem x
          rw [mem,if_neg (by have := i.isLt;omega),fr x hx]
        · exact progress_next (i:=i) vis mem)
  rw [rangeCost_const] at bound
  refine ⟨1+r,Nat.add_le_add_left bound _,z,.seq (.prim (.bin 18 .add 20 9)) run,
    fixed,frame,v.change frame ?_ (e.fits v space K) sep⟩
  intro j
  rw [labels,Extremes.progress,if_pos j.isLt]

def nodeCost (t m : ℕ) := 2*peakTime t m+5+sweepCost t m

theorem node_flags : ClockSafe (node t) ∧ ClockDeterministic (node t) :=
  ⟨Bool.and_eq_true_iff.mpr ⟨limits_flags.1,sweep_flags.1⟩,
    Bool.and_eq_true_iff.mpr ⟨limits_flags.2,sweep_flags.2⟩⟩

theorem node_run (v : View C a f s) (tape : ℕ → Fin (radix P n))
    (base : Base n s) (ha : 0<a) (p : Params a m k s)
    (sep : ∀ i, C.addr i+1+t < a) (stop : s.reg 21=K) (space : k+k+1 < radix P n)
    (inj : Function.Injective C.addr) :
    ∃ r ≤ nodeCost t m, ∃ z, Exec P X Y tape (node t) s r z ∧ Fixed s z ∧
      Frame s z a m ∧ ∃ e : Extremes C f k, View C a (e.edit K) z := by
  obtain ⟨r,hr,u,run,mem,fix,lo,high⟩ := limits_run v tape base ha p
  let e : Extremes C f k := ⟨_,_,lo,high⟩
  obtain ⟨q,hq,z,ez,kz,frame,view⟩ := sweep_run (v.copy mem) (dropTape tape r)
    (fix.base base) ha (fix.params p) sep ((fix 21 (by decide) (by decide) (by decide)).trans stop)
    space inj e rfl rfl
  exact ⟨r+q,Nat.add_le_add hr hq,z,.seq run ez,
    fun j hj ok diff => (kz j hj ok diff).trans (fix j hj ok diff),
    fun j hj => (frame j hj).trans (congrFun mem j),e,view⟩

end XYSort.RAM.Paths
end

-- Solutions.DigitWidth
section
namespace XYSort.RAM.Paths
open Finset
variable {n m t k K d : ℕ} {P : Program} {X Y : Fin n → ℝ}
  {C : Context P X Y m t} {f : Fin m → ℕ} {w : ℝ}
def Active (k K r : ℕ) := k ≤ r ∧ r<2*K ∧ r < 2*k

def Close (C : Context P X Y m t) (w : ℝ) (K : ℕ) (i j : Fin m) :=
  0 ≤ C.valAt i-C.valAt j ∧ C.valAt i-C.valAt j ≤ w/(K:ℝ)

/-- The heap is traversed in increasing order. Every record holds either
a still-active heap number, or the address of a completed representative. -/
structure Stage (C : Context P X Y m t) (w : ℝ) (K k : ℕ) (f : Fin m → ℕ) : Prop where
  labels : ∃ S : Finset (Fin m), S.card ≤ k-K ∧ ∀ i, Active k K (f i) ∨
    ∃ j ∈ S, f i=C.addr j ∧ Close C w K i j
  width : ∀ i j, f i<2*K → f i=f j → C.valAt i-C.valAt j ≤ w/2^(Nat.log 2 (f i))

theorem stage_one (pos : 0<K) (h : ∀ i j, C.valAt i-C.valAt j ≤ w) :
    Stage C w K 1 (fun _ => 1) := by
  refine ⟨⟨∅,by simp,fun i => Or.inl (by unfold Active;omega)⟩,?_⟩
  intro i j _ _
  simpa using h i j

theorem split_level (p : 0<k) (r : ℕ) (h : r=k+k ∨ r=k+k+1) :
    w/2^Nat.log 2 r = (w/2^Nat.log 2 k)/2 := by
  have eq : Nat.log 2 r = Nat.log 2 k+1 := by
    rcases h with rfl|rfl
    · rw [← mul_two,Nat.log_mul_base (by decide) p.ne']
    · simpa [Nat.bit,two_mul,mul_two,add_assoc] using (Nat.log_two_bit (b:=true) p.ne')
  rw [eq,pow_succ,← div_div]

set_option maxHeartbeats 650000 in
theorem split_width (h : Stage C w K k f) (e : Extremes C f k)
    (p : 0<k) (mid : k<K) (sep : ∀ i, 2*K ≤ C.addr i) (inj : Function.Injective C.addr) :
    ∀ i j, e.edit K i<2*K → e.edit K i=e.edit K j →
      C.valAt i-C.valAt j ≤ w/2^Nat.log 2 (e.edit K i) := by
  intro i j bound eq
  have large (b : Fin m) (hb : f b=k) :
      e.edit K b=k+k ∨ e.edit K b=k+k+1 := by
    rw [Extremes.edit,if_pos hb,Extremes.child,if_neg mid.not_ge]
    split <;> simp
  have small (b : Fin m) (hb : f b≠k) (lt : e.edit K b<2*K) : e.edit K b<k+k := by
    rw [Extremes.edit,if_neg hb] at lt ⊢
    obtain ⟨S,_,ok⟩ := h.labels
    rcases ok b with ⟨_,_,u⟩|⟨l,_,a,_⟩
    · omega
    · exact False.elim (by have := sep l; omega)
  by_cases hi : f i=k
  · have hj : f j=k := by
      by_contra ne
      have := small j ne (by omega)
      have := large i hi
      omega
    obtain ⟨l,u,lo,top,hl,hu,span⟩ := e.resolve hi
    have wh := h.width u l (by omega) (hu.trans hl.symm)
    rw [hu] at wh
    have a := span i hi
    have b := span j hj
    rw [split_level p _ (large i hi)]
    simp only [Extremes.edit,hi,hj,if_true,Extremes.child,mid.not_ge,if_false,lo,top,at_addr inj] at eq
    split_ifs at eq <;> first | omega | linarith
  · have hj : f j≠k := by
      intro hj
      have := small i hi bound
      have := large j hj
      omega
    simp only [Extremes.edit,hi,hj,if_false] at eq bound ⊢
    exact h.width i j bound eq

end XYSort.RAM.Paths
end

-- Solutions.DigitSpec
section
namespace XYSort.RAM.Paths
open GapQueries MS Endpt Finset
variable {n m : ℕ}
def record (b : ℕ) (i : Fin m) := b+(2+digitRounds)*i.val

structure BinStart (P : Program) (s : Data) (U V : Fin m → Cell n) (a b : ℕ) : Prop where
  base : Base n s
  pos : 0 < m
  size : s.reg 17=m
  start : s.reg 20=a
  depth : s.reg 21=2^digitDepth n
  sep : 2*(2^digitDepth n) ≤ b
  room : b+(2+digitRounds)*m ≤ a
  fits : a+2*m < radix P n
  capacity : 4*(2^digitDepth n)+1 < radix P n
  pointers : ∀ i : Fin m, s.mem (a+m+i.val)=record b i
  left : ∀ i, s.mem (record b i)=(indexCell n (U i)).val
  right : ∀ i, s.mem (record b i+1)=(indexCell n (V i)).val

end XYSort.RAM.Paths
end

-- Solutions.BinDepth
section
namespace XYSort.RAM.Bins
open MS
set_option exponentiation.threshold 1100
variable {n M m : ℕ} {P : Program} {s z : Data}
def depthTime (n : ℕ) := Request.rootTime n+(4+(3*digitDepth n+2))

def DigitStable (s z : Data) :=
  ∀ j, j<2 ∨ j=9 ∨ 25≤j ∧ j<100 ∧ j≠37 ∧ j≠38 → z.reg j=s.reg j

theorem digit_base (k : DigitStable s z) (h : Base n s) : Base n z :=
  ⟨(k _ (by decide)).trans h.1,(k _ (by decide)).trans h.2.1,(k _ (by decide)).trans h.2.2⟩

theorem depth_le (hn : 32≤n) : 2^digitDepth n ≤ 2*n := by
  have h := (digit_params (n:=n) (by omega)).2.2
  have p := Request.hpar_le hn
  have a := (rootCeil_bounds (n:=n) (p:=1000) (by omega) (by decide)).2.2.2
  apply h.trans
  exact Nat.mul_le_mul_left 2 ((Nat.pow_le_pow_right (digit_params (by omega)).1
    (by decide : 2≤4)).trans a)

theorem depth_time (hn : 32≤n) : depthTime n ≤ 4100*n := by
  have := Request.hpar_le hn
  have := Nat.lt_two_pow_self.trans_le (depth_le hn)
  unfold depthTime Request.rootTime
  omega

variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
set_option maxHeartbeats 1100000 in
theorem depth_run (sp : Request.Space P n) (hn : 2^1000≤n) (base : Base n s) :
    ∃ z, Exec P X Y tape depth s (depthTime n) z ∧ DigitStable s z ∧ z.mem=s.mem ∧
      z.reg 37=2^digitDepth n ∧ z.reg 38=1 := by
  obtain ⟨a,ea,sa,ma,h6⟩ := Request.root_run P X Y tape s sp hn base
  let t := dropTape tape (Request.rootTime n)
  let b := calculate P X Y t a depthStart
  have eb : Exec P X Y t (straight depthStart) a 4 b := straight_exec P X Y depthStart t a
  obtain ⟨large,_,small,mid,big,rad⟩ := sp
  have fit := depth_le large
  have power : (Hpar n)^2 ≤ 2^digitDepth n := Nat.le_pow_clog (by decide) _
  have positive : 0 < (Hpar n)^2 := Nat.pow_pos (digit_params (by omega)).1
  have sub : ((Hpar n)^2+radix P n-1)%radix P n=(Hpar n)^2-1 := by
    rw [show (Hpar n)^2+radix P n-1=(Hpar n)^2-1+radix P n by omega,Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  let I (i : ℕ) (d : Data) := DigitStable s d ∧ d.mem=s.mem ∧
    d.reg 6=(Hpar n)^2-1 ∧ d.reg 37=2^i ∧ d.reg 38=1
  have init : I 0 b := by
    refine ⟨?_,ma,?_,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)⟩
    · intro j hj
      simp only [b,depthStart,calculate,Prim.eval,Data.write,show j≠6 by omega,
        show j≠37 by omega,show j≠38 by omega,if_false]
      exact sa _ (by omega)
    · simp [b,depthStart,calculate,Prim.eval,Data.write,Op.eval,h6,(sa.base base).2.1,←sq,
        Nat.mod_eq_of_lt (show (Hpar n)^2<radix P n by omega),sub]
  obtain ⟨z,ez,sz,mz,_,p,q⟩ :=
    Request.iterate P X Y (dropTape t 4) b 37 6 double 1 (digitDepth n) I init (by
      rintro d ⟨_,_,r6,r37,_⟩
      omega) (by
      rintro i hi d ⟨keep,mem,r6,r37,r38⟩
      have lt : 2^i<(Hpar n)^2 := Nat.pow_lt_of_lt_clog hi
      refine ⟨by omega,fun w => ⟨_,.prim (.bin 37 .add 37 37),?_,mem,r6,?_,r38⟩⟩
      · intro j hj
        simp only [Prim.eval,Data.write,show j≠37 by omega,if_false]
        exact keep _ hj
      · change (d.reg 37+d.reg 37)%radix P n=_
        rw [r37,Nat.mod_eq_of_lt (by omega),←Nat.mul_two,←Nat.pow_succ])
  exact ⟨z,.seq ea (.seq eb ez),sz,mz,p,q⟩

end XYSort.RAM.Bins
end

-- Solutions.BinSlice
section
namespace XYSort.RAM.Bins
open MS GapQueries Endpt Finset
variable {M n m : ℕ} {P : Program} {e : Fin m → Fin M} {δ : Fin M → ℝ} {s z : Data}
    {U V : Fin M → Cell n}
namespace Layout
variable (L : Layout e δ)
theorem positive (b : Fin L.N) : 0<L.len b.val := Nat.sub_pos_of_lt (L.at_lo _ b.isLt)

theorem cap (b : Fin L.N) : L.len b.val≤m :=
  (Nat.sub_le _ _).trans (L.bound _)

theorem width (b : Fin L.N) (i j : Fin (L.len b.val)) :
    δ (L.atTime b i)-δ (L.atTime b j) ≤ L.μ b.val := by
  have up := L.upper (L.atTime b i) (listed_mem e (L.rank b i))
  have low := (L.lower (L.atTime b j) ⟨_,listed_mem e (L.rank b j),le_rfl⟩).2
  rw [L.at_bin] at up low
  linarith only [up,low]

theorem first_lo : L.lo 0=0 := by
  by_cases h : m=0
  · have := L.bound 0;omega
  let i : Fin m := ⟨0,by omega⟩
  have : L.lo 0≤0 := (L.upto 0 i).mpr (Nat.zero_le _)
  omega

theorem monotone_lo {i j : ℕ} (h : i≤j) (hj : j≤L.N) : L.lo i≤L.lo j := by
  induction j,h using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih => exact (ih (by omega)).trans (L.at_lo k hj).le

theorem rec_eq (n : ℕ) (b : Fin L.N) (i : Fin (L.len b.val)) :
    Paths.record (record n (L.lo b.val)) i=record n (L.rank b i).val := by
  simp only [Paths.record,record,rank,stride,Nat.mul_add,Nat.add_assoc]

theorem rec_end (n : ℕ) (b : Fin L.N) :
    record n (L.lo b.val)+(2+digitRounds)*L.len b.val = record n (L.lo (b.val+1)) := by
  rw [←L.endpoint b];unfold record stride;ring

end Layout
def scratch (n : ℕ) := 225*n^5

def Room (P : Program) (n M m : ℕ) := Space P n M m ∧ 226*n^5<radix P n

theorem room_of (hf : 70≤P.factor) (hn : 5000≤n) (hm : M≤n^2) (h : m≤M) : Room P n M m := by
  have c : 226*n^5 ≤ n^6 := by rw [pow_succ' n 5];exact Nat.mul_le_mul_right _ (by omega)
  exact ⟨space_of hf hn hm h,c.trans_lt (radix_power_lt P n (by omega))⟩

theorem record_bound (sp : Space P n M m) (i : ℕ) (hi : i≤m) :
    214*n^5≤record n i ∧ record n i≤215*n^5 := by
  have st := Nat.mul_le_mul_right i (show stride≤5000 by decide)
  obtain ⟨_,_,_,_,_,_,_⟩ := sp
  unfold record
  omega

theorem rec_mono (n : ℕ) {i j : ℕ} (h : i≤j) : record n i≤record n j :=
  Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _

theorem BinDigits.move {L : Layout e δ} {b : Fin L.N} (dig : BinDigits n s L b)
    (mem : ∀ j < record n (L.lo (b.val+1)), z.mem j=s.mem j) : BinDigits n z L b := by
  obtain ⟨rep,links,more⟩ := dig
  refine ⟨rep,?_,more⟩
  intro t ht i
  have lt : (L.rank b i).val<L.lo (b.val+1) := by
    rw [←L.endpoint b]
    exact Nat.add_lt_add_left i.isLt _
  have bound := rec_mono n (show (L.rank b i).val+1≤L.lo (b.val+1) from lt)
  unfold record at bound
  rw [Nat.mul_succ] at bound
  rw [mem _ (by unfold record;unfold stride at *;omega),links _ ht]

end XYSort.RAM.Bins
end

-- Solutions.BinLocal
section
namespace XYSort.RAM.Bins
open MS GapQueries Endpt
variable {M n m : ℕ} {P : Program} {e : Fin m → Fin M} {δ : Fin M → ℝ}
    {s z : Data} {U V : Fin M → Cell n}
def LocalRegs (n a l : ℕ) (s : Data) :=
  Base n s ∧ s.reg 10=a ∧ s.reg 11=stride ∧ s.reg 12=scratch n+l ∧
    s.reg 17=l ∧ s.reg 20=scratch n ∧ s.reg 21=2^digitDepth n

def LocalStable (s z : Data) :=
  ∀ j, j<100 → (j<2 ∨ j=9 ∨ 23≤j) → z.reg j=s.reg j

theorem LocalStable.trans {d : Data} (h : LocalStable s d) (g : LocalStable d z) :
    LocalStable s z := fun j lt hi => (g j lt hi).trans (h _ lt hi)

theorem DigitStable.localStep {a : Data} (h : DigitStable s a) (k : LocalStable a z) :
    DigitStable s z := fun j hj => (k _ (by omega) (by omega)).trans (h _ hj)

theorem DigitStable.bump (h : DigitStable s z) (B i : ℕ) :
    DigitStable s (z.write B 38 i) := by
  intro j hj
  simp only [Data.write,show j≠38 by omega,if_false]
  exact h _ hj

variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
set_option maxHeartbeats 2000000 in
theorem slice_run (room : Room P n M m) (base : Base n s) (L : Layout e δ) (b : Fin L.N)
    (o : IndexAt s n L) (r37 : s.reg 37=2^digitDepth n) (r38 : s.reg 38=1+b.val) :
    ∃ z, Exec P X Y tape (straight sliceOps) s 23 z ∧ LocalStable s z ∧ z.mem=s.mem ∧
      LocalRegs n (record n (L.lo b.val)) (L.len b.val) z ∧ z.reg 15=1 := by
  have start := record_bound room.1 _ (L.bound b.val)
  unfold record at start
  obtain ⟨⟨hn,_,_,_,_,_,_⟩,rad⟩ := room
  have low := L.bound b.val
  have high := L.bound (b.val+1)
  have lt := L.at_lo _ b.isLt
  have size := L.size
  have dep := depth_le (n:=n) (by omega)
  have step : stride≤5000 := by decide
  have n4 := Nat.pow_le_pow_right (show 0<n by omega) (by decide : 4≤5)
  have sub : (1+b.val+radix P n-1)%radix P n=b.val := by
    rw [show 1+b.val+radix P n-1=b.val+radix P n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  have diff : (L.lo (b.val+1)+radix P n-L.lo b.val)%radix P n=L.len b.val := by
    unfold Layout.len
    rw [show L.lo (b.val+1)+radix P n-L.lo b.val=L.lo (b.val+1)-L.lo b.val+radix P n by omega,
      Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  have := L.cap b
  have f0 : n^2<radix P n := by omega
  have f1 : n^4<radix P n := by omega
  have f2 : n^5<radix P n := by omega
  have f3 : 221<radix P n := by omega
  have f4 : 222<radix P n := by omega
  have f5 : 225<radix P n := by omega
  have f6 : 214<radix P n := by omega
  have f7 : 221*n^5<radix P n := by omega
  have f8 : 222*n^5<radix P n := by omega
  have f9 : 225*n^5<radix P n := by omega
  have f10 : 214*n^5<radix P n := by omega
  have f11 : 221*n^5+b.val<radix P n := by omega
  have f12 : 222*n^5+b.val<radix P n := by omega
  have f13 : L.lo b.val<radix P n := by omega
  have f14 : L.lo (b.val+1)<radix P n := by omega
  have f15 : stride<radix P n := by omega
  have f16 : stride*L.lo b.val<radix P n := by omega
  have f17 : 214*n^5+stride*L.lo b.val<radix P n := by omega
  have f18 : 225*n^5+L.len b.val<radix P n := by omega
  have f19 : 2^digitDepth n<radix P n := by omega
  refine ⟨_,straight_exec P X Y sliceOps tape s,?_,rfl,
    ⟨base,?_,Nat.mod_eq_of_lt f15,?_,?_,?_,?_⟩,Nat.mod_eq_of_lt (by omega)⟩
  · intro j _ hj
    simp only [sliceOps,calculate,Prim.eval,Data.write,show j≠2 by omega,show j≠3 by omega,
      show j≠4 by omega,show j≠5 by omega,show j≠6 by omega,show j≠10 by omega,
      show j≠11 by omega,show j≠12 by omega,show j≠15 by omega,show j≠17 by omega,
      show j≠20 by omega,show j≠21 by omega,if_false]
  all_goals
    simp (config := {decide := true}) only [sliceOps,calculate,Prim.eval,Data.write,Op.eval,if_true,if_false,
      base.1,base.2.1,base.2.2,r37,r38,sub,←sq,show (n^2)^2=n^4 by ring,show n^4*n=n^5 by ring,
      o.start _ b.isLt,o.stop _ b.isLt,diff,scratch,record,Nat.add_zero,
      Nat.mod_eq_of_lt f0,Nat.mod_eq_of_lt f1,Nat.mod_eq_of_lt f2,Nat.mod_eq_of_lt f3,
      Nat.mod_eq_of_lt f4,Nat.mod_eq_of_lt f5,Nat.mod_eq_of_lt f6,Nat.mod_eq_of_lt f7,
      Nat.mod_eq_of_lt f8,Nat.mod_eq_of_lt f9,Nat.mod_eq_of_lt f10,Nat.mod_eq_of_lt f11,
      Nat.mod_eq_of_lt f12,Nat.mod_eq_of_lt f13,Nat.mod_eq_of_lt f14,Nat.mod_eq_of_lt f15,
      Nat.mod_eq_of_lt f16,Nat.mod_eq_of_lt f17,Nat.mod_eq_of_lt f18,Nat.mod_eq_of_lt f19]

end XYSort.RAM.Bins
end

-- Solutions.BinPointers
section
namespace XYSort.RAM.Bins
open MS GapQueries Endpt
variable {M n m a l : ℕ} {P : Program} {e : Fin m → Fin M} {δ : Fin M → ℝ}
    {s z : Data} {U V : Fin M → Cell n}
theorem localRegs_move (r : LocalRegs n a l s)
    (k : ∀ j,j<2 ∨ 3<j ∧ j≠15 → z.reg j=s.reg j) :
    LocalRegs n a l z := by
  obtain ⟨⟨r0,r1,r9⟩,r10,r11,r12,r17,r20,r21⟩ := r
  exact ⟨⟨(k _ (by decide)).trans r0,(k _ (by decide)).trans r1,(k _ (by decide)).trans r9⟩,
    (k _ (by decide)).trans r10,(k _ (by decide)).trans r11,(k _ (by decide)).trans r12,
    (k _ (by decide)).trans r17,(k _ (by decide)).trans r20,(k _ (by decide)).trans r21⟩

variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
set_option maxHeartbeats 1000000 in
theorem locate_run (r : LocalRegs n a l s) (r15 : s.reg 15=1)
    (pos : 0<l) (lim : a+stride*l≤scratch n) (rad : scratch n+2*l<radix P n) :
    ∃ z, Exec P X Y tape locate s (8*l+2) z ∧ LocalStable s z ∧ LocalRegs n a l z ∧
      Frame s z (scratch n+l) l ∧ ∀ i : Fin l, z.mem (scratch n+l+i.val)=Paths.record a i := by
  let I (k : ℕ) (d : Data) := LocalStable s d ∧ LocalRegs n a l d ∧ Frame s d (scratch n+l) l ∧
    ∀ i : Fin l, i.val<k → d.mem (scratch n+l+i.val)=Paths.record a i
  have init : I 0 s := ⟨fun _ _ _ => rfl,r,fun _ _ => rfl,fun _ h => False.elim (by omega)⟩
  have last := r.2.2.2.2.1
  obtain ⟨z,ez,_,_,_,stable,reg,fr,out⟩ :=
    exec_range P X Y tape s (straight pointers) I 5 (cur:=15) (last:=17) (one:=1) (base:=1) (m:=l)
      (by decide) (by decide) (by omega) (by omega) r15 (by omega) r.1.2.1 init (by
        rintro j hj b t c h u ⟨keep,rb,f,pre⟩
        let d := calculate P X Y t b pointers
        have st (x : ℕ) (hx : x<2 ∨ 3<x) : d.reg x=b.reg x := by
          simp only [d,pointers,calculate,Prim.eval,Data.store,Data.write,show x≠2 by omega,
            show x≠3 by omega,if_false]
        have sub : (1+j+radix P n-1)%radix P n=j := by
          rw [show 1+j+radix P n-1=j+radix P n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
        have mul := Nat.mul_le_mul_left stride hj.le
        have wr (x) : d.mem x=if x=scratch n+l+j then a+stride*j else b.mem x := by
          simp (config := {decide := true}) only [d,pointers,calculate,Prim.eval,Data.write,Op.eval,
            Data.store,if_false,if_true,c,u,sub,rb.2.1,rb.2.2.1,rb.2.2.2.1,
            Nat.mod_eq_of_lt (show stride*j<radix P n by omega),
            Nat.mod_eq_of_lt (show a+stride*j<radix P n by omega),
            Nat.mod_eq_of_lt (show scratch n+l+j<radix P n by omega)]
        have eq (x : ℕ) (hx : x<2 ∨ 3<x ∧ x≠15) :
            (d.write (radix P n) 15 (1+j+1)).reg x=b.reg x := by
          simp only [Data.write,show x≠15 by omega,if_false]
          exact st _ (by omega)
        refine ⟨d,straight_exec P X Y pointers t b,(st _ (by decide)).trans c,
          (st _ (by decide)).trans h,(st _ (by decide)).trans u,
          fun x lt hx => (eq x (by omega)).trans (keep x lt hx),localRegs_move rb eq,?_,?_⟩
        · intro x hx
          change d.mem x=_
          rw [wr,if_neg (by omega),f _ hx]
        · intro i hi
          change d.mem _=_
          rw [wr]
          split
          · rw [show j=i.val by omega]; rfl
          · exact pre _ (by omega))
  exact ⟨z,ez,stable,reg,fr,fun i => out i i.isLt⟩

def SliceInput (n : ℕ) (s : Data) (U V : Fin M → Cell n) (L : Layout e δ) (b : Fin L.N) :=
  ∀ i, s.mem (record n (L.rank b i).val)=(indexCell n (U (L.atTime b i))).val ∧
    s.mem (record n (L.rank b i).val+1)=(indexCell n (V (L.atTime b i))).val

set_option maxHeartbeats 1100000 in
theorem prelude_run (room : Room P n M m) (base : Base n s) (L : Layout e δ) (b : Fin L.N)
    (o : IndexAt s n L) (r37 : s.reg 37=2^digitDepth n) (r38 : s.reg 38=1+b.val)
    (inputs : SliceInput n s U V L b) :
    ∃ z, Exec P X Y tape binSetupSequence s (23+(8*L.len b.val+2)) z ∧ LocalStable s z ∧
      Frame s z (scratch n) (n^5) ∧
      Paths.BinStart P z (U ∘ L.atTime b) (V ∘ L.atTime b) (scratch n) (record n (L.lo b.val)) := by
  obtain ⟨a,ea,ka,ma,ra,start⟩ := slice_run P X Y tape s room base L b o r37 r38
  have left := record_bound room.1 _ (L.bound b.val)
  have right := record_bound room.1 _ (L.bound (b.val+1))
  have hi (i : Fin (L.len b.val)) := (record_range room.1 (L.rank b i)).2
  obtain ⟨⟨hn,_,_,_,_,_,_⟩,rad⟩ := room
  have dep := depth_le (n:=n) (by omega)
  have size := L.cap b
  have lim : record n (L.lo b.val)+stride*L.len b.val≤scratch n := by
    unfold stride scratch;rw [L.rec_end];omega
  have fit : scratch n+2*L.len b.val<radix P n := by unfold scratch;omega
  obtain ⟨z,ez,kz,rz,fr,ptr⟩ := locate_run P X Y (dropTape tape 23) a ra start (L.positive b) lim fit
  refine ⟨z,.seq ea ez,ka.trans kz,fun j hj => (fr j (by omega)).trans (congrFun ma j),
    rz.1,L.positive b,rz.2.2.2.2.1,rz.2.2.2.2.2.1,rz.2.2.2.2.2.2,by omega,lim,fit,by omega,ptr,?_,?_⟩
  · intro i
    have := hi i
    rw [L.rec_eq,fr _ (by unfold scratch;omega),ma]
    exact (inputs i).1
  · intro i
    have := hi i
    rw [L.rec_eq,fr _ (by unfold scratch;omega),ma]
    exact (inputs i).2

end XYSort.RAM.Bins
end

-- Solutions.BinChoice
section
namespace XYSort.RAM.Paths
open GapQueries MS Endpt Finset
variable {n m : ℕ}
def ChosenOut (pick : DigitChoice) (s z : Data) (a b k : ℕ) (δ : Fin m → ℝ) (w : ℝ) :=
  (∀ j, j<100 → (j<2 ∨ j=9 ∨ 23≤j) → z.reg j=s.reg j) ∧
  (∀ j, (j<a ∨ a+m ≤ j) → (j<b ∨ b+(2+digitRounds)*m≤j) → z.mem j=s.mem j) ∧
  let rep := pick m k δ;
    (∀ t < digitRounds, ∀ i, z.mem (record b i+(2+t))=record b (rep t i)) ∧
    (∀ t < digitRounds, (univ.image (rep t)).card ≤ min m (2^k)) ∧
    ∀ i, 0 ≤ residual δ rep digitRounds i ∧ residual δ rep digitRounds i ≤ w/(2^k)^digitRounds

def ChosenSpec (pick : DigitChoice) (cmd : Cmd) (cost : ℕ) :=
  ClockSafe cmd ∧ ClockDeterministic cmd ∧
  ∀ {n m : ℕ} (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
    {s : Data} {U V : Fin m → Cell n} {a b : ℕ} {ε w : ℝ},
    3 ≤ n → queryArity*n^2 < radix P n → Perturbation X Y queryArity ε →
    BinStart P s U V a b →
    let δ := gapsAt U V (perturbX X ε) (perturbY Y ε)
    0 ≤ w → (∀ i j, δ i-δ j ≤ w) →
    ∃ t ≤ cost*(2^digitDepth n)*m, ∃ z, Exec P X Y tape cmd s t z ∧
      ChosenOut pick s z a b (digitDepth n) δ w

end XYSort.RAM.Paths
namespace XYSort.RAM.Bins
open MS GapQueries Endpt Finset
variable {M n m : ℕ} {P : Program} {e : Fin m → Fin M} {δ : Fin M → ℝ} {s z : Data}
    {pick : Paths.DigitChoice}
def Selected (pick : Paths.DigitChoice) (n : ℕ) (s : Data) (L : Layout e δ) (b : Fin L.N) :=
  let rep := picked pick n L b;
    (∀ t<digitRounds, ∀ i,
      s.mem (record n (L.rank b i).val+(2+t))=record n (L.rank b (rep t i)).val) ∧
    (∀ t<digitRounds,(univ.image (rep t)).card ≤ min (L.len b.val) (2^digitDepth n)) ∧
    ∀ i, 0 ≤ residual (δ ∘ L.atTime b) rep digitRounds i ∧
      residual (δ ∘ L.atTime b) rep digitRounds i ≤ L.μ b.val/(2^digitDepth n)^digitRounds

theorem Selected.move {L : Layout e δ} {b : Fin L.N} (dig : Selected pick n s L b)
    (mem : ∀ j < record n (L.lo (b.val+1)), z.mem j=s.mem j) : Selected pick n z L b := by
  obtain ⟨links,more⟩ := dig
  refine ⟨?_,more⟩
  intro t ht i
  have lt : (L.rank b i).val<L.lo (b.val+1) := by
    rw [←L.endpoint b]
    exact Nat.add_lt_add_left i.isLt _
  have bound := rec_mono n (show (L.rank b i).val+1≤L.lo (b.val+1) from lt)
  unfold record at bound
  rw [Nat.mul_succ] at bound
  rw [mem _ (by unfold record;unfold stride at *;omega),links _ ht]

theorem Selected.toDigits {L : Layout e δ} {b : Fin L.N} (dig : Selected pick n s L b) :
    BinDigits n s L b := ⟨picked pick n L b,dig⟩

end XYSort.RAM.Bins
end

-- Solutions.BinOne
section
namespace XYSort.RAM.Bins
open MS GapQueries Endpt
variable {pick : Paths.DigitChoice} {M n m d : ℕ} {P : Program} {e : Fin m → Fin M} {δ : Fin M → ℝ}
    {s z : Data} {U V : Fin M → Cell n} {ε : ℝ} {body : Cmd}
def oneTime (n d : ℕ) (L : Layout e δ) (j : ℕ) :=
  25+(8+d*(2^digitDepth n))*L.len j

def Writes (n : ℕ) (s z : Data) (a b : ℕ) :=
  ∀ j, (j<scratch n ∨ scratch n+n^5≤j) → (j<a ∨ b≤j) → z.mem j=s.mem j

theorem one_run (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
    (spec : Paths.ChosenSpec pick body d) (room : Room P n M m) (base : Base n s)
    (cap : queryArity*n^2<radix P n) (pert : Perturbation X Y queryArity ε)
    (L : Layout e (gapsAt U V (perturbX X ε) (perturbY Y ε))) (b : Fin L.N)
    (o : IndexAt s n L) (r37 : s.reg 37=2^digitDepth n) (r38 : s.reg 38=1+b.val)
    (inputs : SliceInput n s U V L b) :
    ∃ t≤oneTime n d L b.val, ∃ z, Exec P X Y tape (inside body) s t z ∧ LocalStable s z ∧
      Writes n s z (record n (L.lo b.val)) (record n (L.lo (b.val+1))) ∧ Selected pick n z L b := by
  obtain ⟨a,ea,sa,fa,start⟩ := prelude_run P X Y tape s room base L b o r37 r38 inputs
  let t := 23+(8*L.len b.val+2)
  have hn := room.1.hn
  obtain ⟨u,hu,z,ez,sz,fz,links,cnt,res⟩ :=
    spec.2.2 P X Y (dropTape tape t) (by omega) cap pert start (L.pos _ b.isLt).le (L.width b)
  have le := L.cap b
  obtain ⟨⟨_,_,_,_,_,_,_⟩,_⟩ := room
  rw [L.rec_end] at fz
  refine ⟨t+u,?_,z,.seq ea ez,sa.trans sz,fun j hj h => (fz _ (by omega) h).trans (fa _ hj),
    ?_,cnt,res⟩
  · unfold oneTime t
    rw [Nat.add_mul]
    omega
  · intro r hr i
    rw [←L.rec_eq,←L.rec_eq]
    exact links _ hr _

structure Progress (pick : Paths.DigitChoice) (n : ℕ) (s : Data) (L : Layout e δ) (k : ℕ) (z : Data) : Prop where
  stable : DigitStable s z
  depth : z.reg 37=2^digitDepth n
  frame : Writes n s z (214*n^5) (record n (L.lo k))
  done : ∀ b : Fin L.N, b.val<k → Selected pick n z L b

theorem Progress.inputs {L : Layout e δ} {b : Fin L.N} (sp : Space P n M m)
    (h : Progress pick n s L b.val z) (rec : Records s U V e) : SliceInput n z U V L b := by
  intro i
  have lt := (record_range sp (L.rank b i)).2
  have next : L.lo b.val≤(L.rank b i).val := Nat.le_add_right _ _
  have start := rec_mono n next
  rw [h.frame _ (by unfold scratch;omega) (by omega),h.frame _ (by unfold scratch;omega) (by omega)]
  exact (rec _).2

theorem Progress.index {L : Layout e δ} {k : ℕ} (sp : Space P n M m)
    (h : Progress pick n s L k z) (o : IndexAt s n L) : IndexAt z n L := by
  have size := L.size
  have hi := (record_bound sp _ (L.bound k)).2
  obtain ⟨_,_,_,_,_,_,_⟩ := sp
  refine ⟨(h.stable _ (by decide)).trans o.count,?_,?_,?_⟩
  · intro i;rw [h.frame _ (by unfold scratch;omega) (by omega),o.bins]
  · intro b hb;rw [h.frame _ (by unfold scratch;omega) (by omega),o.start _ hb]
  · intro b hb;rw [h.frame _ (by unfold scratch;omega) (by omega),o.stop _ hb]

theorem Progress.next {L : Layout e δ} {b : Fin L.N} {a : Data}
    (sp : Space P n M m) (h : Progress pick n s L b.val a) (k : LocalStable a z)
    (fr : Writes n a z (record n (L.lo b.val)) (record n (L.lo (b.val+1))))
    (out : Selected pick n z L b) (B i : ℕ) : Progress pick n s L (b.val+1) (z.write B 38 i) := by
  have hi := (record_bound sp _ (L.bound b.val)).2
  have lo := (record_bound sp _ (L.bound b.val)).1
  have next := rec_mono n (L.at_lo _ b.isLt).le
  refine ⟨(h.stable.localStep k).bump _ _,(k _ (by decide) (by decide)).trans h.depth,
    fun j hj span => (fr _ hj (by omega)).trans (h.frame _ hj (by omega)),?_⟩
  intro j hj
  by_cases eq : j=b
  · subst j;exact out
  have lt : j.val<b.val := by omega
  apply (h.done j lt).move
  intro r hr
  have bound := rec_mono n (L.monotone_lo (show j.val+1≤b.val from lt) b.isLt.le)
  exact fr _ (by unfold scratch;omega) (by omega)

end XYSort.RAM.Bins
end

-- Solutions.BinDigits
section
namespace XYSort.RAM.Bins
open MS GapQueries Endpt Finset
set_option exponentiation.threshold 1100
variable {pick : Paths.DigitChoice} {M n m d : ℕ} {P : Program} {e : Fin m → Fin M} {δ : Fin M → ℝ}
    {s z : Data} {U V : Fin M → Cell n} {ε : ℝ} {body : Cmd}
theorem digit_prefix (n d : ℕ) (L : Layout e δ) (k : ℕ) (hk : k≤L.N) :
    rangeCost (oneTime n d L) k = 28*k+(8+d*(2^digitDepth n))*L.lo k := by
  induction k with
  | zero => simp [rangeCost,L.first_lo]
  | succ j ih =>
    have endp : L.lo j+L.len j=L.lo (j+1) := L.endpoint ⟨j,hk⟩
    rw [rangeCost_succ,ih (by omega),←endp]
    unfold oneTime
    ring

theorem all_time (L : Layout e δ) (d : ℕ) (hn : 5000≤n) (hm : m≤14*n) :
    depthTime n+(rangeCost (oneTime n d L) L.N+2) ≤ digitsCost d*n^2 := by
  rw [digit_prefix _ _ _ _ le_rfl,L.terminal_lo]
  have h := depth_time (n:=n) (by omega)
  have size := L.size
  have sqn : n≤n^2 := by rw [sq]; exact Nat.le_mul_of_pos_left n (by omega)
  have cap : d*(2^digitDepth n)*m ≤ 28*d*n^2 := calc
    _ ≤ d*(2*n)*(14*n) := Nat.mul_le_mul (Nat.mul_le_mul_left _ (depth_le (by omega))) hm
    _ = _ := by ring
  unfold digitsCost
  rw [Nat.add_mul 8,Nat.add_mul 5000]
  omega

def DigitFrame (n : ℕ) (s z : Data) :=
  ∀ j, (j<214*n^5 ∨ 215*n^5≤j) → (j<225*n^5 ∨ 226*n^5≤j) → z.mem j=s.mem j

theorem DigitFrame.boundary (fr : DigitFrame n s z) (st : DigitStable s z)
    (sp : Space P n M m) (L : Layout e δ) (out : Output s U V e L) : Boundary n z L := by
  have size := L.size
  obtain ⟨_,_,_,_,_,_,_⟩ := sp
  refine ⟨⟨(st _ (by decide)).trans out.index.count,?_,?_,?_⟩,?_,?_⟩
  · intro i;rw [fr _ (by omega) (by omega),out.index.bins]
  · intro b hb;rw [fr _ (by omega) (by omega),out.index.start _ hb]
  · intro b hb;rw [fr _ (by omega) (by omega),out.index.stop _ hb]
  · intro t;rw [fr _ (by omega) (by omega),out.all]
  · intro i;rw [fr _ (by omega) (by omega),(out.records i).1]

set_option maxHeartbeats 1800000 in
theorem digits_run (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
    (spec : Paths.ChosenSpec pick body d) (room : Room P n M m) (sp : Request.Space P n) (hn : 2^1000≤n)
    (hm : m≤14*n) (base : Base n s)
    (cap : queryArity*n^2<radix P n) (pert : Perturbation X Y queryArity ε)
    (L : Layout e (gapsAt U V (perturbX X ε) (perturbY Y ε))) (out : Output s U V e L) :
    ∃ t≤digitsCost d*n^2, ∃ z, Exec P X Y tape (digits body) s t z ∧ DigitStable s z ∧
      DigitFrame n s z ∧ Boundary n z L ∧ ∀ b, Selected pick n z L b := by
  obtain ⟨a,ea,sa,ma,dep,cur⟩ := depth_run P X Y tape s sp hn base
  have last := (sa _ (by decide)).trans out.index.count
  have size := L.size.trans (room.1.len.trans room.1.rows)
  have rad := sp.rad
  have big := sp.big
  have mid := sp.mid
  have small := sp.small
  have large := room.1.hn
  have start : Progress pick n s L 0 a := ⟨sa,dep,fun j _ _ => congrFun ma j,
    fun _ h => False.elim (by omega)⟩
  obtain ⟨t,z,ez,_,ht,_,_,_,final⟩ :=
    exec_range_bounds P X Y (dropTape tape (depthTime n)) a (inside body)
      (Progress pick n s L) (fun _ => 0) (oneTime n d L)
      (cur:=38) (last:=36) (one:=1) (base:=1) (m:=L.N)
      (by decide) (by decide) (by omega) (by omega) cur (by omega)
      ((sa _ (by decide)).trans base.2.1) start (by
        intro j hj f w i l u inv
        let b : Fin L.N := ⟨j,hj⟩
        obtain ⟨k,hk,g,eg,kg,fr,done⟩ :=
          one_run P X Y w f spec room (digit_base inv.stable base) cap pert L b
            (inv.index room.1 out.index) inv.depth i (inv.inputs (b:=b) room.1 out.records)
        exact ⟨k,g,eg,Nat.zero_le _,hk,(kg _ (by decide) (by decide)).trans i,
          (kg _ (by decide) (by decide)).trans l,(kg _ (by decide) (by decide)).trans u,
          inv.next (b:=b) room.1 kg fr done _ _⟩)
  have frame : DigitFrame n s z := by
    have := (record_bound room.1 _ (L.bound L.N)).2
    intro j a b
    exact final.frame _ (by unfold scratch;omega) (by omega)
  exact ⟨depthTime n+t,(Nat.add_le_add_left ht _).trans (all_time L d large hm),z,.seq ea ez,
    final.stable,frame,frame.boundary final.stable room.1 L out,fun b => final.done _ b.isLt⟩

end XYSort.RAM.Bins
end

-- Solutions.BinPipeline
section
namespace XYSort.RAM.Bins
open MS GapQueries Endpt Finset
set_option exponentiation.threshold 1100
variable {pick : Paths.DigitChoice} {M n d : ℕ} {G J : Finset (Fin M)}
    {U V : Fin M → Cell n} {ε : ℝ} {body : Cmd} {tag : Fin M → Fin (matchingCount n)}
def PipeStable (s z : Data) :=
  ∀ j, j<2 ∨ j=9 ∨ 32≤j ∧ j<100 ∧ (j<35 ∨ 39≤j) → z.reg j=s.reg j

def PipeFrame (n : ℕ) (s z : Data) :=
  ∀ j, (j<214*n^5 ∨ 215*n^5≤j) → (j<217*n^5 ∨ 224*n^5≤j) →
    (j<225*n^5 ∨ 226*n^5≤j) → z.mem j=s.mem j

variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
set_option maxHeartbeats 1600000 in
theorem pipeline_layout (spec : Paths.ChosenSpec pick body d) (sp : Request.Space P n)
    (hn : 2^1000≤n) (hf : 70≤P.factor) (hm : M≤n^2) (base : Base n s)
    (rows : s.reg 34=M) (mk : Markers P n s G J) (few : (G∪J).card≤14*n)
    (links : Gap.Links s tag U V) (cap : queryArity*n^2<radix P n)
    (pert : Perturbation X Y queryArity ε)
    (L : Layout (enumTimes (G∪J)) (gapsAt U V (perturbX X ε) (perturbY Y ε))) :
    ∃ t≤pipelineCost d*n^2, ∃ z, Exec P X Y tape (pipeline body) s t z ∧
      PipeStable s z ∧ PipeFrame n s z ∧ Built n z L ∧ ∀ b, Selected pick n z L b := by
  have large : 5000≤n := by omega
  have le : (G∪J).card≤M := (card_le_univ _).trans_eq (Fintype.card_fin _)
  have room := room_of hf large hm le
  obtain ⟨t,ht,a,ea,sa,fa,c,l⟩ := compact_run P X Y tape s large hf hm base rows mk
  have ba : Base n a := ⟨(sa _ (by decide)).trans base.1,(sa _ (by decide)).trans base.2.1,
    (sa _ (by decide)).trans base.2.2⟩
  have third := room.1.third
  have fifth := room.1.fifth
  have li := Request.links_move (z:=a) links hm (by omega)
    (fun j h => fa j (by unfold Request.ptrP at h;omega))
  obtain ⟨u,hu,b,eb,sb,fb,o⟩ := run_layout P X Y (dropTape tape t) a room.1 ba
    ((sa _ (by decide)).trans rows) c li l cap pert L
  obtain ⟨v,hv,z,ez,k,f,h,dig⟩ := digits_run P X Y (dropTape (dropTape tape t) u)
    b spec room sp hn few (sb.base ba) cap pert L o
  refine ⟨t+(u+v),?_,z,.seq ea (.seq eb ez),?_,?_,
    ⟨(k _ (by decide)).trans ((sb _ (by decide)).trans c),?_,h,fun b => (dig b).toDigits⟩,dig⟩
  · unfold pipelineCost
    rw [Nat.add_mul,Nat.add_mul]
    omega
  · intro j hj
    exact (k _ (by omega)).trans ((sb _ (by omega)).trans (sa _ (by omega)))
  · intro j h₁ h₂ h₃
    exact (f j h₁ h₃).trans ((fb j h₁ (by omega)).trans (fa j (by omega)))
  · exact (fb.list room.1 l).move room.1 (fun j _ _ => f j (by omega) (by omega))

end XYSort.RAM.Bins
end

-- Solutions.BinIndex
section
namespace XYSort.RAM.Bins
open Blocks Finset
variable {n M : ℕ} {F : Finset (Fin M)} {δ : Fin M → ℝ} {s : Data}
namespace Layout
variable (L : Layout (enumTimes F) δ)
theorem coord_bin (x : Listed L.sizes) : gapBin x=L.bin (L.coord x).val :=
  (L.at_bin x.1 x.2).symm

theorem listed_iff (t : Fin M) : t ∈ listed (enumTimes F) ↔ t ∈ F := by rw [listed_eq]

theorem on_list (i : F) : L.bin i.val<L.N ∧ L.μ (L.bin i.val)≤δ i.val ∧
    δ i.val < 2*L.μ (L.bin i.val) := by
  have hi := (listed_iff _).mpr i.property
  have low := L.lower i ⟨_,hi,le_rfl⟩
  exact ⟨low.1,low.2,L.upper _ hi⟩

theorem local_width (x : Listed L.sizes) : L.μ (gapBin x)≤δ (L.coord x) ∧
    δ (L.coord x) < 2*L.μ (gapBin x) := by
  rw [L.coord_bin]
  exact (L.on_list _).2

end Layout
variable {L : Layout (enumTimes F) δ}
    {rep : ∀ b, ℕ → Fin (L.sizes b) → Fin (L.sizes b)}
private theorem telescoping {m : ℕ} (d : Fin m → ℝ) (r : ℕ → Fin m → Fin m) (i : Fin m) (a : ℕ) :
    d i - ∑ t ∈ range a, residual d r t (r t i) = residual d r a i := by
  induction a with
  | zero => simp [residual]
  | succ a ih => rw [sum_range_succ, ← sub_sub, ih, residual]

theorem Reps.approx (h : Reps n s L rep) (hn : 16≤n) (x : Listed L.sizes) :
    |δ (L.coord x) - represented rep digitRounds
      (fun b => residual (δ ∘ L.atTime b) (rep b)) x| ≤ δ (L.coord x) / (n:ℝ)^5 := by
  obtain ⟨lo,hi⟩ := h.error x.1 x.2
  let d := δ ∘ L.atTime x.1
  change |d x.2 - ∑ t ∈ range digitRounds, residual d (rep x.1) t (rep x.1 t x.2)| ≤ _
  rw [telescoping d (rep x.1) x.2 digitRounds,abs_of_nonneg lo]
  have hk := (digit_params hn).2.1
  have : 0<n := by omega
  refine hi.trans ((div_le_div_of_nonneg_left (L.pos _ x.1.isLt).le
    (show 0 < (n:ℝ)^5 by positivity) ?_).trans
    (div_le_div_of_nonneg_right (L.local_width x).1 (by positivity)))
  exact_mod_cast hk

end XYSort.RAM.Bins
end

-- Solutions.BinTransfer
section
namespace XYSort.Cross
open Finset Signed
variable {n M K : ℕ} {P Q : Fin M → IndexPair n}
    {D : HeavyData n M K} {X : RoundTape n}
    {good G G' J : Finset (Fin M)} {Φ : Input n → MixedCoord n M K → ℤ}
theorem System.transfer (s : System P Q D X good G Φ) (sub : G ⊆ G')
    (size : G'.card ≤ 12*n) (hn : 16≤n) (hs : sourceLimit n ≤ 2*n) :
    System P Q D X good G' Φ := by
  have gap (x) (j) (h : j ∉ G') := s.gapSupport x j (fun he => h (sub he))
  refine ⟨s.loss,size,s.formulaMass,s.inputCount,?_,s.inputSupport,gap,?_,?_,?_⟩
  · have h₁ := Nat.pow_le_pow_right (show 0<n by omega) (by decide : 2≤50)
    have h₂ : 16*n ≤ n^2 := by rw [sq]; exact Nat.mul_le_mul_right _ hn
    rw [Fintype.card_coe]
    have := s.inputCount
    omega
  · intro i hi
    rw [compact_mass P Q Φ _ G' i s.inputSupport gap,←compact_mass P Q Φ _ G i s.inputSupport s.gapSupport]
    exact s.mass i hi
  · intro i hi j hj
    by_cases h : j.val ∈ G
    · exact s.causal i hi ⟨j.val,h⟩ hj
    · simp [compactGaps,row,fun x => s.gapSupport x j.val h] at hj
  · intro i hi a
    rw [compact_identity P Q Φ _ G' i s.inputSupport gap,
      ←compact_identity P Q Φ _ G i s.inputSupport s.gapSupport]
    exact s.identity i hi a

theorem System.addPivots (s : System P Q D X good G Φ) (old : G.card ≤ 10*n)
    (pivots : J.card ≤ 2*n) (hn : 16≤n) (hs : sourceLimit n ≤ 2*n) :
    System P Q D X good (G ∪ J) Φ :=
  s.transfer subset_union_left ((card_union_le _ _).trans (by omega)) hn hs

end XYSort.Cross
end

-- Solutions.BinRows
section
namespace XYSort.RAM.Bins
open Blocks Finset Signed
variable {n q M : ℕ} {F good J : Finset (Fin M)} {δ : Fin M → ℝ}
    {g : Fin M → Fin q → ℤ} {c : Fin M → F → ℤ} {u : Fin q → ℝ}
    {α : Fin M → Fin M → ℚ} {w : J → ℕ}
structure Equations (n : ℕ) (good J F : Finset (Fin M)) (α : Fin M → Fin M → ℚ)
    (δ : Fin M → ℝ) (g : Fin M → Fin q → ℤ) (c : Fin M → F → ℤ) (u : Fin q → ℝ) : Prop where
  basis : PivotBasis (ratRows g) good J α
  sub : J ⊆ F
  size : q + Fintype.card F < n^50
  mono : Monotone δ
  pos : ∀ t, 0 < δ t
  mass : ∀ t ∈ good, Forest.mass (c t) ≤ n^4
  causal : ∀ t ∈ good, ∀ j : F, c t j ≠ 0 → j.val ≤ t
  identity : ∀ t ∈ good, Forest.eval u (g t) + Forest.eval (δ ∘ Subtype.val) (c t) = 2 * δ t

structure Weights (n q : ℕ) (good J : Finset (Fin M)) (α : Fin M → Fin M → ℚ) (w : J → ℕ) :
    Prop where
  budget : (∑ j, w j) ≤ q*(5*ell n+3)
  coeff : ∀ t ∈ good, ∀ j ∈ J.filter (· ≤ t),
    |(α t j : ℝ)| ≤ 2^(∑ i ∈ J.filter (fun i => j ≤ i ∧ i ≤ t), extendWeight w i)

variable (h : Equations n good J F α δ g c u) (L : Layout (enumTimes F) δ)
include h
theorem Equations.row_bin (t) (ht : t ∈ good) : L.bin t<L.N ∧ L.μ (L.bin t)≤δ t := by
  obtain ⟨j,hj,le⟩ := exists_listed_le g h.basis u Subtype.val δ (c t) ht (h.pos t)
    (h.causal t ht) (h.identity t ht)
  have mem : j∈F := by
    rcases mem_union.mp hj with hj|hj
    · exact h.sub hj
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    exact i.property
  exact L.lower _ ⟨j,(Layout.listed_iff _).mpr mem,le⟩

theorem Equations.weight_sum (hw : Weights n q good J α w) :
    (∑ i ∈ range L.N, binWeight J L.bin (extendWeight w) i) ≤ q * (5*ell n+3) := by
  rw [sum_weights _ _ (fun i hi => (h.row_bin L _ (h.basis.subset hi)).1)]
  exact hw.budget

theorem Equations.pivot_size (hn : 16≤n) (j : J) :
    |Forest.eval u (g j)| ≤ 2 * (n:ℝ)^5 * L.μ (L.bin j) := by
  have hj := h.basis.subset j.property
  have hj' := L.on_list ⟨j,h.sub j.property⟩
  refine Blocks.pivot_size (by omega) (L.pos _ hj'.1) hj'.2.2 ?_
  refine (Forest.gap_stability_scalar (D:=δ ∘ (Subtype.val : F → Fin M))
    (by omega) (h.pos j) (h.mass _ hj) (h.identity _ hj)
    (fun i hi => ⟨(h.pos _).le,h.mono (h.causal _ hj i hi)⟩) ?_).1
  intro i _
  rw [sub_self,abs_zero]
  exact div_nonneg (h.pos _).le (by positivity)

theorem Equations.pivot_eval (t : Fin M) (ht : t ∈ good) :
    (∑ j : J, (α t j : ℝ) * Forest.eval u (g j)) +
      Forest.eval ((δ ∘ Subtype.val) ∘ L.coord) (c t ∘ L.coord) = 2 * δ t := by
  rw [sum_coe_sort J (fun j => (α t j : ℝ) * Forest.eval u (g j)),
    ← Blocks.pivot_eval g h.basis u t ht,eval_reindex]
  exact h.identity _ ht

theorem Equations.pivot_time (t : Fin M) (j : J) (hj : (α t j : ℝ) ≠ 0) : j.val ≤ t := by
  by_contra! late
  exact hj (by rw [h.basis.causal _ _ (Or.inr late)];simp)

omit h in
theorem equations_of_system {K : ℕ} {X : RoundTape n} {D : Cross.HeavyData n M K}
    {P Q : Fin M → IndexPair n} {Φ : Input n → Cross.MixedCoord n M K → ℤ}
    (sys : Cross.System P Q D X good F Φ) (a : Input n → ℝ) (sub : J ⊆ F)
    (basis : PivotBasis (ratRows (Cross.compactInputs P Q Φ (Cross.sources D X))) good J α)
    (mono : Monotone (gap P Q a)) (pos : ∀ i, 0 < gap P Q a i) :
    Equations n good J F α (gap P Q a) (Cross.compactInputs P Q Φ (Cross.sources D X))
      (Cross.compactGaps P Q Φ F) (Sum.elim a (D.w a) ∘ coordOf (Cross.sources D X)) :=
  ⟨basis,sub,sys.size,mono,pos,fun t ht => (Nat.le_add_left _ _).trans (sys.mass t ht),
    sys.causal,fun t ht => sys.identity t ht a⟩

end XYSort.RAM.Bins
end

-- Solutions.BinValid
section
namespace XYSort.RAM.Bins
open Blocks Finset
variable {n q M : ℕ} {F good J : Finset (Fin M)} {δ : Fin M → ℝ}
    {g : Fin M → Fin q → ℤ} {c : Fin M → F → ℤ} {u : Fin q → ℝ}
    {α : Fin M → Fin M → ℚ} {w : J → ℕ} {s z : Data}
variable {L : Layout (enumTimes F) δ} {rep : ∀ b, ℕ → Fin (L.sizes b) → Fin (L.sizes b)}
set_option maxHeartbeats 1000000 in
theorem valid (hn : 16≤n) (h : Equations n good J F α δ g c u)
    (hw : Weights n q good J α w) (dig : Reps n s L rep)
    (result : Cut.Result z n L.N (Cut.W L.bin w) good L.bin) :
    Valid (plan L α w rep (z.reg 39)) n (Hpar n) (digitDepth n) digitRounds good
      Subtype.val g c := by
  have coeff (t) (ht : t∈good) :=
    coefficient_by_time (α:=fun j => (α t j : ℝ)) L.mono (hw.coeff t ht)
  have count : L.N ≤ q + Fintype.card F := by
    rw [Fintype.card_coe]; exact L.size.trans (Nat.le_add_left _ _)
  refine ⟨h.basis,count,L.mono,fun t ht => (h.row_bin L t ht).1,L.coord_bin,
    h.weight_sum L hw,coeff,dig.count,result.min.1,result.min.2.2,?_⟩
  have hcount : Fintype.card J + Fintype.card (Listed L.sizes) < n^50 := by
    rw [Fintype.card_congr L.coord,Fintype.card_coe]
    exact (Nat.add_le_add_right h.basis.size _).trans_lt h.size
  have hℓ : n ≤ 2^(ell n) :=
    (show n ≤ 2*n by omega).trans (Nat.le_pow_clog (by decide) _)
  refine ⟨fun j : J => Forest.eval u (g j),
    fun b => residual (δ ∘ L.atTime b) (rep b),?_⟩
  intro t ht keep
  obtain ⟨bin,lower⟩ := h.row_bin L t ht
  have safe := kept_safe (W:=Cut.W L.bin w) (H:=Hpar n) (r:=z.reg 39) (ℓ:=ell n)
    ht bin keep
  refine feasible_row (by omega) hℓ hcount safe (fun i hi => L.double i (by omega))
    (fun i hi => L.pos _ (hi.trans_lt bin)) lower
    (fun j : J => L.bin j) gapBin (fun j => (α t j : ℝ)) (c t ∘ L.coord)
    (fun j => Forest.eval u (g j)) ((δ ∘ Subtype.val) ∘ L.coord)
    (represented rep digitRounds (fun b => residual (δ ∘ L.atTime b) (rep b)))
    (fun j hj => L.mono (h.pivot_time t j hj)) ?_ (fun j _ => h.pivot_size L hn j)
    ((mass_reindex L.coord _).le.trans (h.mass t ht)) ?_ (fun i _ => dig.approx hn i)
    (h.pivot_eval L t ht)
  · intro j hj
    exact coeff t ht j.val (mem_filter.mpr ⟨j.property,h.pivot_time t j hj⟩)
  · intro i hi
    have late := h.causal t ht (L.coord i) hi
    exact ⟨(L.coord_bin i).trans_le (L.mono late),
      (L.local_width i).1,(L.local_width i).2,h.mono late⟩

end XYSort.RAM.Bins
end

-- Solutions.GramChron
section
namespace XYSort.RAM.Gram
open Blocks Finset Matrix InnerProductSpace
variable {M k q : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem gs_restrict (f : Fin k → E) {i : ℕ} (hi : i≤k) (a : Fin i) :
    gramSchmidt ℝ (f ∘ Fin.castLE hi) a = gramSchmidt ℝ f (Fin.castLE hi a) := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    rw [gramSchmidt_def,gramSchmidt_def]
    apply congrArg (f (Fin.castLE hi a) - ·)
    refine sum_bij (fun b _ => Fin.castLE hi b) (fun b hb => mem_Iio.mpr (show b < a from mem_Iio.mp hb))
      (fun b _ c _ he => Fin.ext (congrArg (@Fin.val k) he)) ?_ ?_
    · intro b hb
      have lt : b.val < a.val := (show b < Fin.castLE hi a from mem_Iio.mp hb)
      exact ⟨⟨b.val,lt.trans a.isLt⟩,mem_Iio.mpr lt,rfl⟩
    · intro b hb
      rw [ih b (mem_Iio.mp hb)]
      rfl

theorem delta_eq (g : Fin M → Fin q → ℤ) (e : Fin k → Fin M) (i : ℕ) (hi : i≤k) :
    (delta g e i hi : ℝ) =
      (∏ j : Fin i, ‖gramSchmidt ℝ (euclid g e) (Fin.castLE hi j)‖)^2 := by
  let Z := Matrix.of fun a b : Fin i =>
    ∑ j, g (e (Fin.castLE hi a)) j * g (e (Fin.castLE hi b)) j
  have mat : (Int.castRingHom ℝ).mapMatrix Z = gram ℝ (euclid g e ∘ Fin.castLE hi) := by
    ext a b
    rw [gram_apply,Function.comp_apply,Function.comp_apply,euclid,euclid,PivotBasis.euclid_inner]
    simp [Z,ratRows]
  have eq : (delta g e i hi : ℝ) = (gram ℝ (euclid g e ∘ Fin.castLE hi)).det :=
    ((Int.castRingHom ℝ).map_det Z).trans (congrArg Matrix.det mat)
  rw [eq,gram_det_product]
  simp only [gs_restrict]

theorem delta_zero (g : Fin M → Fin q → ℤ) (e : Fin k → Fin M) :
    delta g e 0 (Nat.zero_le _) = 1 := by simp [delta]

theorem delta_step (g : Fin M → Fin q → ℤ) (e : Fin k → Fin M) (j : Fin k) :
    (delta g e (j.val+1) j.isLt : ℝ) =
      (delta g e j.val j.isLt.le : ℝ) * ‖gramSchmidt ℝ (euclid g e) j‖^2 := by
  rw [delta_eq,delta_eq,Fin.prod_univ_castSucc,mul_pow]
  rfl

theorem delta_pos {g : Fin M → Fin q → ℤ} {e : Fin k → Fin M}
    (ind : LinearIndependent ℝ (euclid g e)) (i : ℕ) (hi : i≤k) :
    0 < delta g e i hi := by
  have pos : 0 < (∏ j : Fin i, ‖gramSchmidt ℝ (euclid g e) (Fin.castLE hi j)‖) :=
    prod_pos (fun j _ => norm_pos_iff.mpr (gramSchmidt_ne_zero _ ind))
  have : 0 < (delta g e i hi : ℝ) := by rw [delta_eq]; positivity
  exact_mod_cast this

end XYSort.RAM.Gram
end

-- Solutions.GramBits
section
namespace XYSort.RAM.Gram
open Blocks Finset Matrix InnerProductSpace
variable {M k q n : ℕ} {g : Fin M → Fin q → ℤ} {e : Fin k → Fin M}
theorem bits_range (ind : LinearIndependent ℝ (euclid g e)) (i : ℕ) (hi : i≤k) :
    (2:ℝ)^bits g e i hi ≤ (delta g e i hi : ℝ) ∧
      (delta g e i hi : ℝ) < 2^(bits g e i hi+1) := by
  have pos := delta_pos ind i hi
  have h := Nat.pow_log_le_self 2 (show (delta g e i hi).toNat ≠ 0 by omega)
  have a := Nat.lt_pow_succ_log_self (by decide : 1<2) (delta g e i hi).toNat
  have eq : ((delta g e i hi).toNat : ℝ) = (delta g e i hi : ℝ) := by
    rw [←Int.cast_natCast,Int.toNat_of_nonneg pos.le]
  rw [←eq]
  unfold bits
  exact_mod_cast And.intro h a

theorem pow_ell (n : ℕ) : (n:ℝ) ≤ 2^ell n := by
  exact_mod_cast ((show n≤2*n by omega).trans (Nat.le_pow_clog (by decide : 1<2) _))

theorem bits_step (ind : LinearIndependent ℝ (euclid g e))
    (bound : ∀ i, ‖euclid g e i‖ ≤ (n:ℝ)^5) (i : Fin k) :
    bits g e (i.val+1) i.isLt ≤ bits g e i.val i.isLt.le+10*ell n := by
  have gs : ‖gramSchmidt ℝ (euclid g e) i‖ ≤ (n:ℝ)^5 := by
    have h := gs_distance _ ind i 0 (Submodule.zero_mem _)
    rw [sub_zero] at h
    exact h.trans (bound i)
  have size : ‖gramSchmidt ℝ (euclid g e) i‖^2 ≤ 2^(10*ell n) := calc
    _ ≤ ((2:ℝ)^ell n)^(5*2) := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (norm_nonneg _) (gs.trans
        (pow_le_pow_left₀ (by positivity) (pow_ell _) _)) _
    _ = _ := by rw [←pow_mul,mul_comm (ell n)]
  have lt : (2:ℝ)^bits g e (i.val+1) i.isLt <
      2^(bits g e i.val i.isLt.le + 1 + 10*ell n) := calc
    _ ≤ (delta g e (i.val+1) i.isLt : ℝ) := (bits_range ind _ _).1
    _ = _ := delta_step g e i
    _ ≤ _ := mul_le_mul_of_nonneg_left size (by exact_mod_cast (delta_pos ind i.val i.isLt.le).le)
    _ < 2^(bits g e i.val i.isLt.le + 1 + 10*ell n) := by
      rw [pow_add]
      exact mul_lt_mul_of_pos_right (bits_range ind _ _).2 (by positivity)
  have := (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp lt
  omega

theorem bits_bound (ind : LinearIndependent ℝ (euclid g e))
    (bound : ∀ i, ‖euclid g e i‖ ≤ (n:ℝ)^5) (i : ℕ) (hi : i≤k) :
    bits g e i hi ≤ i*(10*ell n) := by
  induction i with
  | zero => simp [bits,delta_zero]
  | succ i ih =>
    rw [Nat.succ_mul]
    exact (bits_step ind bound ⟨i,hi⟩).trans (Nat.add_le_add_right (ih (by omega)) _)

theorem weight_lower (ind : LinearIndependent ℝ (euclid g e)) (n : ℕ) (i : Fin k) :
    4*(n:ℝ)^5 ≤ ‖gramSchmidt ℝ (euclid g e) i‖ * 2^weight n g e i := by
  let a := bits g e i.val i.isLt.le
  let b := bits g e (i.val+1) i.isLt
  let w := weight n g e i
  have exp : (10*ell n+4)+(a+1) ≤ b+2*w := by
    unfold w weight a b
    omega
  have base : (4*(n:ℝ)^5)^2 ≤ 2^(10*ell n+4) := calc
    _ ≤ (4*((2:ℝ)^ell n)^5)^2 := pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (pow_ell _) _) (by positivity)) _
    _ = _ := by rw [mul_pow,←pow_mul,←pow_mul,pow_add,show ell n*(5*2)=10*ell n by ring];ring
  have pos : 0 < (delta g e i.val i.isLt.le : ℝ) := by exact_mod_cast delta_pos ind i.val i.isLt.le
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  apply le_of_mul_le_mul_left _ pos
  calc
    _ ≤ (2:ℝ)^(a+1) * 2^(10*ell n+4) :=
      mul_le_mul (bits_range ind _ _).2.le base (by positivity) (by positivity)
    _ ≤ (2:ℝ)^b * 2^(2*w) := by
      rw [mul_comm,←pow_add,←pow_add]
      exact pow_le_pow_right₀ (by norm_num) exp
    _ ≤ (delta g e (i.val+1) i.isLt : ℝ) * 2^(2*w) :=
      mul_le_mul_of_nonneg_right (bits_range ind _ _).1 (by positivity)
    _ = _ := by rw [delta_step,mul_assoc,mul_pow,mul_comm 2 w,pow_mul]

end XYSort.RAM.Gram
end

-- Solutions.GramBudget
section
namespace XYSort.RAM.Gram
open Blocks Finset InnerProductSpace
variable {M k q n : ℕ} {g : Fin M → Fin q → ℤ} {e : Fin k → Fin M}
    {good J : Finset (Fin M)} {α : Fin M → Fin M → ℚ}
theorem weight_sum (ind : LinearIndependent ℝ (euclid g e))
    (bound : ∀ i, ‖euclid g e i‖ ≤ (n:ℝ)^5) :
    (∑ i, weight n g e i) ≤ k*(5*ell n+3) := by
  have part (j : ℕ) (hj : j≤k) :
      2*(∑ i : Fin j, weight n g e (Fin.castLE hj i)) + bits g e j hj ≤ j*(10*ell n+6) := by
    induction j with
    | zero => simp [bits,delta_zero]
    | succ j ih =>
      have step := bits_step ind bound ⟨j,hj⟩
      specialize ih (Nat.le_of_succ_le hj)
      rw [Fin.sum_univ_castSucc,Nat.succ_mul j]
      change 2*((∑ i : Fin j, weight n g e (Fin.castLE (Nat.le_of_succ_le hj) i)) +
        ((10*ell n+6+bits g e j _-bits g e (j+1) _)/2)) + _ ≤ _
      change bits g e (j+1) hj ≤ bits g e j _ + _ at step
      omega
  have h : 2*(∑ i, weight n g e i) + bits g e k le_rfl ≤ k*(10*ell n+6) := part k le_rfl
  rw [show k*(10*ell n+6)=2*(k*(5*ell n+3)) by ring] at h
  omega

theorem weights_eq (n : ℕ) (g : Fin M → Fin q → ℤ) (J : Finset (Fin M)) (i : Fin J.card) :
    weights n g J (J.orderIsoOfFin rfl i)=weight n g (J.orderEmbOfFin rfl) i := by
  simp [weights]

theorem data (basis : PivotBasis (ratRows g) good J α) (hn : 0<n)
    (hg : ∀ t ∈ good, Forest.mass (g t) ≤ n^4) :
    LinearIndependent ℝ (euclid g (J.orderEmbOfFin rfl)) ∧
    (∀ i, ‖euclid g (J.orderEmbOfFin rfl) i‖ ≤ (n:ℝ)^5) ∧
    (∀ i ∈ good, ‖PivotBasis.euclid q (ratRows g i)‖ ≤ (n:ℝ)^5) := by
  obtain ⟨row,ind,_⟩ := basis.euclid_data hn (fun t ht => ⟨g t,fun _ => rfl,hg t ht⟩)
  exact ⟨ind.comp (J.orderIsoOfFin rfl) (J.orderIsoOfFin rfl).injective,
    fun i => row _ (basis.subset (J.orderEmbOfFin_mem rfl i)),row⟩

theorem weights_spec (basis : PivotBasis (ratRows g) good J α) (hn : 0<n)
    (hg : ∀ t ∈ good, Forest.mass (g t) ≤ n^4) :
    Bins.Weights n q good J α (weights n g J) := by
  obtain ⟨ind,bound,row⟩ := data basis hn hg
  let e := J.orderIsoOfFin rfl
  constructor
  · rw [← e.toEquiv.sum_comp (weights n g J)]
    simp only [OrderIso.coe_toEquiv,e,weights_eq]
    exact (weight_sum ind bound).trans (Nat.mul_le_mul_right _ basis.size)
  · apply pivot_coefficients basis (PivotBasis.euclid q) _ hn row
    intro j y hy
    let i := e.symm j
    have sub : ((fun b : J => PivotBasis.euclid q (ratRows g b)) '' Set.Iio j) ⊆
        euclid g (J.orderEmbOfFin rfl) '' Set.Iio i := by
      rintro _ ⟨b,hb,rfl⟩
      refine ⟨e.symm b,e.symm.strictMono hb,?_⟩
      change PivotBasis.euclid q (ratRows g (e (e.symm b))) = _
      rw [e.apply_symm_apply]
    have dist := gs_distance _ ind i y (Submodule.span_mono sub hy)
    have eq : euclid g (J.orderEmbOfFin rfl) i = PivotBasis.euclid q (ratRows g j) := by
      change PivotBasis.euclid q (ratRows g (e (e.symm j))) = _
      rw [e.apply_symm_apply]
    rw [eq] at dist
    exact (weight_lower ind n i).trans (mul_le_mul_of_nonneg_right dist (by positivity))

end XYSort.RAM.Gram
end

-- Solutions.PivotGramRaw
section
namespace XYSort.RAM.PJ.GP
open Matrix Finset MS Pivot.Project
variable {n q p a b k N : ℕ} [NeZero p] {s v : Data}
omit [NeZero p] in
theorem span_row (q : ℕ) (i : Fin k) : i.val*q+q≤k*q := by
  rw [← Nat.succ_mul];exact Nat.mul_le_mul_right _ i.isLt

end XYSort.RAM.PJ.GP
end

-- Solutions.PivotGramRAM
section
namespace XYSort.RAM.PJ.GP
open FP MS Matrix Cross Signed Gap.OpMap
variable {n q M k w b a d : ℕ}
theorem cell_end (i : Fin k) (j : Fin q) (a w : ℕ) :
    a+i.val*(q*w)+j.val*w+w≤a+k*q*w := by
  have le : i.val*q+j.val+1≤k*q :=
    (show i.val*q+j.val+1≤ i.val*q+q by omega).trans (span_row q i)
  calc
    _ = a+(i.val*q+j.val+1)*w := by ring
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _

end XYSort.RAM.PJ.GP
end

-- Solutions.GramInitBounds
section
namespace XYSort.RAM.FP.GB
open MS Stack GramBatch Filter
variable {S : Fast.Scheme} {K k n q M : ℕ} {s z : Data} {U : Program}
theorem cap_powers (hn : 5000≤n) :
    5000*n≤n^2 ∧ 5000*n^2≤n^3 ∧ 5000*n^3≤n^4 ∧ 5000*n^4≤n^5 ∧
    5000*n^5≤n^6 ∧ 5000*n^6≤n^7 ∧ 5000*n^7≤n^8 ∧ 5000*n^8≤n^9 ∧
    5000*n^9≤n^10 ∧ 5000*n^10≤n^11 := by
  have h (i : ℕ) : 5000*n^i≤n^(i+1) := by rw [pow_succ'];exact Nat.mul_le_mul_right _ hn
  exact ⟨by simpa using h 1,h 2,h 3,h 4,h 5,h 6,h 7,h 8,h 9,h 10⟩

end XYSort.RAM.FP.GB
end

-- Solutions.LightBuild
section
namespace XYSort.RAM.Request
open MS Endpt Gap Cross Signed
set_option exponentiation.threshold 1100
variable {n M K : ℕ} {U : Program} {s v z : Data} {tag : Fin M → Fin (matchingCount n)}
    {P Q : Fin M → IndexPair n} {B : Batches tag P Q (lightR n) K} {T : RoundTape n}
theorem rows_mul (hn : 32≤n) (hm : M≤sampleLength n) : M*ell n ≤ n^2+1 := by
  have p : 0<ell n := Nat.clog_pos (by decide) (by omega)
  have den : 0<sampleDenom n := by unfold sampleDenom Lpar; positivity
  have hd : ell n ≤ sampleDenom n := by
    unfold sampleDenom Lpar
    rw [←pow_mul]
    simpa using Nat.pow_le_pow_right p (by decide : 1≤2*4)
  exact (Nat.mul_le_mul_left _ hd).trans ((Nat.le_div_iff_mul_le den).mp hm)

end XYSort.RAM.Request
end

-- Solutions.RecoverySpace
section
namespace XYSort.RAM.Request
open Finset Filter Signed Cross Gap Gap.OpMap Blocks Pivot.Project MS
open scoped Classical
set_option exponentiation.threshold 1100
variable {n K M q : ℕ} {s z : Data} {D : HeavyData n M K} {T : RoundTape n}
    {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
    {B : Batches tag P Q (lightR n) K} {hp : 0<n}
    {U : Program} {v : Words U n (spare n)}
    {J G good : Finset (Fin M)} {α : Fin M → Fin M → ℚ}
noncomputable def permute (D : HeavyData n M K) (T : RoundTape n) :=
  (orderedSrc D T).trans (sources D T).equivFin

theorem matrix_eq (i : Fin M) (j : Fin (sources D T).card) :
    matrixRows tag P Q D T hp i j = inputs tag P Q D T hp i (permute D T j) := by
  have eq : coordOf (sources D T) (permute D T j)=(orderedSrc D T j).val := by
    simp [coordOf,permute]
  rw [inputs,Cross.compactInputs,eq]
  rfl

theorem Selection.mass (h : Selection tag P Q D T hp J α) (i : Fin M)
    (hi : i∈goodRows tag P Q D T hp) : Forest.mass (matrixRows tag P Q D T hp i) ≤ n^4 := by
  have eq : Forest.mass (matrixRows tag P Q D T hp i) = Forest.mass (inputs tag P Q D T hp i) := by
    unfold Forest.mass
    simp only [matrix_eq]
    exact (permute D T).sum_comp (fun j => (inputs tag P Q D T hp i j).natAbs)
  exact eq.trans_le ((Nat.le_add_right _ _).trans (h.system.mass i hi))

theorem Selection.bound (h : Selection tag P Q D T hp J α) (i : Fin M)
    (hi : i∈goodRows tag P Q D T hp) (j : Fin (sources D T).card) :
    (matrixRows tag P Q D T hp i j).natAbs ≤ n^4 := by
  rw [matrix_eq]
  exact (single_le_sum (f:=fun j => (inputs tag P Q D T hp i j).natAbs)
    (fun _ _ => Nat.zero_le _) (mem_univ _)).trans ((Nat.le_add_right _ _).trans (h.system.mass i hi))

theorem Selection.independent (h : Selection tag P Q D T hp J α) :
    LinearIndependent ℝ (Gram.euclid (matrixRows tag P Q D T hp) (J.orderEmbOfFin rfl)) := by
  let e : Fin J.card → J := fun i => ⟨J.orderEmbOfFin rfl i,J.orderEmbOfFin_mem rfl i⟩
  exact h.order.real_independent.comp e
    (fun _ _ eq => (J.orderEmbOfFin rfl).injective (congrArg Subtype.val eq))

theorem Selection.equations (h : Selection tag P Q D T hp J α)
    (hn : 16≤n) (hs : sourceLimit n ≤ 2*n)
    (marks : Highlight.Markers s tag P Q D T hp G)
    (a : Input n → ℝ) (mono : Monotone (gap P Q a)) (pos : ∀ i, 0 < gap P Q a i) :
    Bins.Equations n (goodRows tag P Q D T hp) J (G ∪ J) α (gap P Q a)
      (inputs tag P Q D T hp) (compactGaps P Q (transforms tag P Q D T hp) (G ∪ J))
      (Sum.elim a (D.w a) ∘ coordOf (sources D T)) := by
  have bound := h.system.inputCount
  have sys := h.system.transfer marks.1 (marks.2.1.trans (by omega)) hn hs
  exact Bins.equations_of_system
    (sys.addPivots marks.2.1 (h.basis.size.trans (by omega)) hn hs)
    a subset_union_right h.basis mono pos

end XYSort.RAM.Request
end

-- Solutions.GramHigh
section
namespace XYSort.RAM.Gram
open MS Finset
variable {n M k q Q a b : ℕ} {g : Fin M → Fin q → ℤ} {e : Fin k → Fin M}
    {s z : Data} {P : Program}
structure High (s : Data) (a Q b : ℕ) : Prop where
  lt : b<Q
  fit : ∀ i<Q, s.mem (a+i)≤1
  high : s.mem (a+b)=1
  stop : ∀ i<Q, b < i → s.mem (a+i)=0

theorem high_of_code (ind : LinearIndependent ℝ (euclid g e))
    (bound : ∀ i, ‖euclid g e i‖ ≤ (n:ℝ)^5) (hk : k≤q)
    (wide : 200*(q+1)*ell n+32≤Q)
    (i : ℕ) (hi : i≤k) (code : FP.Code s Q a (delta g e i hi)) :
    High s a Q (bits g e i hi) := by
  have pos := delta_pos ind i hi
  let x := (delta g e i hi).toNat
  let b := bits g e i hi
  have hb : b<Q := by
    have h := (bits_bound ind bound i hi).trans (Nat.mul_le_mul_right _ (hi.trans hk))
    have huge : 200*(q+1)*ell n=200*(q*ell n)+200*ell n := by ring
    rw [show q*(10*ell n)=10*(q*ell n) by ring] at h
    unfold b
    omega
  have lo : 2^b≤x := Nat.pow_log_le_self _ (by omega)
  have up : x<2^(b+1) := Nat.lt_pow_succ_log_self (by decide) x
  have eq : FP.res Q (delta g e i hi) = x := by
    have lt := up.trans_le (Nat.pow_le_pow_right (by decide : 0<2) hb)
    have hx : delta g e i hi = (x:ℤ) := (Int.toNat_of_nonneg pos.le).symm
    rw [hx,FP.res_cast,Nat.mod_eq_of_lt lt]
  unfold FP.Code at code
  rw [eq] at code
  refine ⟨hb,fun j hj => (code j hj).trans_le (by omega),?_,?_⟩
  · have div : x/2^b=1 := by
      apply Nat.div_eq_of_lt_le
      · simpa using lo
      · simpa [pow_succ,mul_comm] using up
    rw [code _ hb,div]
  · intro j hj lt
    rw [code _ hj,Nat.div_eq_of_lt (up.trans_le (Nat.pow_le_pow_right (by decide) lt)),Nat.zero_mod]

def Seen (s : Data) (b i : ℕ) := s.reg 5≤b ∧ (b < i → s.reg 5=b)

def Kept (s z : Data) := ∀ j, j<2 ∨ 5<j → z.reg j=s.reg j

variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
theorem bit_run (rad : a+Q<radix P n) (ha : 2≤a) (i : ℕ) (hi : i<Q) (inp : High s a Q b)
    (one : s.reg 1=1) (zero : s.reg 9=0) (ptr : s.reg 6=a) (cur : s.reg 2=1+i)
    (seen : Seen s b i) :
    ∃ t≤6, ∃ z, Exec P X Y tape bit s t z ∧
      (∀ j, j≠3 → j≠4 → j≠5 → z.reg j=s.reg j) ∧ z.mem=s.mem ∧ Seen z b (i+1) := by
  let c := calculate P X Y tape s scanOps
  have run : Exec P X Y tape (straight scanOps) s 3 c := straight_exec P X Y scanOps tape s
  have sub : (1+i+radix P n-1)%radix P n=i := by
    rw [show 1+i+radix P n-1=i+radix P n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  have keep : ∀ j, j≠3 → j≠4 → c.reg j=s.reg j := by
    intro j h h'
    simp only [c,scanOps,calculate,Prim.eval,Data.write,h,h',if_false]
  have fit : a+i<radix P n := by omega
  have val : s.mem (a+i)<radix P n := (inp.fit _ hi).trans_lt (by omega)
  have eq : c.reg 3=i ∧ c.reg 4=s.mem (a+i) := by
    simp (config:={decide:=true}) only [c,scanOps,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,cur,one,sub,ptr,Nat.mod_eq_of_lt fit,Nat.mod_eq_of_lt val,and_self]
  have z0 := (keep 9 (by decide) (by decide)).trans zero
  by_cases low : c.reg 4≤c.reg 9
  · have ne : i≠b := by
      intro he
      have f := inp.high
      rw [he] at eq
      omega
    refine ⟨4,by decide,c,.seq run (.ifTrue low .skip),fun j h k _ => keep j h k,rfl,?_⟩
    exact ⟨seen.1,fun h => seen.2 (by omega)⟩
  · have le : i≤b := le_of_not_gt (fun bad => low (by rw [eq.2,inp.stop _ hi bad,z0]))
    refine ⟨6,by decide,_,.seq run (.ifFalse low (.prim (.bin 5 .add 3 9))),?_,rfl,?_⟩
    · intro j h k l
      simp only [Prim.eval,Data.write,l,if_false]
      exact keep j h k
    · change (c.reg 3+c.reg 9)%radix P n≤b ∧ (b < i+1 → (c.reg 3+c.reg 9)%radix P n=b)
      rw [eq.1,z0,add_zero,Nat.mod_eq_of_lt (by omega)]
      omega

theorem scan_run (rad : a+Q<radix P n) (ha : 2≤a) (inp : High s a Q b)
    (one : s.reg 1=1) (zero : s.reg 9=0) (ptr : s.reg 6=a) (cur : s.reg 2=1)
    (len : s.reg 140=Q) (start : s.reg 5=0) :
    ∃ t≤9*Q+2, ∃ z, Exec P X Y tape scan s t z ∧ Kept s z ∧ z.mem=s.mem ∧ z.reg 5=b := by
  let I (i : ℕ) (z : Data) := Kept s z ∧ z.mem=s.mem ∧ Seen z b i
  have init : I 0 s := ⟨fun _ _ => rfl,rfl,by omega,by omega⟩
  obtain ⟨t,z,ez,_,ht,_,_,_,k,m,h⟩ := exec_range_bounds P X Y tape s bit I
    (fun _ => 0) (fun _ => 6) (cur:=2) (last:=140) (one:=1) (base:=1) (m:=Q)
    (by decide) (by decide) (by omega) (by omega) cur (by omega) one init (by
      rintro i hi d w cur' len' one' ⟨keep,mem,seen⟩
      have inp' : High d a Q b := by
        refine ⟨inp.lt,?_,?_,?_⟩
        · rw [mem];exact inp.fit
        · rw [mem];exact inp.high
        · rw [mem];exact inp.stop
      obtain ⟨u,hu,c,ec,kc,mc,out⟩ := bit_run P X Y w d rad ha i hi inp' one'
        ((keep _ (by decide)).trans zero) ((keep _ (by decide)).trans ptr) cur' seen
      refine ⟨u,c,ec,Nat.zero_le _,hu,(kc _ (by decide) (by decide) (by decide)).trans cur',
        (kc _ (by decide) (by decide) (by decide)).trans len',
        (kc _ (by decide) (by decide) (by decide)).trans one',?_,mc.trans mem,out⟩
      intro j hj
      simp only [Data.write,show j≠2 by omega,if_false]
      exact (kc _ (by omega) (by omega) (by omega)).trans (keep _ hj))
  rw [rangeCost_const] at ht
  exact ⟨t,ht,z,ez,k,m,h.2 inp.lt⟩

end XYSort.RAM.Gram
end

-- Solutions.GramSetup
section
namespace XYSort.RAM.Gram
open MS Finset
variable {n M k q Q R : ℕ} {s z : Data}
structure Room (n M k Q R : ℕ) : Prop where
  hn : 5000≤n
  hm : M≤n^2
  rows : k≤M
  tiny : 4*n≤n^2
  small : n^2≤n^4
  high : n^4≤n^5
  log : 10*ell n+6≤Q
  radix : 300*n^5+(k+1)*Q<R

theorem room (hn : 5000≤n) (hm : M≤n^2) (hk : k≤M) (wide : 200*(q+1)*ell n+32≤Q)
    (rad : 300*n^5+(k+1)*Q<R) : Room n M k Q R := by
  have lim : 200*ell n≤200*(q+1)*ell n :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by omega))
  exact ⟨hn,hm,hk,by rw [sq];exact Nat.mul_le_mul_right _ (by omega),
    Nat.pow_le_pow_right (by omega) (by decide),Nat.pow_le_pow_right (by omega) (by decide),
    by omega,rad⟩

def initTime (n : ℕ) := Request.logTime n + 16

def Regs (n Q : ℕ) (s : Data) :=
  Base n s ∧ s.reg 10=10*ell n+6 ∧ s.reg 12=29*n^5 ∧ s.reg 13=229*n^5 ∧
  s.reg 14=300*n^5 ∧ s.reg 16=2 ∧ s.reg 140=Q

def Stable (s z : Data) := ∀ j, j<2 ∨ j=9 ∨ 25≤j → z.reg j=s.reg j

theorem init_bound (hn : 5000≤n) : initTime n ≤ 100*n^2 := by
  have log := (Request.ell_space (n:=n) (by omega)).2
  have sqn : n≤n^2 := by rw [sq];exact Nat.le_mul_of_pos_left n (by omega)
  unfold initTime Request.logTime
  omega

variable (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n)) (s : Data)
open Request in
set_option maxHeartbeats 850000 in
theorem gram_log (sp : Room n M k Q (radix U n)) (base : Base n s) :
    ∃ z, Exec U X Y tape logCmd s (Request.logTime n) z ∧ Request.Kept s z ∧ z.mem=s.mem ∧
      z.reg 3=2*n ∧ z.reg 4=s.reg 4 ∧ z.reg 5=ell n := by
  obtain ⟨hn,_,_,tiny,small,mid,big,rad⟩ := sp
  obtain ⟨pow,le⟩ := ell_space (n:=n) (by omega)
  have final : 2*n ≤ 2^ell n := Nat.le_pow_clog (by decide) _
  let I (i : ℕ) (a : Data) := Request.Kept s a ∧ a.mem=s.mem ∧ a.reg 3=2*n ∧ a.reg 4=s.reg 4 ∧
    a.reg 5=i ∧ a.reg 6=2*n-1 ∧ a.reg 7=2^i
  let a := calculate U X Y tape s logInit
  have sub : (2*n+radix U n-1)%radix U n=2*n-1 := by
    rw [show 2*n+radix U n-1=2*n-1+radix U n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  have init : I 0 a := by
    refine ⟨?_,rfl,?_,rfl,Nat.zero_mod _,?_,Nat.mod_eq_of_lt (by omega)⟩
    · intro j hj
      simp only [a,logInit,calculate,Prim.eval,Data.write,show j≠3 by omega,show j≠5 by omega,
        show j≠6 by omega,show j≠7 by omega,if_false]
    all_goals simp (config := {decide := true}) only [a,logInit,calculate,Prim.eval,Data.write,Op.eval,if_true,
      if_false,base.1,base.2.1,←two_mul,Nat.mod_eq_of_lt (show 2*n<radix U n by omega),sub]
  obtain ⟨z,ez,st,mem,h3,h4,h5,_⟩ :=
    iterate U X Y (dropTape tape 4) a 7 6 (straight logBody) 2 (ell n) I init (by
      rintro b ⟨_,_,_,_,_,b6,b7⟩
      omega) (by
      rintro i hi b ⟨keep,mem,b3,b4,b5,b6,b7⟩
      have lt : 2^i < 2*n := Nat.pow_lt_of_lt_clog hi
      have b1 := (keep 1 (by decide)).trans base.2.1
      refine ⟨by omega,?_⟩
      intro t
      refine ⟨_,straight_exec U X Y logBody t b,?_,mem,b3,b4,?_,b6,?_⟩
      · intro r hr
        simp only [logBody,calculate,Prim.eval,Data.write,show r≠5 by omega,show r≠7 by omega,if_false]
        exact keep _ hr
      · change (b.reg 5+b.reg 1)%radix U n=_
        rw [b5,b1,Nat.mod_eq_of_lt (by omega)]
      · change (b.reg 7+b.reg 7)%radix U n=_
        rw [b7,Nat.mod_eq_of_lt (by omega),←Nat.mul_two,←Nat.pow_succ])
  exact ⟨z,.seq (straight_exec U X Y logInit tape s) ez,st,mem,h3,h4,h5⟩

set_option maxHeartbeats 1200000 in
theorem init_run (sp : Room n M k Q (radix U n)) (base : Base n s) (len : s.reg 140=Q) :
    ∃ z, Exec U X Y tape init s (initTime n) z ∧ Stable s z ∧ z.mem=s.mem ∧
      Regs n Q z ∧ z.reg 7=0 ∧ z.reg 11=1 := by
  obtain ⟨a,ea,sa,ma,_,_,r5⟩ := gram_log U X Y tape s sp base
  have ba := sa.base base
  have q := (sa _ (by decide)).trans len
  obtain ⟨_,_,_,_,_,_,_,_⟩ := sp
  have f0 : n^2<radix U n := by omega
  have f1 : n^4<radix U n := by omega
  have f2 : n^5<radix U n := by omega
  have f3 : 29<radix U n := by omega
  have f4 : 229<radix U n := by omega
  have f5 : 300<radix U n := by omega
  have f6 : 29*n^5<radix U n := by omega
  have f7 : 229*n^5<radix U n := by omega
  have f8 : 300*n^5<radix U n := by omega
  have f9 : 10<radix U n := by omega
  have f10 : 10*ell n<radix U n := by have h := (Request.ell_space (n:=n) (by omega)).2;omega
  have f11 : 6<radix U n := by omega
  have f12 : 10*ell n+6<radix U n := by have h := (Request.ell_space (n:=n) (by omega)).2;omega
  have f13 : 2<radix U n := by omega
  have f14 : 1<radix U n := by omega
  refine ⟨_,.seq ea (straight_exec U X Y setup _ _),?_,ma,⟨ba,?_⟩,Nat.zero_mod _,Nat.mod_eq_of_lt f14⟩
  · intro j hj
    simp only [setup,calculate,Prim.eval,Data.write,if_false,
      show j≠2 by omega,show j≠3 by omega,show j≠7 by omega,show j≠10 by omega,
      show j≠11 by omega,show j≠12 by omega,show j≠13 by omega,show j≠14 by omega,
      show j≠16 by omega]
    exact sa _ hj
  · simp (config:={decide:=true}) only [setup,calculate,Prim.eval,Data.write,Op.eval,if_true,if_false,
      ba.1,r5,q,show n*n=n^2 by ring,show n^2*n^2=n^4 by ring,show n^4*n=n^5 by ring,
      Nat.mod_eq_of_lt f0,Nat.mod_eq_of_lt f1,Nat.mod_eq_of_lt f2,Nat.mod_eq_of_lt f3,
      Nat.mod_eq_of_lt f4,Nat.mod_eq_of_lt f5,Nat.mod_eq_of_lt f6,Nat.mod_eq_of_lt f7,
      Nat.mod_eq_of_lt f8,Nat.mod_eq_of_lt f9,Nat.mod_eq_of_lt f10,Nat.mod_eq_of_lt f11,
      Nat.mod_eq_of_lt f12,Nat.mod_eq_of_lt f13,and_self]

end XYSort.RAM.Gram
end

-- Solutions.GramWrite
section
namespace XYSort.RAM.Gram
open MS Finset
variable {n M k q Q R : ℕ} {s z : Data} {e : Fin k → Fin M} {g : Fin M → Fin q → ℤ}
def Hold (s z : Data) := ∀ j, j<2 ∨ j=9 ∨ 10≤j → z.reg j=s.reg j

theorem Regs.move (r : Regs n Q s) (h : Hold s z) : Regs n Q z := by
  obtain ⟨⟨a,b,c⟩,d,e,f,g,i,j⟩ := r
  exact ⟨⟨(h _ (by decide)).trans a,(h _ (by decide)).trans b,(h _ (by decide)).trans c⟩,
    (h _ (by decide)).trans d,(h _ (by decide)).trans e,(h _ (by decide)).trans f,
    (h _ (by decide)).trans g,(h _ (by decide)).trans i,(h _ (by decide)).trans j⟩

theorem Room.ptr (r : Room n M k Q R) (i : Fin k) :
    300*n^5+(i.val+1)*Q+Q<R := by
  rw [Nat.add_assoc,← Nat.succ_mul]
  exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.succ_le_succ i.isLt)) _).trans_lt r.radix

variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
theorem read_run (sp : Room n M k Q (radix P n)) (r : Regs n Q s) (i : Fin k)
    (cur : s.reg 11=1+i.val) {b : ℕ} (inp : High s (300*n^5+(i.val+1)*Q) Q b) :
    ∃ t ≤ 9*Q+6, ∃ z, Exec P X Y tape (.seq (straight prep) scan) s t z ∧
      (∀ j, j<2 ∨ 6<j → z.reg j=s.reg j) ∧ z.mem=s.mem ∧ z.reg 5=b := by
  have ptr := sp.ptr i
  let a := calculate P X Y tape s prep
  have ea : Exec P X Y tape (straight prep) s 4 a := straight_exec P X Y prep tape s
  have k : ∀ j, j<2 ∨ 6<j → a.reg j=s.reg j := by
    intro j hj
    simp only [a,prep,calculate,Prim.eval,Data.write,if_false,
      show j≠2 by omega,show j≠5 by omega,show j≠6 by omega]
  have q := r.2.2.2.2.2.2
  have addr : a.reg 6=300*n^5+(i.val+1)*Q := by
    simp (config:={decide:=true}) only [a,prep,calculate,Prim.eval,Data.write,Op.eval,if_true,if_false,
      q,r.2.2.2.2.1,cur,Nat.add_comm 1 i.val,
      Nat.mod_eq_of_lt (show (i.val+1)*Q<radix P n by omega),
      Nat.mod_eq_of_lt (show 300*n^5+(i.val+1)*Q<radix P n by omega)]
  have ha := sp.hn
  have hb := sp.tiny
  have hc := sp.small
  have hd := sp.high
  obtain ⟨t,ht,z,ez,st,mem,out⟩ := scan_run P X Y (dropTape tape 4) a ptr (by omega)
    ⟨inp.lt,inp.fit,inp.high,inp.stop⟩ r.1.2.1 r.1.2.2 addr (Nat.mod_eq_of_lt (by omega)) q (Nat.zero_mod _)
  exact ⟨4+t,by omega,z,.seq ea ez,fun j hj => (st _ (by omega)).trans (k _ hj),mem,out⟩

theorem save_run (sp : Room n M k Q (radix P n)) (r : Regs n Q s) (i : Fin k)
    (cur : s.reg 11=1+i.val) (read : s.mem (29*n^5+i.val)=(e i).val)
    (x y : ℕ) (old : s.reg 7=x) (new : s.reg 5=y) (fit : x<Q) (fit' : y<Q)
    (slope : y ≤ x+10*ell n) :
    ∃ z, Exec P X Y tape (straight save) s 9 z ∧ Hold s z ∧ z.reg 7=y ∧
      ∀ j, z.mem j = if j=229*n^5+(e i).val then (10*ell n+6+x-y)/2 else s.mem j := by
  have size := sp.ptr i
  have lt : Q≤(i.val+1)*Q := Nat.le_mul_of_pos_left _ (by omega)
  obtain ⟨_,_,_,_,_,_,_,_⟩ := sp
  obtain ⟨⟨_,one,zero⟩,r10,r12,r13,_,r16,_⟩ := r
  let a := 10*ell n+6+x
  have af : a<radix P n := by unfold a;omega
  have sub : (a+radix P n-y)%radix P n=a-y := by
    rw [show a+radix P n-y=a-y+radix P n by unfold a;omega,Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  have idx : (1+i.val+radix P n-1)%radix P n=i.val := by
    rw [show 1+i.val+radix P n-1=i.val+radix P n by omega,Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  have f₁ : 29*n^5+i.val<radix P n := by omega
  have f₂ : (e i).val<radix P n := by omega
  have f₃ : 229*n^5+(e i).val<radix P n := by omega
  have f₄ : (a-y)/2<radix P n := by omega
  have f₅ : y<radix P n := by omega
  refine ⟨_,straight_exec P X Y save tape s,?_,?_,?_⟩
  · intro j hj
    simp only [save,calculate,Prim.eval,Data.write,Data.store,if_false,
      show j≠2 by omega,show j≠3 by omega,show j≠7 by omega]
  · change (s.reg 5+s.reg 9)%radix P n=_
    rw [new,zero,add_zero,Nat.mod_eq_of_lt f₅]
  · intro j
    unfold a at sub af f₄
    simp (config:={decide:=true}) only [save,calculate,Prim.eval,Data.write,Data.store,Op.eval,
      if_true,if_false,old,new,cur,one,r10,r12,r13,r16,idx,Nat.mod_eq_of_lt f₁,read,
      Nat.mod_eq_of_lt f₂,Nat.mod_eq_of_lt f₃,Nat.mod_eq_of_lt af,sub,Nat.mod_eq_of_lt f₄]

end XYSort.RAM.Gram
end

-- Solutions.GramEmit
section
namespace XYSort.RAM.Gram
open MS Finset
variable {n M k q Q R : ℕ} {s z : Data} {e : Fin k → Fin M} {g : Fin M → Fin q → ℤ}
structure Source (n Q : ℕ) (s : Data) (g : Fin M → Fin q → ℤ) (e : Fin k → Fin M) : Prop where
  inj : Function.Injective e
  list : ∀ i, s.mem (29*n^5+i.val)=(e i).val
  top : ∀ j (hj : j≤k), High s (300*n^5+j*Q) Q (bits g e j hj)
  rise : ∀ i : Fin k, bits g e (i.val+1) i.isLt ≤ bits g e i.val i.isLt.le+10*ell n

structure StateAt (n Q : ℕ) (s : Data) (g : Fin M → Fin q → ℤ) (e : Fin k → Fin M)
    (j : ℕ) (z : Data) : Prop where
  stable : Stable s z
  regs : Regs n Q z
  frame : Frame s z (229*n^5) M
  prev : ∀ h : j≤k, z.reg 7=bits g e j h
  done : ∀ i : Fin k, i.val<j → z.mem (229*n^5+(e i).val)=weight n g e i
  absent : ∀ t : Fin M, t ∉ Set.range e → z.mem (229*n^5+t.val)=s.mem (229*n^5+t.val)

theorem StateAt.emit {i : Fin k} {a : Data} (h : StateAt n Q s g e i.val a)
    (src : Source n Q s g e) (keep : Hold a z)
    (out : z.reg 7=bits g e (i.val+1) i.isLt)
    (mem : ∀ j, z.mem j=if j=229*n^5+(e i).val then weight n g e i else a.mem j) (R t : ℕ) :
    StateAt n Q s g e (i.val+1) (z.write R 11 t) := by
  have kept (j : ℕ) (hj : j<2 ∨ j=9 ∨ 12≤j ∨ j=10) : (z.write R 11 t).reg j=a.reg j := by
    simp only [Data.write,show j≠11 by omega,if_false]
    exact keep _ (by omega)
  refine ⟨fun j hj => (kept j (by omega)).trans (h.stable j hj),?_,?_,fun _ => out,?_,?_⟩
  · obtain ⟨⟨a₁,b,c⟩,d,f,g,i,l,m⟩ := h.regs
    exact ⟨⟨(kept _ (by decide)).trans a₁,(kept _ (by decide)).trans b,(kept _ (by decide)).trans c⟩,
      (kept _ (by decide)).trans d,(kept _ (by decide)).trans f,(kept _ (by decide)).trans g,
      (kept _ (by decide)).trans i,(kept _ (by decide)).trans l,(kept _ (by decide)).trans m⟩
  · intro j hj
    change z.mem j=_
    rw [mem,if_neg (by omega),h.frame _ hj]
  · intro j hj
    change z.mem _=_
    rw [mem]
    by_cases eq : j=i
    · subst j;rw [if_pos rfl]
    · have ne : (e j).val ≠ (e i).val := fun h => eq (src.inj (Fin.ext h))
      rw [if_neg (by omega),h.done j (by omega)]
  · intro j hj
    have ne : j.val ≠ (e i).val := fun h => hj ⟨i,Fin.ext h.symm⟩
    change z.mem _=_
    rw [mem,if_neg (by omega),h.absent j hj]

theorem step_run (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s a : Data)
    (sp : Room n M k Q (radix P n)) (src : Source n Q s g e) (i : Fin k)
    (h : StateAt n Q s g e i.val a) (cur : a.reg 11=1+i.val) :
    ∃ t ≤ 9*Q+15, ∃ z, Exec P X Y tape step a t z ∧ Hold a z ∧
      StateAt n Q s g e (i.val+1) (z.write (radix P n) 11 (1+i.val+1)) := by
  have top := src.top _ i.isLt
  have hm := sp.hm
  have hk := sp.rows
  have high := sp.high
  have small := sp.small
  have adj := h.frame (29*n^5+i.val) (by omega)
  have inp : High a (300*n^5+(i.val+1)*Q) Q (bits g e (i.val+1) i.isLt) := by
    refine ⟨top.lt,?_,?_,?_⟩
    · intro j hj;exact (h.frame _ (by omega)).trans_le (top.fit j hj)
    · exact (h.frame _ (by omega)).trans top.high
    · intro j hj lt;exact (h.frame _ (by omega)).trans (top.stop j hj lt)
  obtain ⟨t,ht,b,eb,kb,mb,num⟩ := read_run P X Y tape a sp h.regs i cur inp
  have hold : Hold a b := fun j hj => kb j (by omega)
  obtain ⟨z,ez,sz,v,mem⟩ :=
    save_run P X Y (dropTape tape t) b sp (h.regs.move hold) i ((hold _ (by decide)).trans cur)
      ((congrFun mb _).trans (adj.trans (src.list i))) _ _
      ((kb 7 (by decide)).trans (h.prev i.isLt.le)) num (src.top _ i.isLt.le).lt top.lt (src.rise i)
  have keep : Hold a z := fun j hj => (sz _ hj).trans (hold _ hj)
  rw [mb] at mem
  exact ⟨t+9,by omega,z,.seq eb ez,keep,h.emit src keep v mem _ _⟩

end XYSort.RAM.Gram
end

-- Solutions.GramMachine
section
namespace XYSort.RAM.Gram
open MS Finset Blocks
variable {n M k q Q : ℕ} {s z : Data} {e : Fin k → Fin M} {g : Fin M → Fin q → ℤ}
    {good J : Finset (Fin M)} {α : Fin M → Fin M → ℚ}
def cost (n k Q : ℕ) := 100*n^2+50*(k+1)*Q

structure Input (n Q : ℕ) (s : Data) (g : Fin M → Fin q → ℤ) (J : Finset (Fin M)) : Prop where
  base : Base n s
  width : s.reg 140=Q
  count : s.reg 141=J.card
  list : ∀ i : Fin J.card, s.mem (29*n^5+i.val)=(J.orderEmbOfFin rfl i).val
  blank : ∀ t : Fin M, t∉J → s.mem (229*n^5+t.val)=0
  code : ∀ i (hi : i≤J.card), FP.Code s Q (300*n^5+i*Q) (delta g (J.orderEmbOfFin rfl) i hi)

theorem Input.source (h : Input n Q s g J) (hn : 0<n)
    (wide : 200*(q+1)*ell n+32≤Q) (basis : PivotBasis (ratRows g) good J α)
    (hg : ∀ t ∈ good, Forest.mass (g t) ≤ n^4) :
    Source n Q s g (J.orderEmbOfFin rfl) := by
  obtain ⟨ind,bound,_⟩ := data basis hn hg
  exact ⟨(J.orderEmbOfFin rfl).injective,h.list,
    fun i hi => high_of_code ind bound basis.size wide _ hi (h.code _ hi),bits_step ind bound⟩

theorem Input.finish (h : Input n Q s g J)
    (out : StateAt n Q s g (J.orderEmbOfFin rfl) J.card z) (t : Fin M) :
    z.mem (229*n^5+t.val)=extendWeight (weights n g J) t := by
  by_cases ht : t∈J
  · have : t ∈ Set.range (J.orderEmbOfFin rfl) := by rwa [range_orderEmbOfFin]
    obtain ⟨i,rfl⟩ := this
    rw [out.done i i.isLt,extendWeight,dif_pos ht]
    exact (weights_eq n g J i).symm
  · have no : t ∉ Set.range (J.orderEmbOfFin rfl) := by rwa [range_orderEmbOfFin]
    rw [out.absent t no,h.blank _ ht,extendWeight,dif_neg ht]

theorem cost_bound {R : ℕ} (sp : Room n M k Q R) :
    initTime n+((9*Q+15+3)*k+2) ≤ cost n k Q := by
  have h := init_bound sp.hn
  have low := sp.log
  have le : (9*Q+15+3)*k≤(50*Q)*k := Nat.mul_le_mul_right _ (by omega)
  unfold cost
  rw [show 50*(k+1)*Q=50*Q*k+50*Q by ring]
  omega

variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
set_option maxHeartbeats 1000000 in
theorem run_source (sp : Room n M k Q (radix P n)) (base : Base n s)
    (width : s.reg 140=Q) (count : s.reg 141=k) (src : Source n Q s g e) :
    ∃ t≤cost n k Q, ∃ z, Exec P X Y tape cmd s t z ∧ StateAt n Q s g e k z := by
  obtain ⟨a,ea,sa,ma,ra,prev,cur⟩ := init_run P X Y tape s sp base width
  have st : StateAt n Q s g e 0 a := by
    refine ⟨sa,ra,fun j _ => congrFun ma j,?_,fun _ h => False.elim (by omega),
      fun _ _ => congrFun ma _⟩
    intro h
    simp [prev,bits,delta_zero]
  have count' := (sa 141 (by decide)).trans count
  have rad := sp.radix
  have hm := sp.hm
  have hk := sp.rows
  have high := sp.high
  have small := sp.small
  have tiny := sp.tiny
  have hn := sp.hn
  obtain ⟨t,z,ez,_,ht,_,_,_,final⟩ := exec_range_bounds P X Y
    (dropTape tape (initTime n)) a step (StateAt n Q s g e) (fun _ => 0) (fun _ => 9*Q+15)
    (cur:=11) (last:=141) (one:=1) (base:=1) (m:=k)
    (by decide) (by decide) (by omega) (by omega) cur (by omega) ra.1.2.1 st (by
      intro i hi b w c l u h
      obtain ⟨v,hv,d,ed,kd,o⟩ := step_run P X Y w s b sp src ⟨i,hi⟩ h c
      exact ⟨v,d,ed,Nat.zero_le _,hv,(kd _ (by decide)).trans c,(kd _ (by decide)).trans l,
        (kd _ (by decide)).trans u,o⟩)
  rw [rangeCost_const] at ht
  exact ⟨initTime n+t,(Nat.add_le_add_left ht _).trans (cost_bound sp),z,.seq ea ez,final⟩

theorem run (hn : 5000≤n) (hm : M≤n^2)
    (wide : 200*(q+1)*ell n+32≤Q) (rad : 300*n^5+(J.card+1)*Q<radix P n)
    (basis : PivotBasis (ratRows g) good J α) (hg : ∀ t ∈ good, Forest.mass (g t) ≤ n^4)
    (h : Input n Q s g J) :
    ∃ t≤cost n J.card Q, ∃ z, Exec P X Y tape cmd s t z ∧ Stable s z ∧
      Frame s z (229*n^5) M ∧ Bins.Weights n q good J α (weights n g J) ∧
      ∀ i : Fin M, z.mem (229*n^5+i.val)=extendWeight (weights n g J) i := by
  have sp := room hn hm ((card_le_univ J).trans_eq (Fintype.card_fin _)) wide rad
  obtain ⟨t,ht,z,ez,o⟩ :=
    run_source P X Y tape s sp h.base h.width h.count (h.source (by omega) wide basis hg)
  exact ⟨t,ht,z,ez,o.stable,o.frame,weights_spec basis (by omega) hg,h.finish o⟩

end XYSort.RAM.Gram
end

-- Solutions.DigitStage
section
namespace XYSort.RAM.Paths
open Finset
variable {n m t k K d : ℕ} {P : Program} {X Y : Fin n → ℝ}
  {C : Context P X Y m t} {f : Fin m → ℕ} {w : ℝ}
theorem Stage.inner (h : Stage C w K k f) (e : Extremes C f k)
    (p : 0<k) (mid : k<K) (sep : ∀ i, 2*K ≤ C.addr i)
    (inj : Function.Injective C.addr) : Stage C w K (k+1) (e.edit K) := by
  refine ⟨?_,split_width h e p mid sep inj⟩
  obtain ⟨S,hS,ok⟩ := h.labels
  refine ⟨S,by omega,?_⟩
  intro i
  rw [Extremes.edit]
  by_cases eq : f i=k
  · rw [if_pos eq,Extremes.child,if_neg mid.not_ge]
    left
    unfold Active
    split <;> omega
  · rw [if_neg eq]
    rcases ok i with active|done
    · unfold Active at active
      exact Or.inl (by unfold Active;omega)
    · exact Or.inr done

theorem Stage.leaf (h : Stage C w (2^d) k f) (e : Extremes C f k)
    (leaf : 2^d ≤ k) (hk : k < 2*(2^d)) (sep : ∀ i, 2*(2^d) ≤ C.addr i)
    (pos : 0≤w) : Stage C w (2^d) (k+1) (e.edit (2^d)) := by
  by_cases exist : ∃ i, f i=k
  case neg =>
    have eq : e.edit (2^d)=f := by
      funext i;rw [Extremes.edit,if_neg (fun a => exist ⟨i,a⟩)]
    rw [eq]
    obtain ⟨S,hS,ok⟩ := h.labels
    refine ⟨⟨S,by omega,?_⟩,h.width⟩
    intro i
    rcases ok i with active|done
    · have ne : f i ≠ k := fun a => exist ⟨i,a⟩
      unfold Active at active
      exact Or.inl (by unfold Active;omega)
    · exact Or.inr done
  obtain ⟨i,hi⟩ := exist
  obtain ⟨l,u,lo,_,hl,_,span⟩ := e.resolve hi
  have term (j) : e.edit (2^d) j = if f j=k then C.addr l else f j := by
    simp [Extremes.edit,Extremes.child,leaf,lo]
  obtain ⟨S,hS,ok⟩ := h.labels
  refine ⟨⟨insert l S,by have := card_insert_le l S;omega,?_⟩,?_⟩
  · intro j
    rw [term]
    split
    next hj =>
      refine Or.inr ⟨l,mem_insert_self _ _,rfl,sub_nonneg.mpr (span j hj).1,?_⟩
      have small := h.width j l (by omega) (hj.trans hl.symm)
      rw [hj] at small
      refine small.trans (div_le_div_of_nonneg_left pos (by positivity) ?_)
      rw [Nat.cast_pow,Nat.cast_ofNat]
      apply pow_le_pow_right₀ (by norm_num)
      exact (Nat.log_pow (by decide : 1<2) d).symm.trans_le (Nat.log_mono_right leaf)
    next hj =>
      rcases ok j with act|⟨r,hr,eq,hc⟩
      · unfold Active at act
        exact Or.inl (by unfold Active;omega)
      · exact Or.inr ⟨r,mem_insert_of_mem hr,eq,hc⟩
  · intro x y lt eq
    rw [term] at lt
    rw [term,term] at eq
    rw [term]
    have := sep l
    split_ifs at lt eq ⊢ <;> first | omega | exact h.width x y lt eq

theorem Stage.step (h : Stage C w (2^d) k f) (e : Extremes C f k)
    (p : 0<k) (hk : k < 2*(2^d)) (sep : ∀ i, 2*(2^d) ≤ C.addr i)
    (inj : Function.Injective C.addr) (pos : 0≤w) :
    Stage C w (2^d) (k+1) (e.edit (2^d)) := by
  rcases lt_or_ge k (2^d) with mid|leaf
  · exact h.inner e p mid sep inj
  · exact h.leaf e leaf hk sep pos

theorem Stage.done (h : Stage C w K (2*K) f) :
    ∃ r : Fin m → Fin m, (univ.image r).card ≤ min m K ∧
      ∀ i, f i=C.addr (r i) ∧ Close C w K i (r i) := by
  obtain ⟨S,hS,ok⟩ := h.labels
  have close (i) := (ok i).resolve_left (by unfold Active;omega)
  choose r hr spec using close
  refine ⟨r,le_min (by simpa using card_le_univ (univ.image r)) ?_,spec⟩
  refine (card_le_card ?_).trans (show S.card ≤ K by omega)
  intro i hi
  obtain ⟨j,_,rfl⟩ := mem_image.mp hi
  exact hr j

end XYSort.RAM.Paths
end

-- Solutions.DigitHeap
section
namespace XYSort.RAM.Paths
open MS Finset
variable {n m t a d : ℕ} {P : Program} {X Y : Fin n → ℝ}
  {C : Context P X Y m t} {s z : Data} {w : ℝ}
def heapCost (t m K : ℕ) := (nodeCost t m + 3)*(2*K-1)+2

theorem heap_flags : ClockSafe (heap t) ∧ ClockDeterministic (heap t) :=
  ⟨Bool.and_eq_true_iff.mpr ⟨node_flags.1,rfl⟩,
   Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨node_flags.2,rfl⟩⟩⟩

def Const (s z : Data) := ∀ j, j<100 → (j<2 ∨ j=9 ∨ j=17 ∨ 19≤j) → z.reg j=s.reg j

theorem Const.base (h : Const s z) (b : Base n s) : Base n z :=
  ⟨(h 0 (by decide) (by decide)).trans b.1,(h 1 (by decide) (by decide)).trans b.2.1,
   (h 9 (by decide) (by decide)).trans b.2.2⟩

end XYSort.RAM.Paths
end

-- Solutions.DigitStart
section
namespace XYSort.RAM.Paths
open MS Endpt
variable {n m t a b : ℕ} {P : Program} {X Y : Fin n → ℝ} {s z : Data}
  {U V : Fin m → Cell n} {rep : ℕ → Fin m → Fin m}
def Stable (s z : Data) := ∀ j, j<100 → (j<2 ∨ j=9 ∨ j=17 ∨ j=20 ∨ j=21 ∨ 23≤j) →
  z.reg j=s.reg j

theorem Stable.base (k : Stable s z) (h : Base n s) : Base n z :=
  ⟨(k 0 (by decide) (by decide)).trans h.1,(k 1 (by decide) (by decide)).trans h.2.1,
    (k 9 (by decide) (by decide)).trans h.2.2⟩

theorem Stable.trans {y : Data} (h : Stable s y) (g : Stable y z) : Stable s z :=
  fun j hj ok => (g j hj ok).trans (h j hj ok)

theorem BinStart.transfer (h : BinStart P s U V a b) (k : Stable s z)
    (pointers : ∀ i : Fin m, z.mem (a+m+i.val)=s.mem (a+m+i.val))
    (same : ∀ i : Fin m, ∀ l<2, z.mem (record b i+l)=s.mem (record b i+l)) :
    BinStart P z U V a b :=
  ⟨k.base h.base,h.pos,(k 17 (by decide) (by decide)).trans h.size,
   (k 20 (by decide) (by decide)).trans h.start,(k 21 (by decide) (by decide)).trans h.depth,
   h.sep,h.room,h.fits,h.capacity,fun i => (pointers i).trans (h.pointers i),
   fun i => (same i 0 (by decide)).trans (h.left i),
   fun i => (same i 1 (by decide)).trans (h.right i)⟩

theorem record_bounds (i : Fin m) (r : ℕ) (hr : r<2+digitRounds) :
    b ≤ record b i+r ∧ record b i+r < b+(2+digitRounds)*m := by
  have := Nat.mul_le_mul_left (2+digitRounds) i.isLt
  rw [Nat.mul_succ] at this
  unfold record
  omega

theorem record_inj (m b : ℕ) : Function.Injective (record (m:=m) b) := by
  intro i j e
  exact Fin.ext (Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2+digitRounds) (Nat.add_left_cancel e))

theorem BinStart.move (h : BinStart P s U V a b) (k : Stable s z)
    (frame : Frame s z a m) : BinStart P z U V a b := by
  apply h.transfer k (fun i => frame _ (Or.inr (by omega)))
  intro i l hl
  exact frame _ (Or.inl ((record_bounds i _ (by omega)).2.trans_le h.room))

theorem BinStart.pos_a (h : BinStart P s U V a b) : 0<a := by
  have := h.room
  have := h.sep
  have : 0<2^digitDepth n := by positivity
  omega

theorem init_flags : ClockSafe initLabels ∧ ClockDeterministic initLabels := ⟨rfl,rfl⟩

set_option maxHeartbeats 1300000 in
theorem setup_run (h : BinStart P s U V a b) (tape : ℕ → Fin (radix P n))
    (X Y : Fin n → ℝ) :
    ∃ z, Exec P X Y tape (straight setupList) s 6 z ∧ z.mem=s.mem ∧ Stable s z ∧
      z.reg 18=a ∧ z.reg 19=a+m-1 ∧ z.reg 22=2*(2^digitDepth n)-1 ∧ z.reg 16=1 := by
  let z := calculate P X Y tape s setupList
  have ha := h.pos_a
  have f := h.fits
  have k := h.capacity
  have K : 0 < 2^digitDepth n := by positivity
  have minus (x : ℕ) (lo : 0<x) (hi : x<radix P n) :
      (x+radix P n-1)%radix P n=x-1 := by
    rw [show x+radix P n-1=radix P n+(x-1) by omega,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]
  refine ⟨z,straight_exec P X Y _ _ _,rfl,?_,?_⟩
  · intro j _ ok
    simp [z,calculate,setupList,Prim.eval,Data.write,show j≠16 by omega,show j≠18 by omega,
      show j≠19 by omega,show j≠22 by omega]
  · simp [z,calculate,setupList,Prim.eval,Op.eval,Data.write,h.start,h.size,h.depth,h.base.2.1,
      h.base.2.2,Nat.mod_eq_of_lt (by omega : a<radix P n),
      Nat.mod_eq_of_lt (by omega : a+m<radix P n),Nat.mod_eq_of_lt (by omega : 1<radix P n),
      ← two_mul,Nat.mod_eq_of_lt (by omega : 2*(2^digitDepth n)<radix P n),
      minus (a+m) (by omega) (by omega),minus (2*(2^digitDepth n)) (by omega) (by omega)]

theorem init_run (h : BinStart P s U V a b) (tape : ℕ → Fin (radix P n))
    (X Y : Fin n → ℝ) :
    ∃ z, Exec P X Y tape initLabels s (6+(4*m+2)) z ∧ Stable s z ∧
      Frame s z a m ∧ (∀ i : Fin m, z.mem (a+i.val)=1) ∧
      z.reg 19=a+m-1 ∧ z.reg 22=2*(2^digitDepth n)-1 ∧ z.reg 16=1 := by
  obtain ⟨u,eu,mem,keep,cur,last,endpt,key⟩ := setup_run h tape X Y
  let I := fun j y => Stable s y ∧ Frame s y a m ∧ (∀ i<j, y.mem (a+i)=1) ∧
    y.reg 22=2*(2^digitDepth n)-1 ∧ y.reg 16=1
  have room := h.fits
  have start : I 0 u := ⟨keep,fun i _ => congrFun mem i,fun _ hi => by omega,endpt,key⟩
  obtain ⟨r,z,run,low,high,_,stop,_,k,fr,done,e,f⟩ :=
    exec_range_bounds (cur:=18) (last:=19) (one:=1) (base:=a) (m:=m)
      P X Y (dropTape tape 6) u (.store 18 1) I (fun _ => 1) (fun _ => 1)
      (by decide) (by decide) (by have := h.pos;omega) (by omega) cur last (keep.base h.base).2.1 start
      (by
        intro j hj y w now lim one inv
        obtain ⟨stable,fm,filled,r22,r16⟩ := inv
        refine ⟨1,_,.prim (.store 18 1),le_rfl,le_rfl,now,lim,one,?_,?_,?_,r22,r16⟩
        · intro x hx ok;exact Eq.trans (if_neg (by omega : x≠18)) (stable x hx ok)
        · intro i hi
          simp [Prim.eval,Data.write,Data.store,now,show i≠a+j by omega,fm _ hi]
        · intro i hi
          simp only [Prim.eval,Data.write,Data.store,now,one]
          split
          · rfl
          · exact filled i (by omega))
  rw [rangeCost_const] at low high
  have eq : r=4*m+2 := by omega
  subst r
  exact ⟨z,.seq eu run,k,fr,fun i => done _ i.isLt,stop,e,f⟩

end XYSort.RAM.Paths
end

-- Solutions.DigitSave
section
namespace XYSort.RAM.Paths
open MS Endpt
variable {n m t a b : ℕ} {P : Program} {X Y : Fin n → ℝ} {s z : Data}
  {U V : Fin m → Cell n}
theorem save_flags : ClockSafe (save t) ∧ ClockDeterministic (save t) := ⟨rfl,rfl⟩

def Outside (b m t : ℕ) (j : ℕ) := ∀ i : Fin m, j≠record b i+(2+t)

theorem Outside.before (i : Fin m) {l : ℕ} (lt : l<2+t) (ht : t<digitRounds) :
    Outside b m t (record b i+l) := by
  intro j eq
  have bound (x y : Fin m) (e : x.val<y.val) :
      record b x+(2+digitRounds) ≤ record b y := by
    unfold record
    rw [add_assoc,← Nat.mul_succ]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ e) _
  rcases lt_trichotomy i.val j.val with h|h|h
  · have := bound i j h;omega
  · obtain rfl := Fin.ext h;omega
  · have := bound j i h;omega

theorem other_record {i j : Fin m} (ne : i≠j) :
    record b i+(2+t) ≠ record b j+(2+t) :=
  fun e => ne (record_inj m b (Nat.add_right_cancel e))

theorem Outside.right {j : ℕ} (ht : t<digitRounds) (hj : b+(2+digitRounds)*m≤j) :
    Outside b m t j := by
  intro i e
  have := record_bounds (b:=b) i (2+t) (by omega)
  omega

set_option maxHeartbeats 900000 in
theorem save_step (h : BinStart P s U V a b) (ht : t<digitRounds)
    (tape : ℕ → Fin (radix P n)) (X Y : Fin n → ℝ) (i : Fin m)
    (cur : s.reg 18=a+i.val) (fit : s.mem (a+i.val)<radix P n) :
    ∃ z, Exec P X Y tape (straight (saveList t)) s 6 z ∧
      (∀ j, j≠7 → j≠8 → z.reg j=s.reg j) ∧
      ∀ j, z.mem j=if j=record b i+(2+t) then s.mem (a+i.val) else s.mem j := by
  have := record_bounds (b:=b) i (2+t) (by omega)
  have := h.room
  have := h.fits
  refine ⟨_,straight_exec P X Y (saveList t) tape s,?_,?_⟩
  · intro j j7 j8
    simp [calculate,saveList,Data.write,Prim.eval,Data.store,j7,j8]
  · intro j
    simp [calculate,saveList,Data.write,Prim.eval,Data.store,cur,h.size,Op.eval,
      show a+i.val+m=a+m+i.val by omega,Nat.mod_eq_of_lt (by omega : a+m+i.val<radix P n),
      h.pointers,Nat.mod_eq_of_lt (by omega : record b i < radix P n),
      Nat.mod_eq_of_lt (by omega : 2+t<radix P n),Nat.mod_eq_of_lt fit,
      Nat.mod_eq_of_lt (by omega : record b i+(2+t)<radix P n)]

set_option maxHeartbeats 1400000 in
theorem save_run (h : BinStart P s U V a b) (ht : t<digitRounds)
    (tape : ℕ → Fin (radix P n)) (X Y : Fin n → ℝ) (last : s.reg 19=a+m-1)
    (fit : ∀ i : Fin m, s.mem (a+i.val)<radix P n) :
    ∃ z, Exec P X Y tape (save t) s (1+(9*m+2)) z ∧ Stable s z ∧
      (∀ j, Outside b m t j → z.mem j=s.mem j) ∧
      ∀ i : Fin m, z.mem (record b i+(2+t))=s.mem (a+i.val) := by
  let I := fun j z => Stable s z ∧ (∀ l, Outside b m t l → z.mem l=s.mem l) ∧
    ∀ i : Fin m, i.val<j → z.mem (record b i+(2+t))=s.mem (a+i.val)
  let u := s.write (radix P n) 18 (s.reg 20+s.reg 9)
  have room := h.room
  have enough := h.fits
  have cur : u.reg 18=a := by
    simp [u,Data.write,h.start,h.base.2.2,Nat.mod_eq_of_lt (by omega : a<radix P n)]
  have init : I 0 u := ⟨fun l _ ok => if_neg (by omega),fun _ _ => rfl,fun _ hi => by omega⟩
  obtain ⟨r,z,run,low,high,_,_,_,hold,frame,out⟩ :=
    exec_range_bounds (cur:=18) (last:=19) (one:=1) (base:=a) (m:=m)
      P X Y (dropTape tape 1) u (straight (saveList t)) I (fun _ => 6) (fun _ => 6)
      (by decide) (by decide) (by have := h.pos;omega) (by omega) cur last h.base.2.1 init
      (by
        intro j hj y w now lim one inv
        obtain ⟨keep,mem,stored⟩ := inv
        let i : Fin m := ⟨j,hj⟩
        have bstart := h.transfer keep (fun x => mem _ (Outside.right ht (by omega)))
          (fun x l hl => mem _ (Outside.before x (by omega) ht))
        have src := mem (a+i.val) (Outside.right ht (by omega))
        obtain ⟨v,ev,k,mv⟩ := save_step bstart ht w X Y i now (src.trans_lt (fit i))
        refine ⟨6,v,ev,le_rfl,le_rfl,(k 18 (by decide) (by decide)).trans now,
          (k 19 (by decide) (by decide)).trans lim,(k 1 (by decide) (by decide)).trans one,
          fun l hl ok => Eq.trans (if_neg (by omega : l≠18))
            ((k l (by omega) (by omega)).trans (keep l hl ok)),?_,?_⟩
        · intro l hl
          change v.mem l=_
          rw [mv,if_neg (hl i),mem l hl]
        · intro x hx
          change v.mem _=_
          rw [mv]
          by_cases eq : x=i
          · subst x;rw [if_pos rfl,src]
          · have : x.val≠j := fun h => eq (Fin.ext h)
            rw [if_neg (other_record eq),stored x (by omega)])
  rw [rangeCost_const] at low high
  have eq : r=9*m+2 := by omega
  subst r
  exact ⟨z,.seq (.prim (.bin 18 .add 20 9)) run,hold,frame,fun i => out i i.isLt⟩

end XYSort.RAM.Paths
end

-- Solutions.DigitRound
section
namespace XYSort.RAM.Paths
open GapQueries MS Endpt Finset
variable {n m t a b : ℕ} {P : Program} {X Y : Fin n → ℝ} {s z : Data}
  {U V : Fin m → Cell n} {ε w : ℝ}
theorem round_flags : ClockSafe (execRound t) ∧ ClockDeterministic (execRound t) :=
  ⟨Bool.and_eq_true_iff.mpr ⟨init_flags.1,Bool.and_eq_true_iff.mpr ⟨heap_flags.1,save_flags.1⟩⟩,
   Bool.and_eq_true_iff.mpr ⟨init_flags.2,Bool.and_eq_true_iff.mpr ⟨heap_flags.2,save_flags.2⟩⟩⟩

theorem time_round {K r : ℕ} (hm : 0<m) (hk : 0<K) (hr : r ≤ heapCost t m K) :
    6+(4*m+2)+(r+(1+(9*m+2))) ≤ roundCharge t*K*m := by
  have h := Nat.mul_le_mul_left (nodeCost t m+3) (Nat.sub_le (2*K) 1)
  unfold heapCost at hr
  unfold nodeCost peakTime sweepCost at h hr
  unfold roundCharge
  have h1 : m ≤ K*m := Nat.le_mul_of_pos_left _ hk
  have h2 : K ≤ K*m := Nat.le_mul_of_pos_right _ hm
  nlinarith [Nat.zero_le (queryCost t*K*m)]

end XYSort.RAM.Paths
end

-- Solutions.DigitRounds
section
namespace XYSort.RAM.Paths
open GapQueries MS Endpt Finset
variable {n m t a b : ℕ} {P : Program} {X Y : Fin n → ℝ} {s z : Data}
  {U V : Fin m → Cell n} {ε w : ℝ}
theorem rounds_flags (t : ℕ) : ClockSafe (rounds t) ∧ ClockDeterministic (rounds t) := by
  induction t with
  | zero => exact ⟨rfl,rfl⟩
  | succ t ih =>
    exact ⟨Bool.and_eq_true_iff.mpr ⟨ih.1,round_flags.1⟩,
      Bool.and_eq_true_iff.mpr ⟨ih.2,round_flags.2⟩⟩

theorem residual_eq_before (δ : Fin m → ℝ) (rep : ℕ → Fin m → Fin m) (g : Fin m → Fin m)
    {j : ℕ} (hj : j≤t) : residual δ (Function.update rep t g) j = residual δ rep j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [residual,residual,ih (by omega),Function.update_of_ne (show j ≠ t by omega)]

def RecordFrame (s z : Data) (a b m : ℕ) :=
  ∀ j, (j<a ∨ a+m ≤ j) → (j<b ∨ b+(2+digitRounds)*m≤j) → z.mem j=s.mem j

structure Achieved (δ : Fin m → ℝ) (rep : ℕ → Fin m → Fin m) (w : ℝ)
    (b k t : ℕ) (z : Data) : Prop where
  links : ∀ j<t, ∀ i, z.mem (record b i+(2+j))=record b (rep j i)
  count : ∀ j<t, (univ.image (rep j)).card ≤ min m (2^k)
  width : ∀ i j, residual δ rep t i-residual δ rep t j ≤ w/((2:ℝ)^k)^t
  size : 0<t → ∀ i, 0 ≤ residual δ rep t i ∧ residual δ rep t i ≤ w/((2:ℝ)^k)^t

set_option maxHeartbeats 1200000 in
theorem achieved_succ {δ : Fin m → ℝ} {rep : ℕ → Fin m → Fin m} {g : Fin m → Fin m} {k : ℕ}
    (ht : t<digitRounds) (ha : b+(2+digitRounds)*m ≤ a)
    (prev : Achieved δ rep w b k t s)
    (fr : ∀ j, (j<a ∨ a+m≤j) → Outside b m t j → z.mem j=s.mem j)
    (num : (univ.image g).card ≤ min m (2^k))
    (out : ∀ i, z.mem (record b i+(2+t))=record b (g i) ∧
      0 ≤ residual δ rep t i-residual δ rep t (g i) ∧
      residual δ rep t i-residual δ rep t (g i) ≤ w/((2:ℝ)^k)^t/2^k) :
    Achieved δ (Function.update rep t g) w b k (t+1) z := by
  have bound (i : Fin m) : 0 ≤ residual δ (Function.update rep t g) (t+1) i ∧
      residual δ (Function.update rep t g) (t+1) i ≤ w/((2:ℝ)^k)^(t+1) := by
    rw [residual,residual_eq_before δ rep g le_rfl,Function.update_self,pow_succ,← div_div]
    exact (out i).2
  refine ⟨?_,?_,fun i j => (sub_le_self _ (bound j).1).trans (bound i).2,fun _ => bound⟩
  · intro j hj i
    by_cases e : j=t
    · subst j;rw [Function.update_self];exact (out i).1
    rw [Function.update_of_ne e]
    exact (fr _ (Or.inl ((record_bounds i _ (by omega)).2.trans_le ha))
      (Outside.before i (by omega) ht)).trans (prev.links j (by omega) i)
  · intro j hj
    by_cases e : j=t
    · subst j;rw [Function.update_self];exact num
    rw [Function.update_of_ne e]
    exact prev.count j (by omega)

end XYSort.RAM.Paths
end

-- Solutions.BinCutPrep
section
namespace XYSort.RAM.Bins
open MS Finset
set_option exponentiation.threshold 1100
variable {n M q : ℕ} {P : Program} {s z : Data} {good J F : Finset (Fin M)}
    {δ : Fin M → ℝ} {L : Layout (enumTimes F) δ}
    {α : Fin M → Fin M → ℚ} {w : J → ℕ}
def prepTime (n : ℕ) := Request.rootTime n + (1+(Request.denTime n+(Request.logTime n+1)))

theorem prep_time (hn : 32≤n) : prepTime n ≤ 5000*n^2 := by
  have t := Request.time_bound hn (Nat.zero_le _)
  unfold Request.cost at t
  unfold prepTime
  omega

theorem prep_run (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
    (sp : Request.Space P n) (hn : 2^1000≤n) (base : Base n s) :
    ∃ z, Exec P X Y tape prep s (prepTime n) z ∧ DigitStable s z ∧
      z.mem=s.mem ∧ z.reg 37=Hpar n ∧ z.reg 38=ell n := by
  have h := Request.hpar_le sp.hn
  have small := sp.small
  have mid := sp.mid
  have big := sp.big
  have fit := sp.rad
  have log := (Request.ell_space sp.hn).2
  obtain ⟨a,ea,ka,ma,ha⟩ := Request.root_run P X Y tape s sp hn base
  let b := a.write (radix P n) 37 (a.reg 6+a.reg 9)
  have ba := ka.base base
  have bb : Base n b := ba
  have hb : b.reg 37=Hpar n := by
    change (a.reg 6+a.reg 9)%radix P n=_
    rw [ha,ba.2.2,add_zero,Nat.mod_eq_of_lt (by omega)]
  let τ := dropTape (dropTape tape (Request.rootTime n)) 1
  obtain ⟨c,ec,kc,mc,hc⟩ := Request.den_run P X Y τ b sp bb ha
  obtain ⟨d,ed,kd,md,_,_,hd⟩ := Request.log_run P X Y (dropTape τ (Request.denTime n)) c
    sp (kc.base bb) hc
  have k := kc.trans kd
  let z := d.write (radix P n) 38 (d.reg 5+d.reg 9)
  refine ⟨z,.seq ea (.seq (.prim (.bin 37 .add 6 9)) (.seq ec (.seq ed
    (.prim (.bin 38 .add 5 9))))),?_,md.trans (mc.trans ma),(k _ (by decide)).trans hb,?_⟩
  · intro j hj
    have bk : b.reg j=s.reg j := by
      simp only [b,Data.write,show j≠37 by omega,if_false]
      exact ka _ (by omega)
    simp only [z,Data.write,show j≠38 by omega,if_false]
    exact (k _ (by omega)).trans bk
  · change (d.reg 5+d.reg 9)%radix P n=_
    rw [hd,(k.base bb).2.2,add_zero,Nat.mod_eq_of_lt (by omega)]

theorem weight_bound (hn : 300≤n) (hq : q≤2*n) (h : Weights n q good J α w) :
    (∑ j,w j) ≤ n^60 := by
  have log := (Request.ell_space (n:=n) (by omega)).2
  have mul : 2*n*(5*ell n+3) ≤ 46*n^2 := calc
    _ ≤ 2*n*(23*n) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring
  have grow : 46*n^2 ≤ n^3 := by rw [pow_succ' n 2];exact Nat.mul_le_mul_right _ (by omega)
  exact h.budget.trans ((Nat.mul_le_mul_right _ hq).trans (mul.trans
    (grow.trans (Nat.pow_le_pow_right (by omega) (by decide)))))

theorem Built.move (h : Built n s L) (sp : Space P n M F.card)
    (r35 : z.reg 35=s.reg 35) (r36 : z.reg 36=s.reg 36)
    (mem : ∀ j < 224*n^5, z.mem j=s.mem j) : Built n z L := by
  obtain ⟨index,all,ptr⟩ := h.boundary
  have size := L.size
  have fifth := sp.fifth
  have third := sp.third
  have rows := sp.rows
  have len := sp.len
  refine ⟨r35.trans h.count,h.list.move sp (fun j _ _ => mem j (by omega)),
    ⟨⟨r36.trans index.count,?_,?_,?_⟩,?_,?_⟩,?_⟩
  · intro i; exact (mem _ (by omega)).trans (index.bins i)
  · intro b hb; exact (mem _ (by omega)).trans (index.start b hb)
  · intro b hb; exact (mem _ (by omega)).trans (index.stop b hb)
  · intro t; exact (mem _ (by omega)).trans (all t)
  · intro i; exact (mem _ (by omega)).trans (ptr i)
  · intro b
    have bound := (record_bound sp _ (L.bound (b.val+1))).2
    exact (h.digits b).move (fun j _ => mem j (by omega))

end XYSort.RAM.Bins
end

-- Solutions.BinReady
section
namespace XYSort.RAM.Bins
open MS Finset Endpt GapQueries Blocks
set_option exponentiation.threshold 1100
variable {n M q : ℕ} {P : Program} {s z : Data} {good J G F : Finset (Fin M)}
    {δ : Fin M → ℝ} {L : Layout (enumTimes F) δ}
    {α : Fin M → Fin M → ℚ} {w : J → ℕ}
    {U V : Fin M → Cell n} {ε : ℝ} {tag : Fin M → Fin (matchingCount n)}
    {g : Fin M → Fin q → ℤ} {c : Fin M → ↥(G∪J) → ℤ} {u : Fin q → ℝ}
def SolveStable (s z : Data) :=
  ∀ j, j<2 ∨ j=9 ∨ 32≤j ∧ j<100 ∧ (j<35 ∨ 40≤j) → z.reg j=s.reg j

def SolveFrame (n : ℕ) (s z : Data) :=
  ∀ j, (j<214*n^5 ∨ 215*n^5≤j) → (j<217*n^5 ∨ 224*n^5≤j) →
    (j<225*n^5 ∨ 226*n^5≤j) → (j<230*n^5 ∨ 236*n^5≤j) → z.mem j=s.mem j

structure ScanInput (P : Program) (n : ℕ) (s : Data) (good : Finset (Fin M)) (w : J → ℕ) : Prop where
  words : ∀ t : Fin M, s.mem (229*n^5+t.val)=extendWeight w t
  status : ∀ t : Fin M, s.mem (12*n^5+t.val)=0 ↔ t∈good
  fits : ∀ t : Fin M, s.mem (12*n^5+t.val)<radix P n
  fresh : ∀ j, 230*n^5≤j → j<236*n^5 → s.mem j=0

theorem ScanInput.move (h : ScanInput P n s good w) (f : PipeFrame n s z)
    (mid : M≤n^5) : ScanInput P n z good w := by
  constructor
  · intro i; rw [f _ (by omega) (by omega) (by omega),h.words]
  · intro i; rw [f _ (by omega) (by omega) (by omega)]; exact h.status _
  · intro i; rw [f _ (by omega) (by omega) (by omega)]; exact h.fits _
  · intro j lo hi; rw [f _ (by omega) (by omega) (by omega),h.fresh _ lo hi]

set_option maxHeartbeats 2200000 in
theorem solveAux_run {body : Cmd} {d : ℕ} {pick : Paths.DigitChoice} (spec : Paths.ChosenSpec pick body d) (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
    (sp : Request.Space P n) (hn : 2^1000≤n) (hf : 70≤P.factor) (hm : M≤n^2)
    (win : Cut.J n≤Hpar n) (hq : q≤2*n) (base : Base n s)
    (rows : s.reg 34=M) (mk : Markers P n s G J) (few : (G∪J).card≤14*n)
    (links : Gap.Links s tag U V) (cap : queryArity*n^2<radix P n)
    (pert : Perturbation X Y queryArity ε)
    (h : Equations n good J (G∪J) α (gapsAt U V (perturbX X ε) (perturbY Y ε)) g c u)
    (hw : Weights n q good J α w) (input : ScanInput P n s good w)
    (L : Layout (enumTimes (G∪J)) (gapsAt U V (perturbX X ε) (perturbY Y ε))) :
    let rep := picked pick n L
    ∃ t≤solveAuxCost d*n^2+2100*M*ell n, ∃ z, Exec P X Y tape (solveAux body) s t z ∧
      SolveStable s z ∧ SolveFrame n s z ∧ z.reg 37=Hpar n ∧ z.reg 38=ell n ∧
      Built n z L ∧ Reps n z L rep ∧ Cut.Result z n L.N (Cut.W L.bin w) good L.bin ∧
        Valid (plan L α w rep (z.reg 39)) n (Hpar n) (digitDepth n) digitRounds good Subtype.val g c := by
  intro rep
  obtain ⟨t,ht,a,ea,sa,fa,ba,dig⟩ := pipeline_layout P X Y tape s spec sp hn hf hm base
    rows mk few links cap pert L
  have large : 5000≤n := by omega
  have le : (G∪J).card≤M := (card_le_univ _).trans_eq (Fintype.card_fin _)
  have room := space_of hf large hm le
  have sz := Cut.size P hf (by omega) hm (L.size.trans (le.trans hm)) win
  have mid := sz.mid
  have a0 : Base n a := ⟨(sa _ (by decide)).trans base.1,(sa _ (by decide)).trans base.2.1,
    (sa _ (by decide)).trans base.2.2⟩
  obtain ⟨b,eb,sb,mb,per,log⟩ := prep_run P X Y (dropTape tape t) a sp hn a0
  have rin := (sb _ (by decide)).trans ((sa _ (by decide)).trans rows)
  have cin := (sb _ (by decide)).trans ba.boundary.1.count
  have ib : ScanInput P n b good w := input.move (fun j a₁ a₂ a₃ =>
    (congrFun mb j).trans (fa j a₁ a₂ a₃)) (by omega)
  have bins (i) (_ : i∈good) := (congrFun mb _).trans (ba.boundary.2.1 i)
  have wt : Cut.WeightInput n L.N L.bin w b :=
    ⟨weight_bound (by omega) hq hw,fun i hi => (h.row_bin L i (h.basis.subset hi)).1,
      ib.words,fun i hi => bins i (h.basis.subset hi)⟩
  have ci : Cut.RowInput n L.N (radix P n) good L.bin b :=
    ⟨ib.status,ib.fits,fun i hi => (h.row_bin L i hi).1,bins⟩
  obtain ⟨v,hv,z,ez,sz',fz,r⟩ :=
    Cut.choose_run P X Y (dropTape (dropTape tape t) (prepTime n))
      sz (digit_base sb a0) rin cin per log wt ci ib.fresh
  have bz := ba.move (z:=z) room
    ((sz' _ (by decide) (by decide)).trans (sb _ (by decide)))
    ((sz' _ (by decide) (by decide)).trans (sb _ (by decide)))
    (fun j _ => (fz _ (by omega)).trans (congrFun mb _))
  have dr (i : Fin L.N) : Selected pick n z L i := by
    apply (dig i).move
    have bound := (record_bound room _ (L.bound (i.val+1))).2
    intro j hj
    exact (fz _ (by omega)).trans (congrFun mb _)
  have reps : Reps n z L rep :=
    ⟨fun i => (dr i).1,fun i => (dr i).2.1,fun i => (dr i).2.2⟩
  refine ⟨t+(prepTime n+v),?_,z,.seq ea (.seq eb ez),?_,?_,
    (sz' _ (by decide) (by decide)).trans per,(sz' _ (by decide) (by decide)).trans log,
    bz,reps,r,valid (by omega) h hw reps r⟩
  · unfold solveAuxCost
    rw [Nat.add_mul]
    have := prep_time (n:=n) (by omega)
    omega
  · intro j hj
    exact (sz' _ (by omega) (by omega)).trans ((sb _ (by omega)).trans (sa _ (by omega)))
  · intro j a₁ a₂ a₃ a₄
    exact (fz _ (by omega)).trans ((congrFun mb _).trans (fa _ a₁ a₂ a₃))

theorem solve_run {pick : Paths.DigitChoice} (spec : Paths.ChosenSpec pick (Paths.rounds digitRounds) (Paths.charge digitRounds)) (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
    (sp : Request.Space P n) (hn : 2^1000≤n) (hf : 70≤P.factor) (hm : M≤n^2)
    (win : Cut.J n≤Hpar n) (hq : q≤2*n) (base : Base n s)
    (rows : s.reg 34=M) (mk : Markers P n s G J) (few : (G∪J).card≤14*n)
    (links : Gap.Links s tag U V) (cap : queryArity*n^2<radix P n)
    (pert : Perturbation X Y queryArity ε)
    (h : Equations n good J (G∪J) α (gapsAt U V (perturbX X ε) (perturbY Y ε)) g c u)
    (hw : Weights n q good J α w) (input : ScanInput P n s good w)
    (L : Layout (enumTimes (G∪J)) (gapsAt U V (perturbX X ε) (perturbY Y ε))) :
    let rep := picked pick n L
    ∃ t≤solveCost*n^2+2100*M*ell n, ∃ z, Exec P X Y tape solve s t z ∧
      SolveStable s z ∧ SolveFrame n s z ∧ z.reg 37=Hpar n ∧ z.reg 38=ell n ∧
      Built n z L ∧ Reps n z L rep ∧ Cut.Result z n L.N (Cut.W L.bin w) good L.bin ∧
        Valid (plan L α w rep (z.reg 39)) n (Hpar n) (digitDepth n) digitRounds good Subtype.val g c :=
  solveAux_run spec P X Y tape s sp hn hf hm win hq base rows mk few links cap pert h hw input L

end XYSort.RAM.Bins
end

-- Solutions.GramPlan
section
namespace XYSort.RAM.Request
open MS Finset Endpt GapQueries Blocks Cross Signed
set_option exponentiation.threshold 1100
variable {n M K W q : ℕ} {s z v : Data} {J G : Finset (Fin M)}
    {P Q : Fin M → IndexPair n} {ε : ℝ} {tag : Fin M → Fin (matchingCount n)}
    {D : HeavyData n M K} {T : RoundTape n} {hp : 0<n}
    {B : Batches tag P Q (lightR n) K} {α : Fin M → Fin M → ℚ}
    {U : Program}
def formTime (n M k W : ℕ) := Gram.cost n k W + (Bins.solveCost*n^2+2100*M*ell n)

def FormFrame (n : ℕ) (v z : Data) :=
  ∀ j, (j<214*n^5 ∨ 215*n^5≤j) → (j<217*n^5 ∨ 224*n^5≤j) →
    (j<225*n^5 ∨ 226*n^5≤j) → (j<229*n^5 ∨ 236*n^5≤j) → z.mem j=v.mem j

variable (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n)) (s v : Data)
set_option maxHeartbeats 1800000 in
theorem formPlan_run {pick : Paths.DigitChoice}
    (spec : Paths.ChosenSpec pick (Paths.rounds digitRounds) (Paths.charge digitRounds))
    (sp : Space U n) (hn : 2^1000≤n) (hf : 70≤U.factor) (hm : M≤n^2)
    (win : Cut.J n≤Hpar n) (hs : sourceLimit n≤2*n)
    (cap : queryArity*n^2<radix U n) (pert : Perturbation X Y queryArity ε)
    (mono : Monotone (gap P Q (signedInputs X Y ε))) (pos : ∀ i, 0<gap P Q (signedInputs X Y ε) i)
    (recov : Recovered U s B D T hp G J α)
    (wide : 200*((sources D T).card+1)*ell n+32≤W) (rad : 300*n^5+(J.card+1)*W<radix U n)
    (data : AfterGram n W s v (matrixRows tag P Q D T hp) J)
    (L : Bins.Layout (Bins.enumTimes (G∪J)) (gap P Q (signedInputs X Y ε))) :
    let rep := Bins.picked pick n L
    ∃ t≤formTime n M J.card W, ∃ z, Exec U X Y tape formPlan v t z ∧
      Bins.SolveStable v z ∧ FormFrame n v z ∧ z.reg 37=Hpar n ∧ z.reg 38=ell n ∧
      Bins.Built n z L ∧ Bins.Reps n z L rep ∧
        Cut.Result z n L.N (Cut.W L.bin (formWeights tag P Q D T hp J))
          (goodRows tag P Q D T hp) L.bin ∧
        Valid (Bins.plan L α (formWeights tag P Q D T hp J) rep (z.reg 39))
          n (Hpar n) (digitDepth n) digitRounds (goodRows tag P Q D T hp) Subtype.val
          (inputs tag P Q D T hp) (compactGaps P Q (transforms tag P Q D T hp) (G∪J)) := by
  intro rep
  have large : 5000≤n := by omega
  have h3 : 30*n^2≤n^3 := by rw [pow_succ' n 2];exact Nat.mul_le_mul_right _ (by omega)
  have h5 := Nat.pow_le_pow_right (show 0<n by omega) (by decide : 3≤5)
  have hj := recov.selection.basis.size.trans recov.small
  have small := sp.small
  have input : Gram.Input n W v (matrixRows tag P Q D T hp) J := by
    refine ⟨data.base,data.width,data.count,?_,?_,data.code⟩
    · intro i; exact (data.preserve _ (by omega)).trans (recov.pivots.list i)
    · intro i _
      exact (data.preserve _ (by omega)).trans
        (recov.fresh _ (by omega) (by omega) (by omega) (by omega))
  obtain ⟨t,ht,a,ea,ka,fa,hw,words⟩ :=
    Gram.run U X Y tape v large hm wide rad recov.selection.order recov.selection.mass input
  have low (j) (h : j<21*n^5 ∨ (28*n^5≤j ∧ j<30*n^5) ∨ (216*n^5≤j ∧ j<217*n^5) ∨
      (230*n^5≤j ∧ j<236*n^5)) : a.mem j=s.mem j :=
    (fa j (by omega)).trans (data.preserve j (by omega))
  have l := links_move (z:=a) recov.links hm (by omega)
    (fun j h => low j (by unfold ptrP at h;omega))
  have mk : Bins.Markers U n a G J := by
    constructor
    · intro i;rw [low _ (by omega)];exact recov.marks.gap i
    · intro i;rw [low _ (by omega)];exact recov.marks.pivot i
  have ci : Bins.ScanInput U n a (goodRows tag P Q D T hp) (formWeights tag P Q D T hp J) := by
    refine ⟨words,?_,?_,?_⟩
    · intro i;rw [low _ (by omega)];exact recov.status i
    · intro i;rw [low _ (by omega)];exact recov.fits i
    · intro j _ _
      exact (low j (by omega)).trans (recov.fresh _ (by omega) (by omega) (by omega) (by omega))
  have base : Base n a := ⟨(ka _ (by decide)).trans data.base.1,(ka _ (by decide)).trans data.base.2.1,
    (ka _ (by decide)).trans data.base.2.2⟩
  have few := (card_union_le G J).trans (show G.card+J.card≤14*n by have := recov.gaps.2.1;omega)
  have eqs := recov.selection.equations (by omega) hs recov.gaps _ mono pos
  obtain ⟨u,hu,z,ez,kz,fz,per,log,b,d,r,h⟩ :=
    Bins.solve_run spec U X Y (dropTape tape t) a sp hn hf hm win recov.small base
      ((ka _ (by decide)).trans data.rows) mk few l cap pert eqs hw ci L
  exact ⟨t+u,Nat.add_le_add ht hu,z,.seq ea ez,
    fun j hj => (kz j hj).trans (ka j (by omega)),
    fun j j1 j2 j3 j4 => (fz j j1 j2 j3 (by omega)).trans (fa j (by omega)),
    per,log,b,d,r,h⟩

end XYSort.RAM.Request
end

-- Solutions.GramPricing
section
namespace XYSort.RAM.FP.GB
open MS WLS Stack GramBatch Filter Cross
noncomputable section
variable {C : Arena} {n k q w L K M : ℕ}
theorem form_le (hn : 32≤n) (hm : M≤sampleLength n) (hw : (k+1)*w≤2*n^2) :
    Request.formTime n M k w ≤ (5000+Bins.solveCost)*n^2 := by
  have := Request.rows_mul hn hm
  have hn2 : n≤n^2 := Nat.le_self_pow (by decide) _
  unfold Request.formTime Gram.cost
  rw [add_mul, mul_assoc 50, mul_assoc 2100]
  omega

end
end XYSort.RAM.FP.GB
end

-- Solutions.GramArchive
section
namespace XYSort.RAM.FP.GB
open MS Stack GramBatch Filter
variable {S : Fast.Scheme} {K k n q M : ℕ} {s z : Data} {U : Program}
open Finset Signed Gap.OpMap Matrix WLS Cross GapQueries
variable {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
    {L : Vertex n → Fin q → ℤ} {J : Finset (Fin M)} {W m : ℕ}
noncomputable section
def CoreFrame (n : ℕ) (s z : Data) :=
  ∀ j, j<20*n^5 ∨ 100*n^5≤j ∧ j<102*n^5 ∨
    300*n^5≤j ∧ j<302*n^5 ∨ 312*n^5≤j ∧ j<313*n^5 → z.mem j=s.mem j

theorem Backup.move (b : Backup n W m s tag P Q L J) (hn : 5000≤n) (hm : M≤n^2)
    (f : CoreFrame n s z) : Backup n W m z tag P Q L J := by
  obtain ⟨p1,p2,p3,p4,_⟩ := cap_powers hn
  refine ⟨(f _ (by omega)).trans b.width,(f _ (by omega)).trans b.depth,?_,?_,?_,b.size,b.areas⟩
  · apply b.compiled.copy (by omega) hm
    · intro i hi;exact f _ (by omega)
    · intro i hi bi;unfold sizePtr at bi;exact f _ (by omega)
    · intro i hi bi;unfold sizePtr at bi;exact f _ (by omega)
  · intro i j t ht
    have cell := PJ.GP.cell_end i j (312*n^5) W
    have le := b.areas
    rw [f _ (by omega)]
    exact b.target i j t ht
  · intro i hi t ht
    have le := (Nat.mul_le_mul_right W (Nat.add_le_add_right hi 1)).trans b.size
    rw [add_mul,one_mul] at le
    rw [f _ (by omega)]
    exact b.dets i hi t ht

theorem archive_run (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n))
    (s : Data) (hn : 5000≤n) (cap : n^11<radix U n) (base : Base n s)
    (w : s.reg 140=W) (d : s.reg 125=m) :
    ∃ z, Exec U X Y tape (straight archive) s 8 z ∧ Stable s z 3 ∧
      Frame s z (301*n^5) 2 ∧ z.mem (301*n^5)=W ∧ z.mem (301*n^5+1)=m := by
  obtain ⟨p1,p2,p3,p4,p5,p6,p7,p8,p9,p10⟩ := cap_powers hn
  have v0 : n^2<radix U n := by omega
  have v1 : n^4<radix U n := by omega
  have v2 : n^5<radix U n := by omega
  have v3 : 301<radix U n := by omega
  have v4 : 301*n^5<radix U n := by omega
  have v5 : 301*n^5+1<radix U n := by omega
  refine ⟨_,straight_exec U X Y archive tape s,?_,?_,?_⟩
  · intro j hj; simp only [archive,calculate,Prim.eval,Data.write,Data.store,if_false,
      show j≠2 by omega,show j≠3 by omega]
  · intro j hj
    simp (config:={decide:=true}) only [archive,calculate,Prim.eval,Data.write,Data.store,
      Op.eval,if_false,if_true,base.1,base.2.1,show n*n=n^2 by ring,show n^2*n^2=n^4 by ring,
      show n^4*n=n^5 by ring,Nat.mod_eq_of_lt v0,Nat.mod_eq_of_lt v1,Nat.mod_eq_of_lt v2,
      Nat.mod_eq_of_lt v3,Nat.mod_eq_of_lt v4,Nat.mod_eq_of_lt v5,
      show j≠301*n^5 by omega,show j≠301*n^5+1 by omega]
  · simp (config:={decide:=true}) only [archive,calculate,Prim.eval,Data.write,Data.store,
      Op.eval,if_false,if_true,base.1,base.2.1,show n*n=n^2 by ring,show n^2*n^2=n^4 by ring,
      show n^4*n=n^5 by ring,Nat.mod_eq_of_lt v0,Nat.mod_eq_of_lt v1,Nat.mod_eq_of_lt v2,
      Nat.mod_eq_of_lt v3,Nat.mod_eq_of_lt v4,Nat.mod_eq_of_lt v5,w,d,
      show 301*n^5≠301*n^5+1 by omega,and_self]

theorem persist {v : Data} (tag : Fin M → Fin (matchingCount n))
    (P Q : Fin M → IndexPair n) (L : Vertex n → Fin q → ℤ) (J : Finset (Fin M))
    (hn : 5000≤n) (hm : M≤n^2) (hq : q≤2*n)
    (size : (J.card+1)*W≤2*n^2)
    (after : Request.AfterGram n W s v (PJ.Row P Q (Gap.OpMap.output L)) J)
    (comp : Compiled v tag P Q L) (tgt : Target v n W (PJ.Row P Q (Gap.OpMap.output L)) J)
    (st : Stable v z 3) (fr : Frame v z (301*n^5) 2) (wid : z.mem (301*n^5)=W)
    (dep : z.mem (301*n^5+1)=m) :
    Request.AfterGram n W s z (PJ.Row P Q (Gap.OpMap.output L)) J ∧
      Backup n W m z tag P Q L J := by
  obtain ⟨p1,p2,p3,p4,_⟩ := cap_powers hn
  have areas : q*J.card*W≤4*n^3 := by
    rw [mul_assoc]
    refine (Nat.mul_le_mul hq ((Nat.mul_le_mul_right W (Nat.le_succ _)).trans size)).trans_eq ?_
    ring
  have dets (i) (hi : i≤J.card) :
      Code z W (300*n^5+i*W) (Gram.delta (PJ.Row P Q (Gap.OpMap.output L)) (J.orderEmbOfFin rfl) i hi) := by
    intro j hj
    have le := (Nat.mul_le_mul_right W (Nat.add_le_add_right hi 1)).trans size
    rw [add_mul,one_mul] at le
    rw [fr _ (by omega)]
    exact after.code i hi j hj
  refine ⟨⟨UF.base_eq after.base st,(st _ (by decide)).trans after.rows,
    (st _ (by decide)).trans after.width,(st _ (by decide)).trans after.count,
    fun j hj => (fr _ (by omega)).trans (after.preserve j hj),dets⟩,wid,dep,?_,?_,dets,size,areas⟩
  · apply comp.copy (by omega) hm
    · intro i hi;exact fr _ (by omega)
    · intro i hi bi;unfold sizePtr at bi;exact fr _ (by omega)
    · intro i hi bi;unfold sizePtr at bi;exact fr _ (by omega)
  · intro i j t ht
    rw [fr _ (by omega)]
    exact tgt i j t ht

end
end XYSort.RAM.FP.GB
end

-- Solutions.GramPhase
section
namespace XYSort.RAM.FP.GB
open MS Stack GramBatch Filter
variable {S : Fast.Scheme} {K k n q M : ℕ} {s z : Data} {U : Program}
open Cross GapQueries Endpt
set_option exponentiation.threshold 1100
theorem Phase.factor (h : Phase S K n U) : 70≤U.factor := (le_max_left _ _).trans h.hf

theorem Phase.big (h : Phase S K n U) : 5000≤n := (by decide : 5000 ≤ 2^1000).trans h.hn

theorem Phase.order (h : Phase S K n U) (hq : q≤sourceLimit n) (dim : k≤q) :
    let W := fullWidth S K n q k
    (k+1)*W≤2*n^2 ∧ 200*(q+1)*ell n+32≤W ∧
    300*n^5+(k+1)*W<radix U n ∧ splitTime S K n q k≤12+directFactor S K*n^2 := by
  intro W
  have src := hq.trans h.few
  have hn := h.big
  obtain ⟨p1,p2,p3,p4,p5,p6,p7,p8,p9,p10⟩ := cap_powers hn
  have cap := h.cap
  by_cases hk : k=0
  · subst k
    have eq : W=n^2 := if_pos rfl
    have pos : 1≤ell n := Nat.clog_pos (by decide) (by omega)
    have sq : ell n≤ell n^2 := Nat.le_self_pow (by decide) _
    have limit := (Nat.mul_le_mul_left 100000 sq).trans h.small
    have a := Nat.mul_le_mul (by omega : 200*(q+1)≤1000*n) (le_refl (ell n))
    have b := Nat.mul_le_mul_left n limit
    rw [show n*(100000*ell n)=100*(1000*n*ell n) by ring,show n*n=n^2 by ring] at b
    rw [eq,zero_add,one_mul]
    refine ⟨by omega,by omega,by omega,?_⟩
    simp [splitTime]
  · have ⟨time,width⟩ := h.rate _ _ hq (by omega) dim
    have wide := (h.init src (by omega : 0<k) dim).wide
    rw [show W=(arena S K n q k).q from if_neg hk]
    refine ⟨width,wide,by omega,?_⟩
    rw [splitTime,if_neg hk]
    exact Nat.add_le_add_left time _

theorem Phase.time (h : Phase S K n U) (hq : q≤sourceLimit n) (dim : k≤q)
    (hm : M≤sampleLength n) :
    splitTime S K n q k + (8+Request.formTime n M k (fullWidth S K n q k))
      ≤ setupTimeFactor S K*n^2 := by
  have hn := h.big
  obtain ⟨size,_,_,t⟩ := h.order hq dim
  have cost := form_le (by omega) hm size
  have le : n≤n^2 := Nat.le_self_pow (by decide) _
  unfold setupTimeFactor
  rw [add_mul,add_mul]
  rw [add_mul] at cost
  omega

end XYSort.RAM.FP.GB
end

-- Solutions.DigitPure
section
namespace XYSort.RAM.Paths
open MS
open scoped Classical
variable {n m t k K : ℕ} {P : Program} {X Y : Fin n → ℝ}
  {C : Context P X Y m t} {f : Fin m → ℕ}
theorem winner_addr {S : Set (Fin m)} {hi : Bool} {u : ℕ}
    (p : Peak C hi S u) {i} (h : i ∈ S) : u=C.addr (winner C.valAt hi S i) := by
  obtain ⟨j,hj,eq,bj⟩ := p.resolve_left (fun b => by rw [b.1] at h;exact h)
  have e : ∃ j, bestAt C.valAt hi S j := ⟨j,hj,bj⟩
  rw [winner,dif_pos e,eq]
  apply congrArg
  have b := bj _ e.choose_spec.1
  have a := e.choose_spec.2 j hj
  have same : C.valAt j=C.valAt e.choose := by
    have d := a.1
    have c := b.1
    cases hi <;> simp only [better,Bool.false_eq_true,if_false,if_true,not_lt] at c d <;> linarith
  exact le_antisymm (b.2 same) (a.2 same.symm)

def addrOf (u : Fin m → ℕ) (x : Label m) := Sum.elim u id x

theorem advance_correct (e : Extremes C f k) (lt : k < 2*K)
    (high : ∀ i, 2*K ≤ C.addr i) (inj : Function.Injective C.addr)
    (F : Fin m → Label m) (old : ∀ i, f i=addrOf C.addr (F i)) :
    ∀ i, e.edit K i=addrOf C.addr (advance C.valAt K k F i) := by
  have eq (i) : f i=k ↔ F i=Sum.inr k := by
    rw [old]
    cases F i with
    | inl j => simp [addrOf,show C.addr j ≠ k by have := high j;omega]
    | inr j => simp [addrOf]
  have E : {j | f j=k}={j | F j=Sum.inr k} := Set.ext eq
  intro i
  rw [Extremes.edit,advance]
  by_cases hit : f i=k
  · have lo := winner_addr e.low (i:=i) hit
    have top := winner_addr e.top (i:=i) hit
    rw [E] at lo top
    simp only [(eq i).mp hit,hit,if_true,Extremes.child,lo,top,at_addr inj]
    split <;> rfl
  · rw [if_neg hit,if_neg (mt (eq i).mpr hit),old]

theorem small_state (v : Fin m → ℝ) (hp : 0<K) (j : ℕ) (i : Fin m) (x : ℕ)
    (h : states v K j i = .inr x) : x < 2*K := by
  induction j with
  | zero =>
    simp [states] at h;omega
  | succ j ih =>
    rw [states,advance] at h
    split at h
    · dsimp only at h
      split at h
      · contradiction
      simp only [Sum.inr.injEq] at h
      split at h <;> omega
    exact ih h

theorem canonical {g : Fin m → Fin m} (hp : 0<K) (high : ∀ i, 2*K ≤ C.addr i)
    (inj : Function.Injective C.addr)
    (h : ∀ i, C.addr (g i) = addrOf C.addr (states C.valAt K (2*K-1) i)) :
    g = pickOne K C.valAt := by
  funext i
  have hi := h i
  unfold pickOne
  cases e : states C.valAt K (2*K-1) i with
  | inl j => rw [e] at hi;exact inj hi
  | inr x =>
    rw [e] at hi
    change C.addr (g i) = x at hi
    have := high (g i)
    have := small_state _ hp _ _ _ e
    omega

end XYSort.RAM.Paths
end

-- Solutions.DigitOne
section
namespace XYSort.RAM.Paths
open MS Finset
variable {n m t a d : ℕ} {P : Program} {X Y : Fin n → ℝ}
  {C : Context P X Y m t} {s z : Data} {w : ℝ}
def FixedRound (C : Context P X Y m t) (a d : ℕ) (w : ℝ) (z : Data) :=
  let r := pickOne (2^d) C.valAt; (univ.image r).card ≤ min m (2^d) ∧
    ∀ i, z.mem (a+i.val)=C.addr (r i) ∧ Close C w (2^d) i (r i)

set_option maxHeartbeats 2200000 in
theorem heap_fixed (v : View C a (fun _ => 1) s) (tape : ℕ → Fin (radix P n))
    (base : Base n s) (ha : 0<a) (p : Params a m 1 s)
    (sep : ∀ i, C.addr i+1+t < a) (stop : s.reg 21=2^d)
    (last : s.reg 22=2*(2^d)-1) (space : 4*(2^d)+1 < radix P n)
    (inj : Function.Injective C.addr) (high : ∀ i, 2*(2^d) ≤ C.addr i)
    (pos : 0≤w) (width : ∀ i j, C.valAt i-C.valAt j ≤ w) :
    ∃ r ≤ heapCost t m (2^d), ∃ z, Exec P X Y tape (heap t) s r z ∧ Const s z ∧
      Frame s z a m ∧ FixedRound C a d w z := by
  let K := 2^d
  let I := fun j b => Const s b ∧ Frame s b a m ∧
    ∃ f, View C a f b ∧ Stage C w K (1+j) f ∧ ∀ i, f i=addrOf C.addr (states C.valAt K j i)
  have hp : 0<K := by unfold K;positivity
  have start : I 0 s := ⟨fun _ _ _ => rfl,fun _ _ => rfl,_,v,stage_one hp width,fun _ => rfl⟩
  change 4*K+1<radix P n at space
  change s.reg 22=2*K-1 at last
  obtain ⟨r,z,run,_,time,_,_,_,hold,frame,f,out,done,pureOK⟩ :=
    exec_range_bounds (cur:=16) (last:=22) (one:=1) (base:=1) (m:=2*K-1)
      P X Y tape s (node t) I (fun _ => 0) (fun _ => nodeCost t m)
      (by decide) (by decide) (by omega) (by omega) p.key (by omega) base.2.1 start (by
        intro j hj b w' now lim one inv
        obtain ⟨hold,fr,f,view,stage,pre⟩ := inv
        have params : Params a m (1+j) b := ⟨(hold 20 (by decide) (by decide)).trans p.start,
          (hold 19 (by decide) (by decide)).trans p.last,
          (hold 17 (by decide) (by decide)).trans p.size,now⟩
        obtain ⟨q,hq,y,ey,fix,new,e,yv⟩ := node_run view w' (hold.base base) ha params
          sep ((hold 21 (by decide) (by decide)).trans stop) (by omega) inj
        refine ⟨q,y,ey,Nat.zero_le _,hq,
          (fix 16 (by decide) (by decide) (by decide)).trans now,
          (fix 22 (by decide) (by decide) (by decide)).trans lim,
          (fix 1 (by decide) (by decide) (by decide)).trans one,
          fun j' hj' ok => Eq.trans (if_neg (by omega : j'≠16))
            ((fix j' hj' (by omega) (by omega)).trans (hold j' hj' ok)),
          fun l hl => (new l hl).trans (fr l hl),_,yv.copy rfl,?_,advance_correct e (by omega) high inj _ pre⟩
        exact stage.step e (by omega) (by change 1+j<2*K;omega) high inj pos)
  rw [rangeCost_const] at time
  rw [show 1+(2*K-1)=2*K by omega] at done
  obtain ⟨rep,cnt,close⟩ := done.done
  have rr := canonical (g:=rep) hp high inj (fun i => (close i).1.symm.trans (pureOK i))
  rw [rr] at cnt close
  exact ⟨r,time,z,run,hold,frame,cnt,fun i =>
    ⟨(out.atLabel i).trans (close i).1,(close i).2⟩⟩

end XYSort.RAM.Paths
end

-- Solutions.DigitTwo
section
namespace XYSort.RAM.Paths
open GapQueries MS Endpt Finset
variable {n m t a b : ℕ} {P : Program} {X Y : Fin n → ℝ} {s z : Data}
  {U V : Fin m → Cell n} {ε w : ℝ}
set_option maxHeartbeats 2300000 in
theorem round_fixed (h : BinStart P s U V a b) (ht : t<digitRounds)
    (tape : ℕ → Fin (radix P n)) (hn : 3 ≤ n) (cap : queryArity*n^2 < radix P n)
    (pert : Perturbation X Y queryArity ε) (rep : ℕ → Fin m → Fin m)
    (links : ∀ j<t, ∀ i, s.mem (record b i+(2+j))=record b (rep j i)) (pos : 0 ≤ w) :
    let R := residual (gapsAt U V (perturbX X ε) (perturbY Y ε)) rep t
    (∀ i j, R i-R j ≤ w) →
    ∃ r ≤ roundCharge t*(2^digitDepth n)*m, ∃ z, Exec P X Y tape (execRound t) s r z ∧
      Stable s z ∧ (∀ j, (j<a ∨ a+m≤j) → Outside b m t j → z.mem j=s.mem j) ∧
      let g := pickOne (2^digitDepth n) R; (univ.image g).card ≤ min m (2^digitDepth n) ∧
        ∀ i, z.mem (record b i+(2+t))=record b (g i) ∧
          0 ≤ R i-R (g i) ∧ R i-R (g i) ≤ w/(2:ℝ)^digitDepth n := by
  intro R width
  have room := h.room
  have fits := h.fits
  have sep := h.sep
  have hp : 0<2^digitDepth n := by positivity
  have high (i : Fin m) : 2*(2^digitDepth n) ≤ record b i := by unfold record;omega
  have low (i : Fin m) : record b i+1+t < a := by
    have := record_bounds (b:=b) i (1+t) (by omega)
    omega
  let C : Context P X Y m t :=
    ⟨U,V,record b,rep,ε,fun i => by have := high i;omega,hn,cap,pert,ht⟩
  obtain ⟨u,eu,k,f,init,last,stop,key⟩ := init_run h tape X Y
  have u0 := h.move k f
  have size : n^2 ≤ radix P n := (Nat.le_mul_of_pos_left _ (show 0<queryArity by
    unfold queryArity;exact Nat.add_pos_left (by decide) _)).trans cap.le
  have read : C.Readable u := by
    refine ⟨fun i => (low i).trans (by omega),size,u0.left,u0.right,?_⟩
    intro j hj i
    exact (f _ (Or.inl ((record_bounds i _ (by omega)).2.trans_le room))).trans (links j hj i)
  have v : View C a (fun _ => 1) u := by
    refine ⟨read,by omega,fun _ => by omega,init,?_⟩
    intro i
    rw [show a+i.val+m=a+m+i.val by omega]
    exact u0.pointers i
  let tape' := dropTape tape (6+(4*m+2))
  obtain ⟨r,hr,y,ey,keep,frame,card,spec⟩ :=
    heap_fixed v tape' u0.base h.pos_a ⟨u0.start,last,u0.size,key⟩ low u0.depth stop h.capacity
      (record_inj m b) high pos width
  let g := pickOne (2^digitDepth n) R
  have st : Stable u y := fun j hj ok => keep j hj (by omega)
  have y0 := u0.move st frame
  have fit (i : Fin m) : y.mem (a+i.val)<radix P n := by
    rw [(spec i).1]
    change record b (g i)<_
    have := low (g i)
    omega
  obtain ⟨z,ez,sk,sm,put⟩ := save_run y0 ht (dropTape tape' r) X Y
    ((keep 19 (by decide) (by decide)).trans last) fit
  refine ⟨_,time_round h.pos hp hr,z,.seq eu (.seq ey ez),k.trans (st.trans sk),
    fun j hj out => (sm j out).trans ((frame j hj).trans (f j hj)),card,?_⟩
  intro i
  refine ⟨(put i).trans (spec i).1,(spec i).2.1,?_⟩
  have hh := (spec i).2.2
  push_cast at hh
  exact hh

end XYSort.RAM.Paths
end

-- Solutions.DigitFixed
section
namespace XYSort.RAM.Paths
open GapQueries MS Endpt Finset
variable {n m t a b : ℕ} {P : Program} {X Y : Fin n → ℝ} {s z : Data}
  {U V : Fin m → Cell n} {ε w : ℝ}
theorem residual_choice (k : ℕ) (δ : Fin m → ℝ) (t : ℕ) :
    residual δ (repChoice k δ) t = reduced k δ t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [residual,ih]; rfl

set_option maxHeartbeats 2100000 in
theorem rounds_fixed (h : BinStart P s U V a b) (ht : t≤digitRounds)
    (tape : ℕ → Fin (radix P n)) (hn : 3 ≤ n) (cap : queryArity*n^2 < radix P n)
    (pert : Perturbation X Y queryArity ε) (pos : 0 ≤ w) :
    let δ := gapsAt U V (perturbX X ε) (perturbY Y ε)
    (∀ i j, δ i-δ j ≤ w) →
    ∃ r ≤ charge t*(2^digitDepth n)*m, ∃ z, Exec P X Y tape (rounds t) s r z ∧
      Stable s z ∧ RecordFrame s z a b m ∧ BinStart P z U V a b ∧
      Achieved δ (repChoice (digitDepth n) δ) w b (digitDepth n) t z := by
  intro δ width
  induction t with
  | zero =>
    refine ⟨0,Nat.zero_le _,s,.skip,fun _ _ _ => rfl,fun _ _ _ => rfl,h,
      fun _ hj => by omega,fun _ hj => by omega,?_,fun ht => by omega⟩
    simpa only [residual,pow_zero,div_one] using width
  | succ t ih =>
    obtain ⟨r,hr,y,ey,k,frame,h0,ok⟩ := ih (by omega)
    have ht' : t<digitRounds := ht
    let rep := repChoice (digitDepth n) δ
    obtain ⟨u,hu,z,ez,keep,fr,num,out⟩ :=
      round_fixed h0 ht' (dropTape tape r) hn cap pert rep ok.links
        (show 0 ≤ w/((2:ℝ)^digitDepth n)^t by positivity) ok.width
    have eq := achieved_succ ht' h.room ok fr num out
    change Achieved δ (Function.update rep t (pickOne (2^digitDepth n) (residual δ rep t))) w b (digitDepth n) (t+1) z at eq
    rw [show pickOne (2^digitDepth n) (residual δ rep t) = rep t by
      unfold rep; rw [residual_choice];rfl,Function.update_eq_self] at eq
    have room := h.room
    refine ⟨r+u,?_,z,.seq ey ez,k.trans keep,?_,?_,eq⟩
    · rw [charge,add_mul,add_mul];exact Nat.add_le_add hr hu
    · intro j hj other
      refine (fr j hj ?_).trans (frame j hj other)
      rcases other with hj|hj
      · intro i e
        have := record_bounds (b:=b) i (2+t) (by omega)
        omega
      · exact Outside.right ht' hj
    · refine h0.transfer keep (fun i => fr _ (Or.inr (by omega)) (Outside.right ht' (by omega))) ?_
      intro i l hl
      exact fr _ (Or.inl ((record_bounds i _ (by omega)).2.trans_le room))
        (Outside.before i (by omega) ht')

theorem digits_fixed : ChosenSpec (fun _ => repChoice) (rounds digitRounds) (charge digitRounds) := by
  refine ⟨(rounds_flags _).1,(rounds_flags _).2,?_⟩
  intro n m P X Y tape s U V a b ε w hn cap pert h δ pos width
  obtain ⟨r,hr,z,ez,k,fr,_,ok⟩ := rounds_fixed h (le_refl digitRounds) tape hn cap pert pos width
  exact ⟨r,hr,z,ez,fun j hj ok => k j hj (by omega),fr,ok.links,ok.count,ok.size (by decide)⟩

end XYSort.RAM.Paths
end

-- Solutions.GramToPlan
section
namespace XYSort.RAM.Request
open MS Finset Endpt GapQueries Blocks Cross Signed Gap Gap.OpMap Filter FP.GB
set_option exponentiation.threshold 1100
variable {n M K W q H : ℕ} {s z v : Data} {J G : Finset (Fin M)}
    {P Q : Fin M → IndexPair n} {ε : ℝ} {tag : Fin M → Fin (matchingCount n)}
    {D : HeavyData n M K} {T : RoundTape n} {hp : 0<n}
    {B : Batches tag P Q (lightR n) K} {α : Fin M → Fin M → ℚ}
    {U : Program} {S : Fast.Scheme} {δ : Fin M → ℝ}
    {L : Bins.Layout (Bins.enumTimes (G∪J)) δ}
noncomputable section
theorem combine_frames {x y : Data} (hn : 5000≤n)
    (fa : DirectFrame n s x) (fb : Frame x y (301*n^5) 2) (fz : FormFrame n y z) :
    PlanFrame n s z ∧ CoreFrame n y z := by
  obtain ⟨p1,p2,p3,p4,_⟩ := cap_powers hn
  constructor
  · intro j hj
    rw [fz j (by omega) (by omega) (by omega) (by omega),fb _ (by omega),
      fa _ (by omega) (by omega) (by omega)]
  · exact fun j h => fz j (by omega) (by omega) (by omega) (by omega)



end
end XYSort.RAM.Request
end

section
open XYSort XYSort.RAM XYSort.RAM.Request
open MS Finset Endpt GapQueries Blocks Cross Signed Gap Gap.OpMap Filter FP.GB
set_option exponentiation.threshold 1100
variable {n M K W q H : ℕ} {s z v : Data} {J G : Finset (Fin M)}
    {P Q : Fin M → IndexPair n} {ε : ℝ} {tag : Fin M → Fin (matchingCount n)}
    {D : HeavyData n M K} {T : RoundTape n} {hp : 0<n}
    {B : Batches tag P Q (lightR n) K} {α : Fin M → Fin M → ℚ}
    {U : Program} {S : Fast.Scheme} {δ : Fin M → ℝ}
    {L : Bins.Layout (Bins.enumTimes (G∪J)) δ}
noncomputable section
set_option maxHeartbeats 2000000 in
theorem solution (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n)) (s : Data)
    (ph : Phase S H n U) (hm : M≤sampleLength n)
    (pert : Perturbation X Y queryArity ε)
    (mono : Monotone (gap P Q (signedInputs X Y ε))) (pos : ∀ i, 0<gap P Q (signedInputs X Y ε) i)
    (old : Recovered U s B D T hp G J α)
    (L : Bins.Layout (Bins.enumTimes (G∪J)) (gap P Q (signedInputs X Y ε))) :
    ∃ t≤setupTimeFactor S H*n^2, ∃ z, Exec U X Y tape (buildPlan S H) s t z ∧
      Planned S H s z tag P Q D T hp G J α L := by
  have hn := ph.big
  have small := hm.trans (sampleLength_le (by omega))
  have hq := old.selection.system.inputCount.le
  have dim := old.selection.basis.size
  have src := old.small
  obtain ⟨p1,p2,p3,p4,p5,_⟩ := cap_powers hn
  obtain ⟨area,width,rad,_⟩ := ph.order hq dim
  obtain ⟨t,ht,a,ea,da,ad,fa,ca,ta⟩ :=
    splitRank_run U X Y tape s tag P Q (linearMap tag P Q D T hp) J hn ph.cap
      (fun p => ph.init src p dim) ph.hf ph.nb small ph.hc old.base old.compiled old.pivots
      old.count old.«variables» (fun i hi => old.selection.bound i (old.selection.order.subset hi))
      old.selection.independent
      (fun i hi => old.fresh i (by omega) (by omega) (by omega) (by omega))
      (fun i hi _ => old.fresh i (by omega) (by omega) (by omega) (by omega)) old.«meta».2.2.2
  obtain ⟨b,eb,kb,fb,bw,bd⟩ := archive_run U X Y (dropTape tape t) a hn ph.cap da.base da.width ad
  obtain ⟨db,bak⟩ := persist tag P Q (linearMap tag P Q D T hp) J hn small src area da ca ta kb fb bw bd
  obtain ⟨u,hu,z,ez,kz,fz,per,log,built,rp,result,valid⟩ :=
    formPlan_run U X Y (dropTape (dropTape tape t) 8) s b Paths.digits_fixed ph.sp.req ph.hn ph.factor
      small ph.win ph.few ph.arity pert mono pos old width rad db L
  rw [result.fixed] at valid
  have frames := combine_frames hn fa fb fz
  exact ⟨t+(8+u),(Nat.add_le_add ht (Nat.add_le_add_left hu _)).trans (ph.time hq dim hm),z,
    .seq ea (.seq eb ez),⟨(kz _ (by decide)).trans db.base.1,(kz _ (by decide)).trans db.base.2.1,
    (kz _ (by decide)).trans db.base.2.2⟩,(kz _ (by decide)).trans db.rows,per,log,frames.1,
    bak.move hn small frames.2,built,rp,result,valid⟩
end
end
