-- Prove2me | solution 1 for XYSort.RAM.Request.Post.afterBlocks
-- status  : ACCEPTED   (prove)
-- author  : @orz
-- created : 2026-12-16T10:06:40.75229+00:00
-- url     : https://prove2.me/submissions/331441cf-1632-403c-b268-348e768bdc1d

import Definitions.hex_5f.hex_c9.Def_XYSortInterfaces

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

-- Solutions.OrderCount
section
namespace XYSort
open Finset
variable {n : ℕ}
def IsSumRank (r : Cell n → ℕ) : Prop :=
  Function.Injective r ∧ (∀ p, r p < n^2) ∧
    ∃ A B : Fin n → ℤ, ∀ p q : Cell n, r p < r q ↔
      val A B p < val A B q ∨
      (val A B p = val A B q ∧ (p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)))

end XYSort
end

-- Solutions.AllRanks
section
namespace XYSort
open Finset
noncomputable def allRanks (n : ℕ) : Finset (Cell n → ℕ) := by
  classical
  exact (univ.image fun r : Cell n → Fin (n^2) => fun p => (r p).val).filter IsSumRank

variable {n : ℕ}
@[simp] theorem mem_allRanks {r : Cell n → ℕ} : r ∈ allRanks n ↔ IsSumRank r := by
  classical
  unfold allRanks
  rw [mem_filter]
  exact ⟨And.right, fun h => ⟨mem_image.mpr ⟨fun p => ⟨r p,h.2.1 p⟩,mem_univ _,rfl⟩,h⟩⟩

private theorem mem_predecessors (A B : Fin n → ℤ) (p q : Cell n) :
    p ∈ predecessors A B q ↔ before A B p q := by
  classical
  simp [predecessors]

private theorem before_total (A B : Fin n → ℤ) (p q : Cell n) (h : p ≠ q) :
    before A B p q ∨ before A B q p := by
  have hh : p.1 ≠ q.1 ∨ p.2 ≠ q.2 := by
    by_contra! he
    exact h (Prod.ext he.1 he.2)
  unfold before
  omega

private theorem sumRank_lt (A B : Fin n → ℤ) (p q : Cell n) (h : before A B p q) :
    sumRank A B p < sumRank A B q := by
  apply card_lt_card
  constructor
  · intro x hx
    rw [mem_predecessors] at hx ⊢
    unfold before at *
    omega
  · intro hsub
    have hself := (mem_predecessors A B p p).mp (hsub ((mem_predecessors A B p q).mpr h))
    unfold before at hself
    omega

theorem sumRank_lt_iff (A B : Fin n → ℤ) (p q : Cell n) :
    sumRank A B p < sumRank A B q ↔ val A B p < val A B q ∨
      (val A B p = val A B q ∧ (p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2))) := by
  refine ⟨fun h => ?_,sumRank_lt A B p q⟩
  have hne : p ≠ q := ne_of_apply_ne (sumRank A B) h.ne
  exact (before_total A B p q hne).resolve_right fun h' => h.asymm (sumRank_lt A B q p h')

theorem sumRank_mem (A B : Fin n → ℤ) : sumRank A B ∈ allRanks n := by
  apply mem_allRanks.mpr
  refine ⟨?_,?_,A,B,sumRank_lt_iff A B⟩
  · intro p q he
    by_contra hne
    rcases before_total A B p q hne with h | h
    · exact (sumRank_lt A B p q h).ne he
    · exact (sumRank_lt A B q p h).ne he.symm
  · intro p
    have h : predecessors A B p ⊂ univ := by
      refine ⟨subset_univ _,fun hs => ?_⟩
      have hself := (mem_predecessors A B p p).mp (hs (mem_univ p))
      unfold before at hself
      omega
    simpa [sumRank,Cell,Fintype.card_prod,pow_two] using card_lt_card h

end XYSort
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

-- Solutions.BinCuts
section
namespace XYSort
open Finset
theorem mem_allowedCuts {N c : ℕ} {W : ℕ → ℕ} :
    c ∈ allowedCuts N W ↔ c + 1 < N ∧ binScan W (c+1) = 0 ∧ binReverse N W (c+1) = 0 := by
  simp only [allowedCuts, forbiddenCuts, mem_sdiff, mem_range, mem_filter]
  omega

end XYSort
end

-- Solutions.BlockFeasible
section
namespace XYSort
open Finset
open scoped Classical
namespace Blocks
variable {P G : Type} [Fintype P] [Fintype G]
variable {C : Finset ℕ} {W : ℕ → ℕ} {μ : ℕ → ℝ}
variable {n ℓ b : ℕ} {g : ℝ}
theorem sum_binWeight {ι : Type} (S : Finset ι) (p w : ι → ℕ) (B : Finset ℕ) :
    ∑ i ∈ B, binWeight S p w i = ∑ j ∈ S with p j ∈ B, w j := by
  simp only [binWeight, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_ite_eq]

end Blocks
end XYSort
end

-- Solutions.BlockSystem
section
namespace XYSort.Blocks
open Finset
variable {G : Type} [Fintype G] {M q N n H k a : ℕ}
    {good P : Finset (Fin M)} {α : Fin M → Fin M → ℚ}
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

-- Solutions.Shifts
section
namespace XYSort.Blocks
open Finset
open scoped Classical
/-- Shift in bits, with r the bit bounds and V the pivot weights of blocks. -/
def shift (ℓ : ℕ) (r V : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => shift ℓ r V i + r i + V i + V (i+1) + 100 * ℓ

variable {n ℓ N i j b : ℕ} {r V W : ℕ → ℕ} {C : Finset ℕ}
theorem shift_step :
    shift ℓ r V (i+1) = shift ℓ r V i + r i + V i + V (i+1) + 100 * ℓ := rfl

/-- Each interior weight is paid twice. -/
theorem shift_prefix (ℓ : ℕ) (r V : ℕ → ℕ) (i : ℕ) :
    shift ℓ r V i + V 0 = (∑ k ∈ range i, r k) + (∑ k ∈ range i, V k) +
      (∑ k ∈ range (i+1), V k) + i * (100 * ℓ) := by
  induction i with
  | zero => simp [shift]
  | succ i ih =>
    rw [shift_step, sum_range_succ r, sum_range_succ V (i+1),
      sum_range_succ V i, Nat.succ_mul i (100 * ℓ)]
    rw [sum_range_succ V i] at ih
    omega

/-- A single bound on all shifts, including the length of the shifted value. -/
theorem shift_bound (ℓ : ℕ) (r V : ℕ → ℕ) (hi : i < N) :
    shift ℓ r V i + r i ≤ (∑ k ∈ range N, r k) + 2 * (∑ k ∈ range N, V k) +
      N * (100 * ℓ) := by
  have a : (∑ k ∈ range (i+1), r k) ≤ ∑ k ∈ range N, r k :=
    sum_le_sum_of_subset (range_mono hi)
  rw [sum_range_succ] at a
  have b : (∑ k ∈ range (i+1), V k) ≤ ∑ k ∈ range N, V k :=
    sum_le_sum_of_subset (range_mono hi)
  have c : (∑ k ∈ range i, V k) ≤ ∑ k ∈ range N, V k :=
    sum_le_sum_of_subset (range_mono hi.le)
  have d := Nat.mul_le_mul_right (100 * ℓ) hi.le
  have e := shift_prefix ℓ r V i
  omega

theorem shift_gap (ℓ : ℕ) (r V : ℕ → ℕ) (hij : i < j) :
    shift ℓ r V i + r i + (∑ k ∈ Icc i j, V k) + 100 * ℓ ≤ shift ℓ r V j := by
  induction j,hij using Nat.le_induction with
  | base =>
    rw [shift_step, sum_Icc_succ_top (by omega), Icc_self, sum_singleton]
    omega
  | succ j hj ih =>
    rw [shift_step, sum_Icc_succ_top (by omega)]
    omega

theorem blockNo_le (C : Finset ℕ) (a : ℕ) : blockNo C a ≤ C.card := card_filter_le _ _

theorem blockNo_mono (C : Finset ℕ) : Monotone (blockNo C) := by
  intro a b hab
  exact card_le_card (monotone_filter_right _ fun _ _ h => lt_of_lt_of_le h hab)

theorem blockNo_eq {a : ℕ} (hab : a ≤ b) :
    blockNo C a = blockNo C b ↔ localBin C b a := by
  have sub : C.filter (· < a) ⊆ C.filter (· < b) :=
    monotone_filter_right _ fun _ _ h => lt_of_lt_of_le h hab
  constructor
  · intro h
    refine ⟨hab,?_⟩
    rintro ⟨c,hc,ha,hb⟩
    have he := eq_of_subset_of_card_le sub (le_of_eq h.symm)
    have hm : c ∈ C.filter (· < b) := mem_filter.mpr ⟨hc,hb⟩
    rw [← he] at hm
    exact (mem_filter.mp hm).2.not_ge ha
  · rintro ⟨_,hn⟩
    unfold blockNo
    apply le_antisymm (card_le_card sub)
    apply card_le_card
    intro c hc
    obtain ⟨hc,hb⟩ := mem_filter.mp hc
    exact mem_filter.mpr ⟨hc,lt_of_not_ge (fun ha => hn ⟨c,hc,ha,hb⟩)⟩

/-- Aggregate the bin weights into consecutive block weights. -/
def blockWeight (N : ℕ) (C : Finset ℕ) (W : ℕ → ℕ) : ℕ → ℕ :=
  binWeight (range N) (blockNo C) W

theorem sum_blockWeight (N : ℕ) (C : Finset ℕ) (W : ℕ → ℕ) :
    ∑ k ∈ range (C.card + 1), blockWeight N C W k = ∑ i ∈ range N, W i := by
  rw [blockWeight, sum_binWeight, filter_true_of_mem]
  exact fun i _ => mem_range.mpr (Nat.lt_succ_of_le (blockNo_le C i))

theorem blockWeight_interval {a : ℕ} (C : Finset ℕ) (W : ℕ → ℕ) (hb : b < N) :
    ∑ i ∈ Icc a b, W i ≤ ∑ k ∈ Icc (blockNo C a) (blockNo C b), blockWeight N C W k := by
  rw [blockWeight, sum_binWeight]
  apply sum_le_sum_of_subset
  intro i hi
  obtain ⟨ha,h⟩ := mem_Icc.mp hi
  exact mem_filter.mpr ⟨mem_range.mpr (h.trans_lt hb),
    mem_Icc.mpr ⟨blockNo_mono C ha,blockNo_mono C h⟩⟩

/-- Every shifted value fits the same total bit budget. -/
theorem block_shift_bound (ℓ N : ℕ) (C : Finset ℕ) (r W : ℕ → ℕ) (a : ℕ) :
    shift ℓ r (blockWeight N C W) (blockNo C a) + r (blockNo C a) ≤
      (∑ k ∈ range (C.card+1), r k) + 2 * (∑ i ∈ range N, W i) +
        (C.card+1) * (100 * ℓ) := by
  have h := shift_bound ℓ r (blockWeight N C W) (Nat.lt_succ_of_le (blockNo_le C a))
  rwa [sum_blockWeight] at h

/-- Shifted contribution from any earlier block. The spare 100ℓ bits
absorb the polynomial coefficient and the number of summands. -/
theorem earlier_shift {α x : ℝ} (hn : 0 < n) (hℓ : n ≤ 2^ℓ) (hij : i < j)
    (hα : |α| ≤ (n:ℝ)^4 * 2^(∑ k ∈ Icc i j, V k))
    (hx : |x| ≤ 2^(r i)) :
    |α * ((2:ℝ)^(shift ℓ r V i) * x)| ≤ 2^(shift ℓ r V j) / (n:ℝ)^50 := by
  have hnr : (n:ℝ) ≤ 2^ℓ := by exact_mod_cast hℓ
  have hgap := shift_gap ℓ r V hij
  rw [le_div_iff₀ (by positivity), abs_mul, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^(shift ℓ r V i))]
  calc
    _ ≤ ((n:ℝ)^4 * 2^(∑ k ∈ Icc i j, V k)) * (2^(shift ℓ r V i) * 2^(r i)) *
        (n:ℝ)^50 := by gcongr
    _ = (2:ℝ)^(shift ℓ r V i + r i + (∑ k ∈ Icc i j, V k)) * (n:ℝ)^54 := by
      rw [pow_add,pow_add]; ring
    _ ≤ (2:ℝ)^(shift ℓ r V i + r i + (∑ k ∈ Icc i j, V k)) * ((2:ℝ)^ℓ)^54 := by gcongr
    _ ≤ _ := by
      rw [← pow_mul, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)

/-- Shift prescribed for a bin, shared by all bins of its block. -/
def binShift (ℓ N : ℕ) (C : Finset ℕ) (r W : ℕ → ℕ) (a : ℕ) : ℕ :=
  shift ℓ r (blockWeight N C W) (blockNo C a)

variable {P G : Type} [Fintype P] [Fintype G]
/-- A family of terms (pivots or gaps) after shifting is bounded below by
its local sum times the block scale, less a term for each variable. -/
theorem shift_family
    (hn : 0 < n) (hℓ : n ≤ 2^ℓ) (hb : b < N)
    (p : P → ℕ) (α v : P → ℝ)
    (hp : ∀ k, α k ≠ 0 → p k ≤ b)
    (hα : ∀ k, α k ≠ 0 → |α k| ≤ (n:ℝ)^4 * 2^(∑ i ∈ Icc (p k) b, W i))
    (hv : ∀ k, α k ≠ 0 → |v k| ≤ 2^(r (blockNo C (p k)))) :
    let f := binShift ℓ N C r W
    (2:ℝ)^(f b) * (∑ k with localBin C b (p k), α k * v k) -
        Fintype.card P * (2^(f b) / (n:ℝ)^50) ≤
      ∑ k, α k * (2^(f (p k)) * v k) := by
  intro f
  let E : ℝ := 2^(f b) / (n:ℝ)^50
  have hE : 0 ≤ E := by unfold E; positivity
  rw [sum_filter,mul_sum,← card_univ, ← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
  apply sum_le_sum
  intro k _
  by_cases h : α k = 0
  · simp [h, show (0:ℝ) ≤ 2^(f b) / (n:ℝ)^50 from hE]
  have hl := hp k h
  split_ifs with hs
  · have eq : f (p k) = f b := by
      dsimp [f, binShift]
      rw [(blockNo_eq hl).mpr hs]
    rw [eq, mul_left_comm]
    exact sub_le_self _ hE
  · rw [mul_zero, zero_sub]
    have hij : blockNo C (p k) < blockNo C b :=
      lt_of_le_of_ne (blockNo_mono C hl) (fun he => hs ((blockNo_eq hl).mp he))
    have hα' : |α k| ≤ (n:ℝ)^4 * 2^(∑ i ∈ Icc (blockNo C (p k)) (blockNo C b),
        blockWeight N C W i) :=
      (hα k h).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num) (blockWeight_interval C W hb)) (by positivity))
    exact (abs_le.mp (earlier_shift hn hℓ hij hα' (hv k h))).1

/-- Combining the blocks, Section 5.6. For a local row with margin one,
reinserting all earlier pivot and gap terms preserves strict positivity.
The same shift function is used for every row and both families. -/
theorem shifted_row
    (hn : 0 < n) (hℓ : n ≤ 2^ℓ) (hb : b < N)
    (hcount : Fintype.card P + Fintype.card G < n^50)
    (p : P → ℕ) (s : G → ℕ) (α : P → ℝ) (c : G → ℤ) (v : P → ℝ) (D : G → ℝ)
    (hp : ∀ k, α k ≠ 0 → p k ≤ b)
    (hα : ∀ k, α k ≠ 0 → |α k| ≤ 2^(∑ i ∈ Icc (p k) b, W i))
    (hc : Forest.mass c ≤ n^4)
    (hs : ∀ k, c k ≠ 0 → s k ≤ b)
    (hv : ∀ k, α k ≠ 0 → |v k| ≤ 2^(r (blockNo C (p k))))
    (hD : ∀ k, c k ≠ 0 → |D k| ≤ 2^(r (blockNo C (s k))))
    (hlocal : 1 ≤ blockForm C b p s α c v D) :
    let f := binShift ℓ N C r W
    0 < (∑ k, α k * (2^(f (p k)) * v k)) + ∑ k, (c k : ℝ) * (2^(f (s k)) * D k) := by
  intro f
  have ha : ∀ k, α k ≠ 0 → |α k| ≤ (n:ℝ)^4 * 2^(∑ i ∈ Icc (p k) b, W i) := by
    intro k hk
    have hpw : (1:ℝ) ≤ (n:ℝ)^4 := by exact_mod_cast Nat.one_le_pow 4 n hn
    exact (hα k hk).trans (le_mul_of_one_le_left (by positivity) hpw)
  have hg : ∀ k, (c k : ℝ) ≠ 0 → |(c k : ℝ)| ≤ (n:ℝ)^4 * 2^(∑ i ∈ Icc (s k) b, W i) := by
    intro k _
    have hm : (c k).natAbs ≤ n^4 :=
      (single_le_sum (f := fun i => (c i).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ k)).trans hc
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
    exact le_trans (by exact_mod_cast hm : ((c k).natAbs:ℝ) ≤ (n:ℝ)^4)
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))
  have A := shift_family hn hℓ hb p α v hp ha hv
  have B := shift_family (C := C) (r := r) hn hℓ hb s (fun k => c k) D
    (fun k h => hs k (by exact_mod_cast h)) hg (fun k h => hD k (by exact_mod_cast h))
  have small : ((Fintype.card P:ℝ) + Fintype.card G) * (2^(f b) / (n:ℝ)^50) < 2^(f b) := by
    have hnr : (Fintype.card P:ℝ) + Fintype.card G < (n:ℝ)^50 := by exact_mod_cast hcount
    exact (mul_lt_mul_of_pos_right hnr (by positivity : 0 < (2:ℝ)^(f b) / (n:ℝ)^50)).trans_eq
      (mul_div_cancel₀ _ (by positivity))
  unfold blockForm at hlocal
  have large := mul_le_mul_of_nonneg_left hlocal (by positivity : 0 ≤ (2:ℝ)^(f b))
  dsimp only [f] at small large ⊢
  linarith only [A,B,small,large]

end XYSort.Blocks
end

-- Solutions.BlockMatrix
section
namespace XYSort.Blocks
open Finset
open scoped Classical
variable {G : Type} {M n H k a b q : ℕ}
namespace Plan
variable (A : Plan M G)
def coordBlock (H : ℕ) : A.Coord → ℕ
  | .inl j => blockNo (A.cuts H) (A.bin j)
  | .inr x => blockNo (A.cuts H) x.1.val

theorem coordBlock_eq {x : A.Coord} (hx : x ∈ A.cols H a b) : A.coordBlock H x = b := by
  rcases mem_union.mp hx with hj₀ | hi₀
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp hj₀
    exact (mem_filter.mp hj).2
  obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hi₀
  obtain ⟨r,_,hx⟩ := mem_biUnion.mp hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp hx
  exact (mem_filter.mp hi).2

theorem pivot_mem {t : Fin M} (ht : blockNo (A.cuts H) (A.bin t) = b)
    (j : A.P) (hj : j ∈ A.pivotTerms H t) : Sum.inl j ∈ A.cols H a b := by
  have local' := (mem_filter.mp hj).2
  refine mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,?_⟩))
  exact ((blockNo_eq local'.1).mpr local').trans ht

theorem gap_mem {t : Fin M} (ht : blockNo (A.cuts H) (A.bin t) = b)
    (i : Listed A.m) (hi : i ∈ A.gapTerms H t) (r : ℕ) (hr : r ∈ range a) :
    A.chosen i r ∈ A.cols H a b := by
  have local' := (mem_filter.mp hi).2
  refine mem_union_right _ (mem_biUnion.mpr ⟨i.1,mem_filter.mpr ⟨mem_univ _,?_⟩,
    mem_biUnion.mpr ⟨r,hr,?_⟩⟩)
  · exact ((blockNo_eq local'.1).mpr local').trans ht
  · exact mem_image_of_mem _ (mem_image_of_mem _ (mem_univ i.2))

theorem coeff_sum (c : Fin M → G → ℤ) {t : Fin M}
    (ht : blockNo (A.cuts H) (A.bin t) = b) (f : A.Coord → ℝ) :
    ∑ x ∈ A.cols H a b, (A.coeff H a c t x : ℝ) * f x =
      A.form H a c t (fun j => f (.inl j)) (fun i r j => f (A.repCol i r j)) := by
  simp only [coeff,Rat.cast_add,Rat.cast_sum,apply_ite Rat.cast,Rat.cast_zero,Rat.cast_intCast,
    add_mul,sum_add_distrib,sum_mul,ite_mul,zero_mul]
  unfold form blockForm
  congr 1
  · rw [sum_comm]
    refine sum_congr rfl ?_
    intro j hj
    rw [sum_ite_eq,if_pos (A.pivot_mem ht j hj)]
  · rw [sum_comm]
    refine sum_congr rfl ?_
    intro i hi
    rw [sum_comm,represented,mul_sum]
    refine sum_congr rfl ?_
    intro r hr
    rw [sum_ite_eq,if_pos (A.gap_mem ht i hi r hr)]
    rfl

end Plan
namespace Valid
end Valid
end XYSort.Blocks
namespace XYSort.Blocks.Plan
end XYSort.Blocks.Plan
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

-- Solutions.ModelLists
section
namespace XYSort.Signed
open Finset
variable {n M : ℕ}
/-- The paper uses indices starting from one, so the combined perturbation
ranges from 1 through n². -/
def lexCode (p : Cell n) : ℕ := p.1.val * n + p.2.val + 1

theorem lexCode_bound (p : Cell n) : lexCode p ≤ n^2 := by
  have h := Nat.mul_le_mul_right n (show p.1.val+1 ≤ n from p.1.isLt)
  rw [Nat.succ_mul] at h
  rw [pow_two]
  unfold lexCode
  omega

theorem lexCode_lt (p q : Cell n) (h : p.1 < q.1 ∨ p.1 = q.1 ∧ p.2 < q.2) :
    lexCode p < lexCode q := by
  unfold lexCode
  rcases h with ht | ⟨he,ht⟩
  · have hh := Nat.mul_le_mul_right n (show p.1.val + 1 ≤ q.1.val from ht)
    rw [Nat.succ_mul] at hh
    omega
  · rw [he]; omega

end XYSort.Signed
end

-- Solutions.BlockReduction
section
namespace XYSort
open Finset Filter Signed Blocks
namespace Family
variable {M n : ℕ} (D : Family M)
end Family
variable {n M : ℕ} {P Q : Fin M → IndexPair n} {good : Finset (Fin M)}
  {U : Finset (Input n)} {G : Finset (Fin M)} {Φ : Input n → Coord n M → ℤ}
theorem cover_loss (S E L : Finset (Fin M)) (h : S ⊆ (univ \ good) ∪ L ∪ E) :
    S.card ≤ (M - good.card) + L.card + E.card := by
  have h1 := (card_le_card h).trans (card_union_le _ _)
  apply (h1.trans (Nat.add_le_add_right (card_union_le _ _) _)).trans
  simp only [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,le_refl]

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

-- Solutions.CountDown
section
namespace XYSort.RAM.Count
/-- Invariant I describes memory after processing all indices at least i.
Registers 0, 1, 9 and the parameter registers from 22 on are protected. -/
theorem exec_descend {n : ℕ} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) (src m : ℕ) (body : Cmd) (cost : ℕ)
    (I : ℕ → (ℕ → ℕ) → Prop)
    (one : s.reg 1 = 1) (zero : s.reg 9 = 0)
    (start : s.reg src = m) (fit : m < radix P n) (init : I m s.mem)
    (step : ∀ i < m, ∀ (a : Data) (w : ℕ → Fin (radix P n)),
      a.reg 2 = i → (∀ j, j < 2 ∨ j = 9 ∨ 21 < j → a.reg j = s.reg j) → I (i+1) a.mem →
      ∃ b, Exec P X Y w body a cost b ∧ b.reg 2 = i ∧
        (∀ j, j < 2 ∨ j = 9 ∨ 21 < j → b.reg j = a.reg j) ∧ I i b.mem) :
    ∃ z, Exec P X Y tape (descend src body) s ((cost+3)*m+3) z ∧
      (∀ j, j < 2 ∨ j = 9 ∨ 21 < j → z.reg j = s.reg j) ∧ I 0 z.mem := by
  let loop := Cmd.whileLE 1 2 (.seq (.bin 2 .sub 2 1) body)
  have go (i : ℕ) (hi : i ≤ m) (a : Data) (w : ℕ → Fin (radix P n))
      (atI : a.reg 2 = i) (keep : ∀ j, j < 2 ∨ j = 9 ∨ 21 < j → a.reg j = s.reg j)
      (inv : I i a.mem) :
      ∃ z, Exec P X Y w loop a ((cost+3)*i+2) z ∧
        (∀ j, j < 2 ∨ j = 9 ∨ 21 < j → z.reg j = s.reg j) ∧ I 0 z.mem := by
    have one' := (keep 1 (by decide)).trans one
    induction i generalizing a w with
    | zero => exact ⟨a,.whileFalse (by omega),keep,inv⟩
    | succ i ih =>
      let b := a.write (radix P n) 2 (a.reg 2 + radix P n - a.reg 1)
      have dec : Exec P X Y (dropTape w 1) (.bin 2 .sub 2 1) a 1 b := .prim _
      have bi : b.reg 2 = i := by
        change (a.reg 2 + radix P n - a.reg 1) % radix P n = _
        rw [show a.reg 2 + radix P n - a.reg 1 = radix P n + i by omega,
          Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]
      have bk (j) (hj : j < 2 ∨ j = 9 ∨ 21 < j) : b.reg j = s.reg j :=
        (show b.reg j = a.reg j from if_neg (by omega)).trans (keep j hj)
      obtain ⟨c,run,ci,ck,cinv⟩ := step i hi b (dropTape (dropTape w 1) 1) bi bk inv
      have cs (j) (hj : j < 2 ∨ j = 9 ∨ 21 < j) : c.reg j = s.reg j :=
        (ck j hj).trans (bk j hj)
      obtain ⟨z,rest,zk,zinv⟩ := ih (by omega) c (dropTape w (1+(1+cost)+1))
        ci cs cinv ((cs 1 (by decide)).trans one)
      refine ⟨z,?_,zk,zinv⟩
      rw [show (cost+3)*(i+1)+2 = 1+(1+cost)+1+((cost+3)*i+2) by rw [Nat.mul_succ]; omega]
      exact .whileTrue (by omega) (.seq dec run) rest
  let a := s.write (radix P n) 2 (s.reg src + s.reg 9)
  have first : Exec P X Y tape (.bin 2 .add src 9) s 1 a := .prim _
  have ai : a.reg 2 = m := by simp [a,Data.write,start,zero,Nat.mod_eq_of_lt fit]
  obtain ⟨z,hz,post⟩ := go m le_rfl a (dropTape tape 1) ai
    (fun _ _ => if_neg (by omega)) init
  rw [show (cost+3)*m+3 = 1+((cost+3)*m+2) by omega]
  exact ⟨z,.seq first hz,post⟩

end XYSort.RAM.Count
end

-- Solutions.DualBuild
section
namespace XYSort.RAM.WT
open MS
theorem width {n : ℕ} (hn : 120000000 ≤ n) :
    0 < ell n ∧ 2^ell n < 4*n ∧ modelBits n + 3 < blocks n*ell n := by
  have hn' : 1 < 2*n := by omega
  have he : 0 < ell n := Nat.clog_pos (by decide) hn'
  refine ⟨he,?_,?_⟩
  · have h := Nat.pow_pred_clog_lt_self (by decide : 1<2) hn'
    rw [show ell n=(ell n).pred+1 from (Nat.succ_pred_eq_of_pos he).symm,pow_succ]
    unfold ell
    omega
  · unfold modelBits blocks
    rw [if_pos hn, Nat.add_mul]
    omega

end XYSort.RAM.WT
end

-- Solutions.MinorBitSum
section
namespace XYSort.Claim55
open Finset Matrix NormalSolve
theorem det_nat_bound {J : Type} [Fintype J] [DecidableEq J] {n w b : ℕ}
    (_hn : 2 ≤ n) (size : Fintype.card J ≤ n^w) (A : Matrix J J ℤ)
    (ha : ∀ i j, (A i j).natAbs ≤ n^b) : A.det.natAbs ≤ n^((w+b)*Fintype.card J) := by
  let N := Fintype.card J
  let absHom : ℤ →* ℕ :=
    { toFun := Int.natAbs, map_one' := Int.natAbs_one, map_mul' := Int.natAbs_mul }
  rw [Matrix.det_apply']
  apply (Int.natAbs_sum_le _ _).trans
  calc
    _ ≤ ∑ _ : Equiv.Perm J, ∏ _ : J, n^b := by
      apply sum_le_sum
      intro σ _
      rw [Int.cast_id,Int.natAbs_mul,Int.units_natAbs,one_mul]
      exact (map_prod absHom (fun i => A (σ i) i) univ).le.trans
        (prod_le_prod (fun _ _ => Nat.zero_le _) (fun i _ => ha (σ i) i))
    _ = N.factorial * (n^b)^N := by simp [Fintype.card_perm,N]
    _ ≤ (n^w)^N * (n^b)^N :=
      Nat.mul_le_mul_right _ ((Nat.factorial_le_pow N).trans (Nat.pow_le_pow_left size N))
    _ = _ := by rw [← mul_pow,← pow_add,← pow_mul]

end XYSort.Claim55
end

-- Solutions.PivotHeight
section
namespace XYSort.Blocks
open Matrix
/-- Bit bound for the common denominator and all numerator entries of
the pivot inverse. Replacing a row by a unit vector preserves the entry
bound, so the same determinant estimate applies to every cofactor. -/
theorem pivot_height {κ : Type} [Fintype κ] [DecidableEq κ] {n q : ℕ}
    (hn : 2 ≤ n) (hκ : Fintype.card κ ≤ q) (hq : q ≤ n^50)
    (U : Matrix κ κ ℤ) (hu : ∀ i j, (U i j).natAbs ≤ n^50) :
    U.det.natAbs ≤ 2^(100*q*ell n) ∧
    ∀ i j, (U.adjugate i j).natAbs ≤ 2^(100*q*ell n) := by
  have hpow : n ≤ 2^ell n :=
    (show n ≤ 2*n by omega).trans (Nat.le_pow_clog (by decide) (2*n))
  have bound (A : Matrix κ κ ℤ) (hA : ∀ i j, (A i j).natAbs ≤ n^50) :
      A.det.natAbs ≤ 2^(100*q*ell n) := by
    calc
      A.det.natAbs ≤ n^(100*Fintype.card κ) :=
        Claim55.det_nat_bound hn (hκ.trans hq) A hA
      _ ≤ n^(100*q) :=
        Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left 100 hκ)
      _ ≤ (2^ell n)^(100*q) := Nat.pow_le_pow_left hpow _
      _ = _ := by rw [← pow_mul,Nat.mul_comm (ell n)]
  refine ⟨bound U hu,?_⟩
  intro i j
  rw [adjugate_apply]
  apply bound
  intro k l
  rw [updateRow_apply,Pi.single_apply]
  split
  · split
    · exact Nat.one_le_pow _ _ (by omega)
    · exact Nat.zero_le _
  · exact hu k l

end XYSort.Blocks
end

-- Solutions.RestoreBound
section
namespace XYSort.Blocks
open Finset
variable {n M H k a q l : ℕ} {G : Type} [Fintype G] {A : Plan M G}
    {good : Finset (Fin M)} {time : G → Fin M} {g : Fin M → Fin q → ℤ} {c : Fin M → G → ℤ}
omit [Fintype G] in
theorem Plan.cuts_card (A : Plan M G) (H : ℕ) : (A.cuts H).card ≤ A.N := by
  have h : A.cuts H ⊆ range A.N := by
    intro i hi
    exact mem_range.mpr ((Nat.lt_succ_self i).trans (mem_allowedCuts.mp (mem_filter.mp hi).1).1)
  exact (card_le_card h).trans_eq (card_range _)

end XYSort.Blocks
end

-- Solutions.LightRootRAM
section
namespace XYSort.RAM.Request
open MS
set_option exponentiation.threshold 1100
variable {n : ℕ} {U : Program} {s z : Data}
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

-- Solutions.FastTransform
section
namespace XYSort.Fast
open Finset
variable {R d : ℕ} {α : Type} [CommSemiring α]
def plate (M : Mat R α) (j : Fin d) (x : Vec R d → α) (i : Vec R d) :=
  ∑ t, M (i j) t * x (Function.update i j t)

def sweep (M : Mat R α) (x : Vec R d → α) : ℕ → Vec R d → α
  | 0 => x
  | j+1 => if h : j<d then plate M ⟨j,h⟩ (sweep M x j) else sweep M x j

def tensor (M : Mat R α) (x : Vec R d → α) := sweep M x d

private def entry (M : Mat R α) (l : ℕ) (i k : Vec R d) (j : Fin d) : α :=
  if j.val < l then M (i j) (k j) else if i j = k j then 1 else 0

private theorem digit_step (M : Mat R α) (j : Fin d) (i k : Vec R d) :
    ∑ t, M (i j) t * ∏ v, entry M j.val (Function.update i j t) k v =
    ∏ v, entry M (j.val+1) i k v := by
  have part (t : Fin R) : ∏ v, entry M j.val (Function.update i j t) k v =
      (if t=k j then 1 else 0) * ∏ v ∈ univ.erase j, entry M (j.val+1) i k v := by
    rw [← mul_prod_erase univ _ (mem_univ j)]
    congr 1
    · simp [entry]
    · apply prod_congr rfl
      intro v hv
      have ne : v ≠ j := (mem_erase.mp hv).1
      have n : v.val ≠ j.val := fun e => ne (Fin.ext e)
      simp only [entry, Function.update_of_ne ne,show v.val < j.val+1 ↔ v.val < j.val by omega]
  simp_rw [part, ← mul_assoc]
  rw [← sum_mul, ← mul_prod_erase univ _ (mem_univ j)]
  simp [entry]

theorem sweep_apply (M : Mat R α) (x : Vec R d → α) (l : ℕ) (bound : l ≤ d) (i : Vec R d) :
    sweep M x l i = ∑ k, (∏ v, entry M l i k v) * x k := by
  induction l generalizing i with
  | zero =>
    simp only [sweep, entry, Nat.not_lt_zero, if_false, prod_boole, mem_univ, forall_const,
      ← funext_iff, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, if_true]
  | succ l ih =>
    rw [sweep, dif_pos (show l < d from bound),plate]
    simp_rw [ih (Nat.le_of_succ_le bound),mul_sum,← mul_assoc]
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    rw [← sum_mul]
    exact congrArg (· * x k) (digit_step M ⟨l,bound⟩ i k)

theorem tensor_apply (M : Mat R α) (x : Vec R d → α) (i : Vec R d) :
    tensor M x i = ∑ k, (∏ v, M (i v) (k v)) * x k := by
  rw [tensor,sweep_apply _ _ _ le_rfl]
  simp only [entry,Fin.isLt,if_true]

def op (U V W : Mat R α) (x y : Vec R d → α) (j : Vec R d) :=
  tensor W (fun t => tensor U x t * tensor V y t) j

theorem op_expand (U V W : Mat R α) (x y : Vec R d → α) (j : Vec R d) :
    op U V W x y j =
      ∑ a, ∑ b, (∏ i, ∑ t, W (j i) t * U t (a i) * V t (b i)) * (x a * y b) := by
  simp only [op,tensor_apply,sum_mul,mul_sum]
  conv_rhs => rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [Fintype.prod_sum (κ := fun _ : Fin d => Fin R),sum_mul]
  apply sum_congr rfl
  intro t _
  rw [prod_mul_distrib,prod_mul_distrib]
  ring

theorem op_map {β : Type} [CommSemiring β] (g : α →+* β)
    (U V W : Mat R α) (x y : Vec R d → α) (j : Vec R d) :
    g (op U V W x y j) = op (fun i k => g (U i k)) (fun i k => g (V i k))
      (fun i k => g (W i k)) (g ∘ x) (g ∘ y) j := by
  simp only [op_expand,map_sum,map_mul,map_prod,Function.comp_apply]

def address (i : Vec R d) := (finFunctionFinEquiv i).val

theorem address_lt (i : Vec R d) : address i < R^d := (finFunctionFinEquiv i).isLt

theorem address_digit (i : Vec R d) (j : Fin d) :
    address i / R^j.val % R = (i j).val := by
  change ((finFunctionFinEquiv.symm (finFunctionFinEquiv i)) j).val = _
  rw [Equiv.symm_apply_apply]

theorem address_update (i : Vec R d) (j : Fin d) (t : Fin R) :
    address (Function.update i j t) =
      address i - address i / R^j.val % R * R^j.val + t.val*R^j.val := by
  rw [address_digit]
  unfold address
  rw [finFunctionFinEquiv_apply,finFunctionFinEquiv_apply,
    ← add_sum_erase univ _ (mem_univ j),← add_sum_erase univ (fun v => (i v).val * R^v.val) (mem_univ j)]
  have part : ∑ v ∈ univ.erase j, (Function.update i j t v).val * R^v.val =
      ∑ v ∈ univ.erase j, (i v).val * R^v.val := by
    apply sum_congr rfl
    intro v hv
    rw [Function.update_of_ne (mem_erase.mp hv).1]
  rw [part,Function.update_self]
  omega

end XYSort.Fast
end

-- Solutions.FastConvolution
section
namespace XYSort.Fast
open Finset Matrix
variable {K d : ℕ}
theorem scale_pos (K : ℕ) : 0 < scale K := by
  apply Int.natAbs_pos.mpr
  apply Matrix.det_vandermonde_ne_zero_iff.mpr
  intro i j h
  exact Fin.ext (Int.natCast_inj.mp h)

theorem interpolate (i j a : Fin (2*K)) (h : i.val+j.val<2*K) :
    ∑ t, back K a t * forward K t i * forward K t j =
      if i.val+j.val=a.val then (scale K : ℤ) else 0 := by
  let b : Fin (2*K) := ⟨i.val+j.val,h⟩
  have mul (t : Fin (2*K)) : forward K t i * forward K t j = vand K t b := by
    change (points K t) ^ i.val * (points K t) ^ j.val = (points K t) ^ (i.val+j.val)
    rw [pow_add]
  simp_rw [mul_assoc,mul,back,mul_assoc]
  rw [← mul_sum, ← Matrix.mul_apply, Matrix.adjugate_mul, Matrix.smul_apply, Matrix.one_apply]
  by_cases he : a=b
  · rw [if_pos he,smul_eq_mul,mul_one,Int.sign_mul_self]
    rw [if_pos (show i.val+j.val=a.val from congrArg Fin.val he.symm)]
    rfl
  · rw [if_neg he,smul_eq_mul,mul_zero,mul_zero]
    exact (if_neg (fun e => he (Fin.ext e.symm))).symm

def exponent {R : ℕ} (K : ℕ) (a : Vec R d) := ∑ j, (a j).val * K^j.val

def Fits (K : ℕ) (a : Vec (2*K) d) := ∀ j, (a j).val < K

instance fitsDecidable (a : Vec (2*K) d) : Decidable (Fits K a) := by
  unfold Fits
  infer_instance

def source (K : ℕ) (x : ℕ) (a : Vec (2*K) d) :=
  if Fits K a then x / 2^(exponent K a) % 2 else 0

def coeff (K x y : ℕ) (j : Vec (2*K) d) :=
  ∑ a : Vec (2*K) d, ∑ b : Vec (2*K) d,
    if ∀ l, (a l).val + (b l).val = (j l).val then source K x a * source K y b else 0

theorem coeff_bound (K x y : ℕ) (j : Vec (2*K) d) :
    coeff K x y j ≤ ((2*K)^d)^2 := by
  have one (x : ℕ) (a : Vec (2*K) d) : source K x a ≤ 1 := by
    unfold source
    split
    · exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
    · decide
  unfold coeff
  refine (sum_le_sum (s := univ) (g := fun _ : Vec (2*K) d => ∑ _ : Vec (2*K) d, 1)
    (fun a _ => sum_le_sum fun b _ => ?_)).trans ?_
  · split
    · exact Nat.mul_le_mul (one _ _) (one _ _)
    · decide
  · simp [Vec,sq]

theorem coeff_expand (K x y : ℕ) (j : Vec (2*K) d) :
    op (forward K) (forward K) (back K)
      (fun a => (source K x a : ℤ)) (fun a => (source K y a : ℤ)) j =
      (↑(scale K)^d:ℤ) * (coeff K x y j : ℤ) := by
  rw [op_expand,coeff]
  simp only [Nat.cast_sum,mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  by_cases ha : Fits K a
  · by_cases hb : Fits K b
    · have h (l : Fin d) := interpolate (a l) (b l) (j l) (by
        have := ha l
        have := hb l
        omega)
      simp_rw [h]
      rw [prod_ite_zero]
      simp only [mem_univ,forall_const,prod_const,card_univ,Fintype.card_fin]
      split <;> simp
    · simp [source,hb]
  · simp [source,ha]

theorem restore (K x y : ℕ) (j : Vec (2*K) d) {R : ℕ} [NeZero R]
    (room : scale K ^ d * ((2*K)^d)^2 < R) :
    (op (fun i t => (forward K i t : ZMod R)) (fun i t => (forward K i t : ZMod R))
      (fun i t => (back K i t : ZMod R)) (fun a => (source K x a : ZMod R))
      (fun a => (source K y a : ZMod R)) j).val / (scale K ^ d) = coeff K x y j := by
  have h := congrArg (Int.castRingHom (ZMod R)) (coeff_expand K x y j)
  rw [op_map] at h
  simp only [Int.coe_castRingHom,Function.comp_def,Int.cast_natCast,Int.cast_pow,Int.cast_mul] at h
  have lim := (Nat.mul_le_mul_left (scale K ^ d) (coeff_bound K x y j)).trans_lt room
  rw [h,← Nat.cast_pow,← Nat.cast_mul,ZMod.val_natCast_of_lt lim]
  exact Nat.mul_div_cancel_left _ (Nat.pow_pos (scale_pos K))

end XYSort.Fast
end

-- Solutions.FastMultiply
section
namespace XYSort.Fast
open Finset
variable {K d : ℕ}
private theorem bit_sum (x u : ℕ) :
    ∑ i ∈ range u, (x / 2^i % 2)*2^i = x % 2^u := by
  induction u with
  | zero => simp [Nat.mod_one]
  | succ u ih =>
    rw [sum_range_succ,ih,pow_succ]
    have h := Nat.mod_add_div x (2^u)
    have g := Nat.mod_add_div (x / 2^u) 2
    have b := Nat.mod_add_div x (2^u*2)
    rw [← Nat.div_div_eq_div_mul] at b
    have p := congrArg (fun z => 2^u * z) g
    rw [Nat.mul_add,← Nat.mul_assoc,Nat.mul_comm (2^u)] at p
    omega

def inflate (a : Vec K d) : Vec (2*K) d := fun j => ⟨(a j).val,by have := (a j).isLt; omega⟩

theorem inflate_ok (a : Vec K d) : Fits K (inflate a) := fun j => (a j).isLt

theorem source_sum (K d x : ℕ) (h : x < 2^(K^d)) :
    ∑ a : Vec (2*K) d, source K x a * 2^(exponent K a) = x := by
  have he : ∑ a : Vec (2*K) d, source K x a * 2^(exponent K a) =
      ∑ a ∈ (univ : Finset (Vec (2*K) d)).filter (Fits K), (x / 2^(exponent K a) % 2) * 2^(exponent K a) := by
    simp [sum_filter,source,ite_mul]
  rw [he]
  conv_rhs => rw [← Nat.mod_eq_of_lt h,← bit_sum]
  apply sum_bij (fun a _ => exponent K a)
  · intro a ha
    have hm := (mem_filter.mp ha).2
    let a' : Vec K d := fun j => ⟨(a j).val,hm j⟩
    exact mem_range.mpr (address_lt a')
  · intro a ha b hb eq
    have hm := (mem_filter.mp ha).2
    have hn := (mem_filter.mp hb).2
    let a' : Vec K d := fun j => ⟨(a j).val,hm j⟩
    let b' : Vec K d := fun j => ⟨(b j).val,hn j⟩
    have h' : a'=b' := finFunctionFinEquiv.injective (Fin.ext eq)
    funext j
    exact Fin.ext (congrArg (@Fin.val K) (congrFun h' j))
  · intro i hi
    let t : Fin (K^d) := ⟨i,mem_range.mp hi⟩
    let a : Vec K d := finFunctionFinEquiv.symm t
    exact ⟨inflate a,mem_filter.mpr ⟨mem_univ _,inflate_ok a⟩,
      congrArg Fin.val (finFunctionFinEquiv.apply_symm_apply t)⟩
  · intro a _
    rfl

theorem coeff_sum (K d x y : ℕ) (hx : x < 2^(K^d)) (hy : y < 2^(K^d)) :
    ∑ j : Vec (2*K) d, coeff K x y j * 2^(exponent K j) = x*y := by
  conv_rhs => rw [← source_sum K d x hx,← source_sum K d y hy]
  simp only [coeff,sum_mul,mul_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  by_cases ha : Fits K a
  · by_cases hb : Fits K b
    · let c : Vec (2*K) d := fun j => ⟨(a j).val+(b j).val,by
        have := ha j
        have := hb j
        omega⟩
      have hc : exponent K c = exponent K a + exponent K b := by
        simp only [exponent,c,Nat.add_mul,sum_add_distrib]
      rw [Fintype.sum_eq_single c]
      · rw [if_pos (by intro j; rfl),hc,pow_add]
        ring
      · intro t ht
        rw [if_neg (fun h => ht (funext fun j => Fin.ext (h j).symm)),zero_mul]
    · simp [source,hb]
  · simp [source,ha]

end XYSort.Fast
end

-- Solutions.FastMemory
section
namespace XYSort.RAM.FM
open XYSort.Fast MS
scoped instance nonzero (P : Program) (n : ℕ) : NeZero (radix P n) :=
  ⟨(radix_pos P n).ne'⟩

def At {R d : ℕ} (P : Program) (n : ℕ) (s : Data) (a : ℕ)
    (x : Vec R d → ZMod (radix P n)) :=
  ∀ i, s.mem (a+address i) = (x i).val

def Table {R : ℕ} (P : Program) (n : ℕ) (s : Data) (c : ℕ) (M : Mat R (ZMod (radix P n))) :=
  ∀ i j, s.mem (c+i.val*R+j.val) = (M i j).val

theorem addr_eq {R d i : ℕ} (hi : i < R^d) :
    address (finFunctionFinEquiv.symm (⟨i,hi⟩ : Fin (R^d))) = i := by
  unfold address
  rw [Equiv.apply_symm_apply]

theorem addr_inj {R d : ℕ} {i j : Vec R d} (h : address i = address j) : i=j :=
  finFunctionFinEquiv.injective (Fin.ext h)

theorem At.move {P : Program} {n R d a b m : ℕ} {s z : Data}
    {x : Vec R d → ZMod (radix P n)} (h : At P n s a x) (fr : Frame s z b m)
    (apart : Apart a (R^d) b m) : At P n z a x := by
  intro i
  have := address_lt i
  unfold Apart at apart
  rw [fr _ (by omega),h]

theorem Table.move {P : Program} {n R a b m : ℕ} {s z : Data}
    {M : Mat R (ZMod (radix P n))} (h : Table P n s a M) (fr : Frame s z b m)
    (apart : Apart a (R*R) b m) : Table P n z a M := by
  intro i j
  have hi := Nat.mul_le_mul_right R (show i.val+1≤R from i.isLt)
  rw [Nat.succ_mul] at hi
  have := j.isLt
  unfold Apart at apart
  rw [fr _ (by omega),h]

theorem base_keep {s z : Data} {n k : ℕ} (h : Base n s) (f : Stable s z k) : Base n z :=
  ⟨(f 0 (by omega)).trans h.1,(f 1 (by omega)).trans h.2.1,(f 9 (by omega)).trans h.2.2⟩

end XYSort.RAM.FM
end

-- Solutions.DivBorrow
section
namespace XYSort.RAM.DV
open MS
theorem Bits.move {s z : Data} {p a x b m : ℕ}
    (h : Bits s p a x) (fr : Frame s z b m) (sep : Apart a p b m) :
    Bits z p a x := by
  intro i hi
  unfold Apart at sep
  rw [fr _ (by omega),h _ hi]

def diff (p x y c : ℕ) := (x+2^p-(y+c))%2^p

def borrow (x y c : ℕ) := if x<y+c then 1 else 0

variable {p x y c j k : ℕ}
theorem diff_eq (hx : x<2^p) (hy : y<2^p) (hc : c≤1) :
    x+2^p*borrow x y c = y+diff p x y c+c := by
  unfold diff borrow
  split
  next lt =>
    rw [Nat.mod_eq_of_lt (by omega),Nat.mul_one]
    omega
  next ge =>
    rw [show x+2^p-(y+c) = x-(y+c)+2^p by omega,Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega),Nat.mul_zero]
    omega

def BorrowAt (p x y c j k : ℕ) :=
  k≤1 ∧ x/2^j+2^(p-j)*borrow x y c=y/2^j+diff p x y c/2^j+k

theorem borrow_next (hj : j<p) (h : BorrowAt p x y c j k) :
    let t := (x/2^j%2+2)-(y/2^j%2+k)
    t%2=diff p x y c/2^j%2 ∧ BorrowAt p x y c (j+1) (1-t/2) := by
  obtain ⟨hk,h⟩ := h
  rw [show p-j=p-(j+1)+1 by omega,pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc] at h
  dsimp only [BorrowAt]
  rw [pow_succ,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul]
  omega

theorem borrow_last (hx : x<2^p) (hy : y<2^p) (h : BorrowAt p x y c p k) :
    k=borrow x y c := by
  have hd : diff p x y c < 2^p := Nat.mod_lt _ (by positivity)
  simpa [Nat.div_eq_of_lt hx,Nat.div_eq_of_lt hy,Nat.div_eq_of_lt hd] using h.2.symm

end XYSort.RAM.DV
end

-- Solutions.DivSubtract
section
namespace XYSort.RAM.DV
open MS
private theorem safe_sub {r a b : ℕ} (h : b≤a) (hi : a<r) :
    (a+r-b)%r=a-b := by
  rw [show a+r-b=a-b+r by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

variable {n p a b e x y c : ℕ}
set_option maxHeartbeats 800000 in
theorem subtract_correct (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data)
    (hp : 0<p) (big : 3<radix P n)
    (ha : a+p < radix P n) (hb : b+p < radix P n) (he : e+p < radix P n)
    (base : Base n s) (rp : s.reg 35=p) (rc : s.reg 37=c)
    (ra : s.reg 39=a) (rb : s.reg 45=b) (re : s.reg 46=e)
    (sep₁ : e≤a ∨ a+p≤e) (sep₂ : e≤b ∨ b+p≤e)
    (hx : x<2^p) (hy : y<2^p) (hc : c≤1) (vx : Bits s p a x) (vy : Bits s p b y) :
    ∃ z, Exec P X Y tape subtract s (3+((12+3)*p+2)) z ∧ Stable s z 47 ∧
      Frame s z e p ∧ Bits z p e (diff p x y c) ∧ z.reg 37=borrow x y c := by
  let I := fun (j : ℕ) (w : Data) =>
    (∀ l, l<2 ∨ 6<l ∧ l≠37 → w.reg l=s.reg l) ∧ w.reg 4=2 ∧
    Frame s w e j ∧ Bits w j e (diff p x y c) ∧ BorrowAt p x y c j (w.reg 37)
  let z₀ := calculate P X Y tape s subInit
  have ez₀ : Exec P X Y tape (straight subInit) s 3 z₀ := straight_exec P X Y subInit tape s
  have sz₀ (l : ℕ) (h : l<2 ∨ 4<l) : z₀.reg l=s.reg l := by
    simp only [z₀,subInit,calculate,Prim.eval,Data.write,if_false,
      show l≠2 by omega,show l≠3 by omega,show l≠4 by omega]
  have z₀2 : z₀.reg 2=0 := by simp [z₀,subInit,calculate,Prim.eval,Data.write]
  have z₀3 : z₀.reg 3=0+p-1 := by
    simp (config := {decide := true}) only [z₀,subInit,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,rp,base.2.1,safe_sub hp (show p<radix P n by omega),zero_add]
  have start : I 0 z₀ := by
    refine ⟨fun l h => sz₀ l (by omega),Nat.mod_eq_of_lt (show 2<radix P n by omega),
      fun _ _ => rfl,fun _ h => absurd h (Nat.not_lt_zero _),?_⟩
    rw [sz₀ _ (by decide),rc]
    simpa [BorrowAt,hc] using diff_eq hx hy hc
  have step (j : ℕ) (hj : j<p) (w : Data) (τ : ℕ → Fin (radix P n))
      (cur : w.reg 2=0+j) (stop : w.reg 3=0+p-1) (unit : w.reg 1=1) (inv : I j w) :
      ∃ v, Exec P X Y τ (straight subOps) w 12 v ∧ v.reg 2=0+j ∧ v.reg 3=0+p-1 ∧
        v.reg 1=1 ∧ I (j+1) (v.write (radix P n) 2 (0+j+1)) := by
    obtain ⟨sw,w4,fw,bw,cw⟩ := inv
    let v := calculate P X Y τ w subOps
    have ev : Exec P X Y τ (straight subOps) w 12 v := straight_exec P X Y subOps τ w
    have sv (l : ℕ) (h : l≠5 ∧ l≠6 ∧ l≠37) : v.reg l=w.reg l := by
      simp only [v,subOps,calculate,Prim.eval,Data.write,Data.store,if_false,h.1,h.2.1,h.2.2]
    have w39 := (sw 39 (by decide)).trans ra
    have w45 := (sw 45 (by decide)).trans rb
    have w46 := (sw 46 (by decide)).trans re
    have w2 := cur.trans (zero_add j)
    have mx := (fw (a+j) (by omega)).trans (vx j hj)
    have my := (fw (b+j) (by omega)).trans (vy j hj)
    let t := (x/2^j%2+2)-(y/2^j%2+w.reg 37)
    have hc' := cw.1
    have t₁ : y/2^j%2+w.reg 37≤x/2^j%2+2 := by omega
    have t₂ : t≤3 := by unfold t; omega
    have vals : v.reg 37=1-t/2 ∧
        ∀ l, v.mem l=if l=e+j then t%2 else w.mem l := by
      have s₁ := safe_sub t₁ (show x/2^j%2+2<radix P n by omega)
      have s₂ := safe_sub (show t/2≤1 by omega) (show 1<radix P n by omega)
      unfold t at s₂ t₂ ⊢
      simp (config := {decide := true}) only [v,subOps,calculate,Prim.eval,Data.write,Data.store,
        Op.eval,if_true,if_false,w2,w4,w39,w45,w46,unit,mx,my,
        Nat.mod_eq_of_lt (show a+j<radix P n by omega),
        Nat.mod_eq_of_lt (show b+j<radix P n by omega),
        Nat.mod_eq_of_lt (show e+j<radix P n by omega),
        Nat.mod_eq_of_lt (show x/2^j%2<radix P n by omega),
        Nat.mod_eq_of_lt (show y/2^j%2<radix P n by omega),
        Nat.mod_eq_of_lt (show x/2^j%2+2<radix P n by omega),
        Nat.mod_eq_of_lt (show y/2^j%2+w.reg 37<radix P n by omega),
        s₁,s₂,Nat.mod_eq_of_lt (show ((x/2^j%2+2)-(y/2^j%2+w.reg 37))/2<radix P n by omega),
        Nat.mod_eq_of_lt (show ((x/2^j%2+2)-(y/2^j%2+w.reg 37))%2<radix P n by omega),
        forall_const,and_self]
    have more := borrow_next hj cw
    refine ⟨v,ev,(sv _ (by decide)).trans cur,(sv _ (by decide)).trans stop,
      (sv _ (by decide)).trans unit,?_,(sv _ (by decide)).trans w4,?_,?_,?_⟩
    · intro l hl
      exact (show (v.write (radix P n) 2 (0+j+1)).reg l=v.reg l from if_neg (by omega)).trans
        ((sv _ (by omega)).trans (sw _ hl))
    · intro l hl
      change v.mem l = _
      rw [vals.2,if_neg (by omega),fw _ (by omega)]
    · intro l hl
      change v.mem (e+l) = _
      rw [vals.2]
      split
      next eq => rw [show l=j by omega]; exact more.1
      next ne => exact bw _ (by omega)
    · change BorrowAt p x y c (j+1) (v.reg 37)
      rw [vals.1]
      exact more.2
  obtain ⟨z,ez,_,_,_,sz,_,fz,bz,cz⟩ :=
    exec_range (base:=0) (m:=p) (cur:=2) (last:=3) (one:=1) P X Y (dropTape tape 3)
      z₀ (straight subOps) I 12 (by decide) (by decide) (by omega) (by omega)
      z₀2 z₀3 ((sz₀ 1 (by decide)).trans base.2.1) start step
  exact ⟨z,.seq ez₀ ez,fun i hi => sz i (by omega),fz,bz,borrow_last hx hy cz⟩

end XYSort.RAM.DV
end

-- Solutions.FastPlate
section
namespace XYSort.RAM.FM
open XYSort.Fast MS Finset
variable {n R d a c : ℕ} (P : Program) (X Y : Fin n → ℝ)
  (tape : ℕ → Fin (radix P n)) (s : Data)
def dot {m : ℕ} (x y : Fin R → ZMod m) (u : ℕ) :=
  ∑ t : Fin R, if t.val < u then y t * x t else 0

theorem dot_succ {m : ℕ} (x y : Fin R → ZMod m) (u : Fin R) :
    dot x y (u.val+1) = dot x y u.val + y u * x u := by
  have split (t : Fin R) : (if t.val < u.val+1 then y t*x t else 0) =
      (if t.val < u.val then y t*x t else 0) + (if t=u then y t*x t else 0) := by
    by_cases h : t=u
    · subst t; simp
    · have ne : t.val ≠ u.val := fun e => h (Fin.ext e)
      simp [h,show t.val < u.val+1 ↔ t.val < u.val by omega]
  unfold dot
  simp_rw [split,sum_add_distrib]
  simp

def Hold (s z : Data) :=
  z.mem=s.mem ∧ ∀ j, j<7 ∨ j=9 ∨ j=10 ∨ 16<j → z.reg j=s.reg j

set_option maxHeartbeats 800000 in
theorem dot_correct {e : ℕ} (x y : Fin R → ZMod (radix P n))
    (hR : 0<R) (size : R<radix P n)
    (rr : s.reg 8=0) (rs : s.reg 10=R-1) (ru : s.reg 1=1) (rz : s.reg 7=0)
    (ra : s.reg 5=a) (rc : s.reg 6=c) (re : s.reg 27=e)
    (ha : ∀ t : Fin R, a+t.val*e < radix P n) (hc : c+R < radix P n)
    (hx : ∀ t : Fin R, s.mem (a+t.val*e)=(x t).val)
    (hy : ∀ t : Fin R, s.mem (c+t.val)=(y t).val) :
    ∃ z, Exec P X Y tape dotCmd s (10*R+2) z ∧ Hold s z ∧
      z.reg 7=(∑ t, y t*x t).val := by
  let I (u : ℕ) (v : Data) := Hold s v ∧ v.reg 7=(dot x y u).val
  have init : I 0 s := ⟨⟨rfl,fun _ _ => rfl⟩,by simp [dot,rz]⟩
  have step (u : ℕ) (hu : u<R) (v : Data) (w : ℕ → Fin (radix P n))
      (start : v.reg 8=0+u) (stop : v.reg 10=0+R-1) (one : v.reg 1=1) (inv : I u v) :
      ∃ z, Exec P X Y w (straight dotCode) v 7 z ∧ z.reg 8=0+u ∧
        z.reg 10=0+R-1 ∧ z.reg 1=1 ∧ I (u+1) (z.write (radix P n) 8 (0+u+1)) := by
    let t : Fin R := ⟨u,hu⟩
    obtain ⟨⟨mem,stay⟩,sum⟩ := inv
    let z := calculate P X Y w v dotCode
    have keep (j : ℕ) (hj : j<7 ∨ 7<j ∧ j<11 ∨ 16<j) : z.reg j=v.reg j := by
      simp only [z,calculate,dotCode,Prim.eval,Data.write,show j ≠ 7 by omega,
        show j ≠ 11 by omega,show j ≠ 12 by omega,show j ≠ 13 by omega,
        show j ≠ 14 by omega,show j ≠ 15 by omega,show j ≠ 16 by omega,if_false]
    refine ⟨z,straight_exec P X Y dotCode w v,(keep 8 (by decide)).trans start,
      (keep 10 (by decide)).trans stop,(keep 1 (by decide)).trans one,⟨mem,?_⟩,?_⟩
    · intro j hj
      exact (show (z.write _ 8 _).reg j = z.reg j from if_neg (by omega)).trans
        ((keep j (by omega)).trans (stay j hj))
    have sa : a+u*e < radix P n := ha t
    have se : u*e < radix P n := by omega
    have sc : c+u < radix P n := by omega
    have xm : s.mem (a+u*e)=(x t).val := hx t
    have ym : s.mem (c+u)=(y t).val := hy t
    have out : (dot x y (u+1)).val = ((dot x y u).val + ((y t).val * (x t).val % radix P n)) % radix P n :=
      (congrArg ZMod.val (dot_succ x y t)).trans (by rw [ZMod.val_add,ZMod.val_mul])
    simp (config := {decide:=true}) only [z,calculate,dotCode,Prim.eval,Data.write,Op.eval,
      if_false,if_true,start,zero_add,sum,stay 5 (by decide),stay 6 (by decide),
      stay 27 (by decide),ra,rc,re,mem,Nat.mod_eq_of_lt se,Nat.mod_eq_of_lt sa,
      Nat.mod_eq_of_lt sc,xm,ym,Nat.mod_eq_of_lt (x t).val_lt,Nat.mod_eq_of_lt (y t).val_lt,out]
  obtain ⟨z,run,_,_,_,keep,out⟩ := exec_range (cur:=8) (last:=10) (one:=1) (base:=0) (m:=R)
    P X Y tape s (straight dotCode) I 7 (by decide) (by decide) (by omega) (by omega)
      rr (by omega) ru init step
  refine ⟨z,run,keep,?_⟩
  simpa [dot, Fin.isLt] using out

end XYSort.RAM.FM
end

-- Solutions.FastCell
section
namespace XYSort.RAM.FM
open XYSort.Fast MS Finset
variable {n R d a c : ℕ} (P : Program) (X Y : Fin n → ℝ)
  (tape : ℕ → Fin (radix P n)) (s : Data)
set_option maxHeartbeats 800000 in
theorem cell_correct (i : Vec R d) (j : Fin d)
    {x : Vec R d → ZMod (radix P n)} {M : Mat R (ZMod (radix P n))}
    (base : Base n s) (ri : s.reg 2=address i)
    (ra : s.reg 22=a) (rr : s.reg 25=R) (rc : s.reg 26=c)
    (re : s.reg 27=R^j.val)
    (ha : a+R^d < radix P n) (hc : c+R*R < radix P n)
    (hx : At P n s a x) (hM : Table P n s c M) :
    ∃ z, Exec P X Y tape cell s (10+(10*R+2)) z ∧
      z.reg 2 = address i ∧ Stable s z 21 ∧ z.mem=s.mem ∧
      z.reg 7=(plate M j x i).val := by
  let v := calculate P X Y tape s prepareDot
  let A := a+(address i-(i j).val*R^j.val)
  let C := c+(i j).val*R
  have eq (t : Fin R) : A+t.val*R^j.val=a+address (Function.update i j t) := by
    rw [address_update,address_digit,← Nat.add_assoc]
  have off (t : Fin R) : A+t.val*R^j.val<radix P n := by
    rw [eq]; have := address_lt (Function.update i j t); omega
  have le := Nat.mul_le_mul_right (R^j.val) (Nat.mod_le (address i/R^j.val) R)
  rw [address_digit] at le
  have digit := le.trans (Nat.div_mul_le_self ..)
  have ai := address_lt i
  have di := Nat.div_le_self (address i) (R^j.val)
  have row := Nat.mul_le_mul_right R (show (i j).val+1≤R from (i j).isLt)
  rw [Nat.succ_mul] at row
  have hR := (i j).isLt
  have cc : C+R < radix P n := by unfold C; omega
  have keep (k : ℕ) (hk : k<3 ∨ k=9 ∨ 10<k) : v.reg k=s.reg k := by
    simp only [v,calculate,prepareDot,Prim.eval,Data.write,show k ≠ 3 by omega,
      show k ≠ 4 by omega,show k ≠ 5 by omega,show k ≠ 6 by omega,show k ≠ 7 by omega,
      show k ≠ 8 by omega,show k ≠ 10 by omega,if_false]
  have setup : v.reg 10=R-1 ∧ v.reg 5=A ∧ v.reg 6=C := by
    have part := off (i j)
    have mA : A < radix P n := by omega
    have mC : C < radix P n := by omega
    unfold A at mA
    unfold C at mC
    simp (config := {decide:=true}) only [v,calculate,prepareDot,Prim.eval,Data.write,Op.eval,
      if_false,if_true,ri,rr,re,rc,ra,base.2.1,A,C,
      Nat.mod_eq_of_lt (show address i / R^j.val < radix P n by omega),address_digit,
      Nat.mod_eq_of_lt (show (i j).val < radix P n by omega),
      Nat.mod_eq_of_lt (show (i j).val*R^j.val < radix P n by omega),
      Nat.mod_eq_of_lt (show (i j).val*R < radix P n by omega),
      show address i + radix P n - (i j).val*R^j.val =
        address i - (i j).val*R^j.val + radix P n by omega,
      show R + radix P n - 1 = R-1+radix P n by omega,Nat.add_mod_right,
      Nat.mod_eq_of_lt (show R-1 < radix P n by omega),
      Nat.mod_eq_of_lt (show address i-(i j).val*R^j.val < radix P n by omega),
      Nat.mod_eq_of_lt mA,Nat.mod_eq_of_lt mC,and_self]
  obtain ⟨z,run,⟨mem,k⟩,sum⟩ := dot_correct P X Y (dropTape tape 10) v
    (fun t => x (Function.update i j t)) (M (i j)) (by omega) (by omega)
    (by change 0%radix P n=0; simp) setup.1 base.2.1 (by change 0%radix P n=0; simp)
    setup.2.1 setup.2.2 re off cc
    (fun t => by rw [eq]; exact hx _) (fun t => hM _ _)
  refine ⟨z,.seq (straight_exec P X Y prepareDot tape s) run,
    (k 2 (by decide)).trans ri,?_,mem,sum⟩
  intro l hl
  exact (k l (by omega)).trans (keep l (by omega))

end XYSort.RAM.FM
end

-- Solutions.FastLayer
section
namespace XYSort.RAM.FM
open XYSort.Fast MS Count
variable {n R d a b c : ℕ} (P : Program) (X Y : Fin n → ℝ)
  (tape : ℕ → Fin (radix P n)) (s : Data)
theorem pass_correct (f : Cmd) (cost dst : ℕ)
    (y : Vec R d → ZMod (radix P n))
    (base : Base n s) (reg : 21<dst) (rb : s.reg dst=b) (rl : s.reg 24=R^d)
    (hb : b+R^d < radix P n)
    (compute : ∀ (i : Vec R d) (v : Data) (w : ℕ → Fin (radix P n)),
      v.reg 2=address i → Stable s v 21 → Frame s v b (R^d) →
      ∃ z, Exec P X Y w f v cost z ∧ z.reg 2 = address i ∧ Stable v z 21 ∧
        z.mem=v.mem ∧ z.reg 7=(y i).val) :
    ∃ z, Exec P X Y tape (pass dst f) s ((cost+2+3)*R^d+3) z ∧
      Stable s z 21 ∧ Frame s z b (R^d) ∧ At P n z b y := by
  let I (i : ℕ) (mem : ℕ → ℕ) :=
    (∀ j, j < b+i ∨ b+R^d ≤ j → mem j = s.mem j) ∧
    (∀ l, i ≤ address l → mem (b+address l) = (y l).val)
  have init : I (R^d) s.mem :=
    ⟨fun _ _ => rfl,fun l hl => False.elim ((address_lt l).not_ge hl)⟩
  have step (i : ℕ) (hi : i < R^d) (v : Data) (u : ℕ → Fin (radix P n))
      (vi : v.reg 2 = i) (keep : Stable s v 21) (inv : I (i+1) v.mem) :
      ∃ z, Exec P X Y u (.seq f (straight (send dst))) v (cost+2) z ∧ z.reg 2 = i ∧
        Stable v z 21 ∧ I i z.mem := by
    let l : Vec R d := finFunctionFinEquiv.symm ⟨i,hi⟩
    have al : address l = i := addr_eq hi
    obtain ⟨p,run,pi,stay,mem,out⟩ :=
      compute l v u (vi.trans al.symm) keep (fun j hj => inv.1 j (by omega))
    let z := calculate P X Y (dropTape u cost) p (send dst)
    have write (j : ℕ) : z.mem j =
        if j = b+i then (y l).val else v.mem j := by
      simp (config := {decide := true}) only [z,send,calculate,Prim.eval,Data.store,Data.write,
        Op.eval,if_false,if_true,(stay dst (by omega)).trans ((keep dst (by omega)).trans rb),
        pi,al,Nat.mod_eq_of_lt (show b+i < radix P n by omega),out,mem]
    refine ⟨z,.seq run (straight_exec P X Y (send dst) _ p),pi.trans al,?_,?_,?_⟩
    · intro j hj
      exact (show z.reg j=p.reg j from if_neg (by omega)).trans (stay j hj)
    · intro j hj
      rw [write,if_neg (by omega),inv.1 _ (by omega)]
    · intro m hm
      rw [write]
      split
      · rename_i e
        rw [show m = l from addr_inj (by omega)]
      · exact inv.2 m (by omega)
  obtain ⟨z,run,keep,frame,arr⟩ := exec_descend P X Y tape s 24 (R^d)
    (.seq f (straight (send dst))) (cost+2) I base.2.1 base.2.2 rl (by omega) init step
  exact ⟨z,run,keep,frame,fun l => arr l (Nat.zero_le _)⟩

def layerCost (R d : ℕ) := ((10+(10*R+2)+2+3)*R^d+3)+((2+2+3)*R^d+3)

theorem layer_correct (j : Fin d)
    {x : Vec R d → ZMod (radix P n)} {M : Mat R (ZMod (radix P n))}
    (base : Base n s)
    (ra : s.reg 22=a) (rb : s.reg 23=b) (rl : s.reg 24=R^d)
    (rr : s.reg 25=R) (rc : s.reg 26=c) (re : s.reg 27=R^j.val)
    (ha : a+R^d < radix P n) (hb : b+R^d < radix P n) (hc : c+R*R < radix P n)
    (sep : Apart a (R^d) b (R^d)) (tab : Apart c (R*R) b (R^d))
    (hx : At P n s a x) (hM : Table P n s c M) :
    ∃ z, Exec P X Y tape layer s (layerCost R d) z ∧ Stable s z 21 ∧
      (∀ k, (k<a ∨ a+R^d≤k) → (k<b ∨ b+R^d≤k) → z.mem k=s.mem k) ∧
      At P n z a (plate M j x) := by
  obtain ⟨v, run, stay, fr, out⟩ := pass_correct P X Y tape s cell (10+(10*R+2)) 23
    (plate M j x) base (by decide) rb rl hb
    (fun i v w vi keep fr => cell_correct P X Y w v i j (base_keep base keep) vi
      ((keep 22 (by decide)).trans ra) ((keep 25 (by decide)).trans rr)
      ((keep 26 (by decide)).trans rc) ((keep 27 (by decide)).trans re)
      ha hc (hx.move fr sep) (hM.move fr tab))
  obtain ⟨z, run', stay', fr', out'⟩ := pass_correct P X Y
    (dropTape tape ((10+(10*R+2)+2+3)*R^d+3)) v (straight copy) 2 22
    (plate M j x) (base_keep base stay) (by decide) ((stay 22 (by decide)).trans ra)
    ((stay 24 (by decide)).trans rl) ha (by
      intro i p w vi keep fp
      let q := calculate P X Y w p copy
      refine ⟨q,straight_exec P X Y copy w p,vi,?_,rfl,?_⟩
      · intro k hk
        simp only [q,calculate,copy,Prim.eval,Data.write,show k ≠ 3 by omega,
          show k ≠ 7 by omega,if_false]
      have := address_lt i
      have m := (fp (b+address i) (by unfold Apart at sep; omega)).trans (out i)
      simp (config := {decide:=true}) only [q,calculate,copy,Prim.eval,Data.write,Op.eval,
        if_false,if_true,(keep 23 (by decide)).trans ((stay 23 (by decide)).trans rb),
        vi,Nat.mod_eq_of_lt (show b+address i<radix P n by omega),m,
        Nat.mod_eq_of_lt (plate M j x i).val_lt])
  exact ⟨z,.seq run run',fun i hi => (stay' i hi).trans (stay i hi),
    fun k ka kb => (fr' k ka).trans (fr k kb),out'⟩

end XYSort.RAM.FM
end

-- Solutions.FastTensor
section
namespace XYSort.RAM.FM
open XYSort.Fast MS
variable {n R d a b c : ℕ} (P : Program) (X Y : Fin n → ℝ)
  (tape : ℕ → Fin (radix P n)) (s : Data)
def tensorCost (R d : ℕ) := 3+((layerCost R d+1+3)*d+2)

theorem tensor_correct
    {x : Vec R d → ZMod (radix P n)} {M : Mat R (ZMod (radix P n))}
    (base : Base n s)
    (ra : s.reg 22=a) (rb : s.reg 23=b) (rl : s.reg 24=R^d)
    (rr : s.reg 25=R) (rc : s.reg 26=c) (rd : s.reg 29=d)
    (hr : 0<R) (hd : 0<d) (fit : d<radix P n)
    (ha : a+R^d < radix P n) (hb : b+R^d < radix P n) (hc : c+R*R < radix P n)
    (sep : Apart a (R^d) b (R^d)) (tab : Apart c (R*R) b (R^d))
    (hx : At P n s a x) (hM : Table P n s c M)
    (ta : Apart c (R*R) a (R^d)) :
    ∃ z, Exec P X Y tape tensorCmd s (tensorCost R d) z ∧ Stable s z 29 ∧
      (∀ k, (k<a ∨ a+R^d≤k) → (k<b ∨ b+R^d≤k) → z.mem k=s.mem k) ∧
      At P n z a (tensor M x) := by
  let I (u : ℕ) (v : Data) :=
    (∀ k, k<2 ∨ k=9 ∨ (21<k ∧ k≤26) ∨ 29<k → v.reg k=s.reg k) ∧
    (∀ k, (k<a ∨ a+R^d≤k) → (k<b ∨ b+R^d≤k) → v.mem k=s.mem k) ∧
    v.reg 27=R^u ∧ Table P n v c M ∧ At P n v a (sweep M x u)
  let v := calculate P X Y tape s initTensor
  have init : I 0 v := by
    refine ⟨?_,fun _ _ _ => rfl,?_,hM,hx⟩
    · intro k hk
      simp only [v,calculate,initTensor,Prim.eval,Data.write,show k ≠ 27 by omega,
        show k ≠ 28 by omega,show k ≠ 29 by omega,if_false]
    · exact (Nat.mod_eq_of_lt (show 1<radix P n by omega)).trans (pow_zero R).symm
  have stop : v.reg 29=0+d-1 := by
    change (s.reg 29+radix P n-s.reg 1)%radix P n=_
    rw [rd,base.2.1,show d+radix P n-1=d-1+radix P n by omega,Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega),zero_add]
  have step (i : ℕ) (hi : i<d) (p : Data) (w : ℕ → Fin (radix P n))
      (st : p.reg 28=0+i) (sp : p.reg 29=0+d-1) (unit : p.reg 1=1)
      (inv : I i p) :
      ∃ q, Exec P X Y w tensorBody p (layerCost R d+1) q ∧
        q.reg 28=0+i ∧ q.reg 29=0+d-1 ∧ q.reg 1=1 ∧
        I (i+1) (q.write (radix P n) 28 (0+i+1)) := by
    obtain ⟨keep,frame,re,tbl,arr⟩ := inv
    have bp : Base n p := ⟨(keep 0 (by decide)).trans base.1,unit,
      (keep 9 (by decide)).trans base.2.2⟩
    have pr := (keep 25 (by decide)).trans rr
    obtain ⟨r,run,stay,fr,out⟩ := layer_correct P X Y w p ⟨i,hi⟩ bp
      ((keep 22 (by decide)).trans ra) ((keep 23 (by decide)).trans rb)
      ((keep 24 (by decide)).trans rl) pr ((keep 26 (by decide)).trans rc) re
      ha hb hc sep tab arr tbl
    let q := r.write (radix P n) 27 (r.reg 27*r.reg 25)
    have eq : Exec P X Y (dropTape w (layerCost R d)) (.bin 27 .mul 27 25) r 1 q := .prim _
    refine ⟨q,.seq run eq,(stay 28 (by decide)).trans st,(stay 29 (by decide)).trans sp,
      (stay 1 (by decide)).trans unit,?_,fun k ka kb => (fr k ka kb).trans (frame k ka kb),
      ?_,?_,?_⟩
    · intro k hk
      exact (show (q.write _ 28 _).reg k=q.reg k from if_neg (by omega)).trans
        ((show q.reg k=r.reg k from if_neg (by omega)).trans
          ((stay k (by omega)).trans (keep k hk)))
    · change (r.reg 27*r.reg 25)%radix P n=_
      have le := Nat.pow_le_pow_right hr (show i+1≤d from hi)
      rw [stay 27 (by decide),stay 25 (by decide),pr,re,← pow_succ,Nat.mod_eq_of_lt (by omega)]
    · intro l j
      have row := Nat.mul_le_mul_right R (show l.val+1≤R from l.isLt)
      rw [Nat.succ_mul] at row
      have := j.isLt
      unfold Apart at ta tab
      exact (fr (c+l.val*R+j.val) (by omega) (by omega)).trans (tbl _ _)
    · rw [XYSort.Fast.sweep,dif_pos hi]
      exact out
  obtain ⟨z,run,_,_,_,keep,frame,_,_,arr⟩ := exec_range (cur:=28) (last:=29) (one:=1)
    (base:=0) (m:=d) P X Y (dropTape tape 3) v tensorBody I (layerCost R d+1)
    (by decide) (by decide) (by omega) (by omega) (by change 0%radix P n=0; simp)
    stop base.2.1 init step
  exact ⟨z,.seq (straight_exec P X Y initTensor tape s) run,
    fun k hk => keep k (by omega),frame,arr⟩

end XYSort.RAM.FM
end

-- Solutions.FastPoint
section
namespace XYSort.RAM.FM
open XYSort.Fast MS Count
theorem pointwise_correct {n R d a b : ℕ} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) {x y : Vec R d → ZMod (radix P n)}
    (base : Base n s) (ra : s.reg 22 = a) (rb : s.reg 23 = b) (rl : s.reg 24 = R^d)
    (ha : a+R^d < radix P n) (hb : b+R^d < radix P n) (sep : Apart a (R^d) b (R^d))
    (hx : At P n s a x) (hy : At P n s b y) :
    ∃ t ≤ 20*R^d+3, ∃ z, Exec P X Y tape pointwise s t z ∧ Stable s z 21 ∧
      Frame s z a (R^d) ∧ At P n z a (fun i => x i * y i) := by
  let I (i : ℕ) (mem : ℕ → ℕ) :=
    (∀ j, j < a+i ∨ a+R^d ≤ j → mem j = s.mem j) ∧
    (∀ l, i ≤ address l → mem (a+address l) = (x l * y l).val)
  have init : I (R^d) s.mem :=
    ⟨fun _ _ => rfl,fun l hl => False.elim ((address_lt l).not_ge hl)⟩
  have step (i : ℕ) (hi : i < R^d) (v : Data) (u : ℕ → Fin (radix P n))
      (vi : v.reg 2 = i) (keep : Stable s v 21) (inv : I (i+1) v.mem) :
      ∃ z, Exec P X Y u (straight point) v 6 z ∧ z.reg 2 = i ∧
        Stable v z 21 ∧ I i z.mem := by
    let l : Vec R d := finFunctionFinEquiv.symm ⟨i,hi⟩
    have al : address l = i := addr_eq hi
    have vx := (inv.1 (a+i) (by omega)).trans (by simpa only [al] using hx l :
      s.mem (a+i) = (x l).val)
    have vy := (inv.1 (b+i) (by unfold Apart at sep; omega)).trans (by simpa only [al] using hy l :
      s.mem (b+i) = (y l).val)
    let z := calculate P X Y u v point
    have write (j : ℕ) : z.mem j =
        if j = a+i then (x l * y l).val else v.mem j := by
      simp (config := {decide := true}) only [z,point,calculate,Prim.eval,Data.store,Data.write,
        Op.eval,if_false,if_true,(keep 22 (by decide)).trans ra,(keep 23 (by decide)).trans rb,
        vi,Nat.mod_eq_of_lt (show a+i < radix P n by omega),
        Nat.mod_eq_of_lt (show b+i < radix P n by omega),vx,vy,
        Nat.mod_eq_of_lt (ZMod.val_lt (x l)),Nat.mod_eq_of_lt (ZMod.val_lt (y l)), ZMod.val_mul]
    refine ⟨z,straight_exec P X Y point u v,vi,?_,?_,?_⟩
    · intro j hj
      simp only [z,point,calculate,Prim.eval,Data.store,Data.write,show j ≠ 3 by omega,
        show j ≠ 4 by omega,show j ≠ 5 by omega,show j ≠ 6 by omega,if_false]
    · intro j hj
      rw [write,if_neg (by omega),inv.1 _ (by omega)]
    · intro m hm
      rw [write]
      split
      · rename_i e
        rw [show m = l from addr_inj (by omega)]
      · exact inv.2 m (by omega)
  obtain ⟨z,run,keep,frame,arr⟩ := exec_descend P X Y tape s 24 (R^d)
    (straight point) 6 I base.2.1 base.2.2 rl (by omega) init step
  exact ⟨_,by omega,z,run,keep,frame,fun l => arr l (Nat.zero_le _)⟩

end XYSort.RAM.FM
end

-- Solutions.FastDispatch
section
namespace XYSort.RAM.FM
open XYSort.Fast MS
variable {n R d a b c : ℕ} (P : Program) (X Y : Fin n → ℝ)
  (tape : ℕ → Fin (radix P n)) (s : Data)
theorem dispatch_correct {src mat : ℕ}
    {x : Vec R d → ZMod (radix P n)} {M : Mat R (ZMod (radix P n))}
    (hs : 29<src) (hm : 29<mat)
    (base : Base n s)
    (ra : s.reg src=a) (rb : s.reg 32=b) (rl : s.reg 33=R^d)
    (rr : s.reg 34=R) (rc : s.reg mat=c) (rd : s.reg 35=d)
    (hr : 0<R) (hd : 0<d) (fit : d<radix P n)
    (ha : a+R^d < radix P n) (hb : b+R^d < radix P n) (hc : c+R*R < radix P n)
    (sep : Apart a (R^d) b (R^d)) (tab : Apart c (R*R) b (R^d))
    (hx : At P n s a x) (hM : Table P n s c M)
    (ta : Apart c (R*R) a (R^d)) :
    ∃ z, Exec P X Y tape (dispatch src mat) s (6+tensorCost R d) z ∧ Stable s z 29 ∧
      (∀ k, (k<a ∨ a+R^d≤k) → (k<b ∨ b+R^d≤k) → z.mem k=s.mem k) ∧
      At P n z a (tensor M x) := by
  let p := calculate P X Y tape s (dispatchCode src mat)
  have keep : Stable s p 29 := by
    intro i hi
    simp only [p,calculate,dispatchCode,Prim.eval,Data.write,show i ≠ 22 by omega,
      show i ≠ 23 by omega,show i ≠ 24 by omega,show i ≠ 25 by omega,show i ≠ 26 by omega,
      show i ≠ 29 by omega,if_false]
  have rfit : R≤R^d := Nat.le_self_pow (show d≠0 by omega) R
  have regs : p.reg 22=a ∧ p.reg 23=b ∧ p.reg 24=R^d ∧ p.reg 25=R ∧
      p.reg 26=c ∧ p.reg 29=d := by
    simp (config := {decide := true}) only [p,calculate,dispatchCode,Prim.eval,Data.write,Op.eval,
      if_false,if_true,ra,rb,rl,rr,rd,rc,base.2.2,Nat.add_zero,show mat≠22 by omega,
      show mat≠23 by omega,show mat≠24 by omega,show mat≠25 by omega,
      Nat.mod_eq_of_lt (show a<radix P n by omega),Nat.mod_eq_of_lt (show b<radix P n by omega),
      Nat.mod_eq_of_lt (show R^d<radix P n by omega),Nat.mod_eq_of_lt (show R<radix P n by omega),
      Nat.mod_eq_of_lt (show c<radix P n by omega),Nat.mod_eq_of_lt fit,and_self]
  obtain ⟨pa,pb,pl,pr,pc,pd⟩ := regs
  obtain ⟨z,run,stay,frame,out⟩ := tensor_correct P X Y (dropTape tape 6) p
    (base_keep base keep) pa pb pl pr pc pd hr hd fit ha hb hc sep tab hx hM ta
  exact ⟨z,.seq (straight_exec P X Y (dispatchCode src mat) tape s) run,
    fun i hi => (stay i hi).trans (keep i hi),frame,out⟩

theorem runPoint_correct {x y : Vec R d → ZMod (radix P n)}
    (base : Base n s) (ra : s.reg 30=a) (rb : s.reg 31=b) (rl : s.reg 33=R^d)
    (ha : a+R^d < radix P n) (hb : b+R^d < radix P n) (sep : Apart a (R^d) b (R^d))
    (hx : At P n s a x) (hy : At P n s b y) :
    ∃ t ≤ 20*R^d+6, ∃ z, Exec P X Y tape runPoint s t z ∧ Stable s z 29 ∧
      Frame s z a (R^d) ∧ At P n z a (fun i => x i * y i) := by
  let p := calculate P X Y tape s pointCode
  have keep : Stable s p 29 := by
    intro i hi
    simp only [p,calculate,pointCode,Prim.eval,Data.write,show i ≠ 22 by omega,
      show i ≠ 23 by omega,show i ≠ 24 by omega,if_false]
  have regs : p.reg 22=a ∧ p.reg 23=b ∧ p.reg 24=R^d := by
    simp (config := {decide := true}) only [p,calculate,pointCode,Prim.eval,Data.write,Op.eval,
      if_false,if_true,ra,rb,rl,base.2.2,Nat.add_zero,
      Nat.mod_eq_of_lt (show a<radix P n by omega),Nat.mod_eq_of_lt (show b<radix P n by omega),
      Nat.mod_eq_of_lt (show R^d<radix P n by omega),and_self]
  obtain ⟨t,ht,z,run,stay,frame,out⟩ := pointwise_correct P X Y (dropTape tape 3) p
    (base_keep base keep) regs.1 regs.2.1 regs.2.2 ha hb sep hx hy
  exact ⟨3+t,by omega,z,.seq (straight_exec P X Y pointCode tape s) run,
    fun i hi => (stay i (by omega)).trans (keep i hi),frame,out⟩

end XYSort.RAM.FM
end

-- Solutions.FastKernel
section
namespace XYSort.RAM.FM
open XYSort.Fast MS
variable {n R d a u v w : ℕ} (P : Program) (X Y : Fin n → ℝ)
  (tape : ℕ → Fin (radix P n)) (s : Data)
theorem kernel_cost {q : ℕ} (hr : 0 < R) (hq : q ≤ 20*R^d+6) :
    (6+tensorCost R d)+((6+tensorCost R d)+(q+(6+tensorCost R d))) ≤
      (30*R+200)*(d+1)*R^d := by
  have hn : 1 ≤ R^d := Nat.pow_pos hr
  have hdn := Nat.mul_le_mul_left d hn
  rw [Nat.mul_one,Nat.mul_comm d] at hdn
  rw [tensorCost,layerCost]
  ring_nf
  omega

theorem kernel_correct
    {x y : Vec R d → ZMod (radix P n)}
    {U V W : Mat R (ZMod (radix P n))}
    (base : Base n s)
    (ra : s.reg 30=a) (rb : s.reg 31=a+R^d) (rc : s.reg 32=a+2*R^d)
    (rl : s.reg 33=R^d) (rr : s.reg 34=R) (rd : s.reg 35=d)
    (ru : s.reg 36=u) (rv : s.reg 37=v) (rw : s.reg 38=w)
    (hr : 0<R) (hd : 0<d) (fit : d<radix P n)
    (ha : a+3*R^d < radix P n)
    (hu : u+R*R < radix P n) (hv : v+R*R < radix P n) (hw : w+R*R < radix P n)
    (su : Apart u (R*R) a (3*R^d)) (sv : Apart v (R*R) a (3*R^d))
    (sw : Apart w (R*R) a (3*R^d))
    (hx : At P n s a x) (hy : At P n s (a+R^d) y)
    (tU : Table P n s u U) (tV : Table P n s v V) (tW : Table P n s w W) :
    ∃ t ≤ (30*R+200)*(d+1)*R^d, ∃ z, Exec P X Y tape kernel s t z ∧
      Stable s z 29 ∧ Frame s z a (3*R^d) ∧ At P n z a (op U V W x y) := by
  unfold Apart at su sv sw
  have ha' : a+R^d < radix P n := by omega
  have hb' : (a+R^d)+R^d < radix P n := by omega
  have hc' : (a+2*R^d)+R^d < radix P n := by omega
  obtain ⟨p,r₁,k₁,f₁,o₁⟩ := dispatch_correct P X Y tape s (src:=30) (mat:=36)
    (by decide) (by decide) base ra rc rl rr ru rd hr hd fit ha' hc' hu
    (.inl (by omega)) (by unfold Apart; omega) hx tU (by unfold Apart; omega)
  have s₁ : Frame s p a (3*R^d) := fun i hi => f₁ i (by omega) (by omega)
  have y₁ : At P n p (a+R^d) y := by
    intro i
    have := address_lt i
    exact (f₁ _ (by omega) (by omega)).trans (hy i)
  let w₁ := dropTape tape (6+tensorCost R d)
  obtain ⟨q,r₂,k₂,f₂,o₂⟩ := dispatch_correct P X Y w₁ p (src:=31) (mat:=37)
    (by decide) (by decide) (base_keep base k₁) ((k₁ 31 (by decide)).trans rb)
    ((k₁ 32 (by decide)).trans rc) ((k₁ 33 (by decide)).trans rl) ((k₁ 34 (by decide)).trans rr)
    ((k₁ 37 (by decide)).trans rv) ((k₁ 35 (by decide)).trans rd) hr hd fit hb' hc' hv
    (.inl (by omega)) (by unfold Apart; omega) y₁ (tV.move s₁ sv) (by unfold Apart; omega)
  have s₂ : Frame s q a (3*R^d) :=
    fun i hi => (f₂ i (by omega) (by omega)).trans (s₁ i hi)
  have g₂ : Stable s q 29 := fun i hi => (k₂ i hi).trans (k₁ i hi)
  have x₂ : At P n q a (tensor U x) := by
    intro i
    have := address_lt i
    exact (f₂ _ (by omega) (by omega)).trans (o₁ i)
  let w₂ := dropTape w₁ (6+tensorCost R d)
  obtain ⟨t,ht,r,r₃,k₃,f₃,o₃⟩ := runPoint_correct P X Y w₂ q (base_keep base g₂)
    ((g₂ 30 (by decide)).trans ra) ((g₂ 31 (by decide)).trans rb)
    ((g₂ 33 (by decide)).trans rl) ha' hb' (.inl le_rfl) x₂ o₂
  have s₃ : Frame s r a (3*R^d) :=
    fun i hi => (f₃ i (by omega)).trans (s₂ i hi)
  have g₃ : Stable s r 29 := fun i hi => (k₃ i hi).trans (g₂ i hi)
  obtain ⟨z,r₄,k₄,f₄,o₄⟩ := dispatch_correct P X Y (dropTape w₂ t) r (src:=30) (mat:=38)
    (by decide) (by decide) (base_keep base g₃) ((g₃ 30 (by decide)).trans ra)
    ((g₃ 32 (by decide)).trans rc) ((g₃ 33 (by decide)).trans rl) ((g₃ 34 (by decide)).trans rr)
    ((g₃ 38 (by decide)).trans rw) ((g₃ 35 (by decide)).trans rd) hr hd fit ha' hc' hw
    (.inl (by omega)) (by unfold Apart; omega) o₃ (tW.move s₃ sw) (by unfold Apart; omega)
  exact ⟨_,kernel_cost hr ht,z,.seq r₁ (.seq r₂ (.seq r₃ r₄)),
    fun i hi => (k₄ i hi).trans (g₃ i hi),
    fun i hi => (f₄ i (by omega) (by omega)).trans (s₃ i hi),o₄⟩

end XYSort.RAM.FM
end

-- Solutions.FastInstall
section
namespace XYSort.RAM.FM
open XYSort.Fast MS
variable {n R a : ℕ}
private theorem signed_word {r : ℕ} [NeZero r] (x : ℤ) :
    (x.toNat%r+r-(-x).toNat%r)%r = (x : ZMod r).val := by
  have hr : (-x).toNat%r ≤ x.toNat%r+r :=
    (Nat.mod_lt _ (NeZero.pos r)).le.trans (Nat.le_add_left _ _)
  rw [← ZMod.val_natCast,Nat.cast_sub hr,Nat.cast_add,ZMod.natCast_mod,ZMod.natCast_mod,
    ZMod.natCast_self,add_zero]
  have e : (x.toNat:ℤ) - ((-x).toNat:ℤ) = x := by omega
  exact congrArg ZMod.val (by simpa only [Int.cast_sub,Int.cast_natCast] using congrArg (fun z : ℤ => (z : ZMod r)) e)

private theorem matrix_off (i j : Fin R) :
    i.val*R+j.val < R*R := by
  have le := Nat.mul_le_mul_right R (show i.val+1≤R from i.isLt)
  rw [Nat.succ_mul] at le
  omega

private theorem matrix_inj {i j k l : Fin R}
    (h : a+i.val*R+j.val = a+(k.val*R+l.val)) : (i,j)=(k,l) := by
  have e : i.val=k.val := by
    rcases lt_trichotomy i.val k.val with lt|eq|gt
    · have le := Nat.mul_le_mul_right R (show i.val+1≤k.val from lt)
      rw [Nat.succ_mul] at le
      omega
    · exact eq
    · have le := Nat.mul_le_mul_right R (show k.val+1 ≤ i.val from gt)
      rw [Nat.succ_mul] at le
      omega
  rw [e] at h
  exact Prod.ext (Fin.ext e) (Fin.ext (by change j.val=l.val; omega))

private theorem installList_correct (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) (M : Mat R ℤ) (is : List (Fin R × Fin R))
    (ra : s.reg 22=a) (ha : a+R*R < radix P n) :
    ∃ z, Exec P X Y tape (installList M is) s (6*is.length) z ∧ Stable s z 21 ∧
      Frame s z a (R*R) ∧ ∀ i j : Fin R, z.mem (a+i.val*R+j.val) =
        if (i,j)∈is then (M i j : ZMod (radix P n)).val else s.mem (a+i.val*R+j.val) := by
  induction is with
  | nil =>
    rw [installList,List.length_nil,mul_zero]
    exact ⟨s,.skip,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => if_neg (by simp) |>.symm⟩
  | cons p is ih =>
    obtain ⟨k,l⟩ := p
    obtain ⟨w,ew,sw,fw,tw⟩ := ih
    let z := calculate P X Y (dropTape tape (6*is.length)) w
      (installOps (k.val*R+l.val) (M k l))
    have ez : Exec P X Y (dropTape tape (6*is.length))
        (straight (installOps (k.val*R+l.val) (M k l))) w 6 z :=
      straight_exec P X Y _ _ _
    have off := matrix_off k l
    have w22 := (sw 22 (by decide)).trans ra
    have writes (m : ℕ) : z.mem m = if m=a+(k.val*R+l.val) then
        (M k l : ZMod (radix P n)).val else w.mem m := by
      simp (config := {decide := true}) only [z,installOps,calculate,Prim.eval,Data.store,
        Data.write,Op.eval,if_true,if_false,w22,
        Nat.mod_eq_of_lt (show k.val*R+l.val<radix P n by omega),
        Nat.mod_eq_of_lt (show a+(k.val*R+l.val)<radix P n by omega),signed_word]
    rw [List.length_cons,Nat.mul_succ,installList]
    refine ⟨z,.seq ew ez,?_,?_,?_⟩
    · intro m hm
      simp only [z,installOps,calculate,Prim.eval,Data.write,Data.store,if_false,
        show m≠2 by omega,show m≠3 by omega,sw m hm]
    · intro m hm
      rw [writes,if_neg (by omega),fw _ hm]
    · intro i j
      simp only [writes,List.mem_cons]
      by_cases e : (i,j)=(k,l)
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
        rw [if_pos (by omega),if_pos (Or.inl rfl)]
      · simp only [if_neg (fun eq => e (matrix_inj eq)),or_iff_right e,tw]

theorem install_correct (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) (M : Mat R ℤ) (_base : Base n s)
    (ra : s.reg 22=a) (ha : a+R*R < radix P n) :
    ∃ t ≤ 10*R*R+1, ∃ z, Exec P X Y tape (install M) s t z ∧ Stable s z 21 ∧
      Frame s z a (R*R) ∧ Table P n z a (fun i j => (M i j : ZMod (radix P n))) := by
  obtain ⟨z,ez,sz,fz,tz⟩ := installList_correct P X Y tape s M Finset.univ.toList ra ha
  refine ⟨_,?_,z,ez,sz,fz,?_⟩
  · simp only [Finset.length_toList, Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
      Nat.mul_assoc]
    omega
  · intro i j
    simpa using tz i j

end XYSort.RAM.FM
end

-- Solutions.FastExponent
section
namespace XYSort.RAM.FM
open XYSort.Fast MS Finset
variable {n K d : ℕ}
private def digit (K x j : ℕ) := x/(2*K)^j%(2*K)

private def digPrefix (K x h : ℕ) := ∑ j ∈ range h, digit K x j * K^j

private def flag (K x : ℕ) : ℕ → ℕ
  | 0 => 1
  | h+1 => if K ≤ digit K x h then 0 else flag K x h

private theorem flag_eq (K x h : ℕ) :
    flag K x h = if ∀ j : Fin h, digit K x j.val < K then 1 else 0 := by
  induction h with
  | zero => simp [flag]
  | succ h ih =>
    have iff : (∀ j : Fin (h+1), digit K x j.val < K) ↔
        (∀ j : Fin h, digit K x j.val < K) ∧ digit K x h < K := by
      constructor
      · intro H
        exact ⟨fun j => H j.castSucc,H (Fin.last h)⟩
      rintro ⟨g,w⟩ j
      by_cases e : j.val=h
      · rw [e]; exact w
      · exact g ⟨j.val,by omega⟩
    simp only [flag,ih,iff]
    split_ifs <;> grind

private theorem flag_full (i : Vec (2*K) d) :
    flag K (address i) d = (if Fits K i then 1 else 0) := by
  rw [flag_eq]
  simp only [digit,address_digit,Fits]

private theorem prefix_full (i : Vec (2*K) d) :
    digPrefix K (address i) d = exponent K i := by
  rw [digPrefix,← Fin.sum_univ_eq_sum_range (fun j => digit K (address i) j*K^j)]
  simp only [digit,address_digit,exponent]

private theorem prefix_next (K x j : ℕ) :
    digPrefix K x (j+1) = digPrefix K x j + digit K x j*K^j := sum_range_succ _ _

private theorem prefix_lt (x h : ℕ) (hk : 2≤K) :
    digPrefix K x h < (2*K)^h := by
  induction h with
  | zero => simp [digPrefix]
  | succ j ih =>
    have dg : digit K x j < 2*K := Nat.mod_lt _ (by omega)
    have le := Nat.mul_le_mul_right ((2*K)^j) dg
    rw [Nat.succ_mul, Nat.mul_comm (2*K) (_^_)] at le
    have sub := Nat.mul_le_mul_left (digit K x j) (Nat.pow_le_pow_left (show K≤2*K by omega) j)
    rw [prefix_next,pow_succ]
    omega

theorem axis_room {R : ℕ} (hk : 2≤K) (space : 4*((2*K)^d)^3+2<R) :
    (2*K)^d+1<R ∧ d+1<R ∧ 1<R := by
  have le : (2*K)^d ≤ ((2*K)^d)^3 := Nat.le_self_pow (by decide) _
  have lt : d < (2*K)^d := Nat.lt_two_pow_self.trans_le
    (Nat.pow_le_pow_left (by omega) _)
  omega

theorem exponent_correct (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) (i : Vec (2*K) d)
    (hk : 2≤K) (space : 4*((2*K)^d)^3+2<radix P n)
    (base : Base n s) (ri : s.reg 20=address i)
    (r25 : s.reg 25=2*K) (r26 : s.reg 26=K) (r27 : s.reg 27=d) :
    ∃ u ≤ 30*(d+1), ∃ z, Exec P X Y tape exponentCmd s u z ∧ z.mem=s.mem ∧ Stable s z 19 ∧
      z.reg 2=exponent K i ∧ z.reg 3=(if Fits K i then 1 else 0) := by
  obtain ⟨size,hd,one⟩ := axis_room hk space
  let x := address i
  have addr : x < radix P n := (address_lt i).trans (by omega)
  let I := fun (j : ℕ) (w : Data) =>
    w.mem=s.mem ∧ Stable s w 19 ∧ w.reg 2=digPrefix K x j ∧
    w.reg 3=flag K x j ∧ w.reg 5=K^j ∧ w.reg 6=(2*K)^j
  let y := calculate P X Y tape s expInit
  have ey : Exec P X Y tape (straight expInit) s 5 y := straight_exec P X Y expInit tape s
  have sy (l : ℕ) (hl : l<2 ∨ 6<l) : y.reg l = s.reg l := by
    simp only [y,expInit,calculate,Prim.eval,Data.write,if_false,
      show l≠2 by omega,show l≠3 by omega,show l≠4 by omega,show l≠5 by omega,show l≠6 by omega]
  have start : I 0 y := by
    refine ⟨rfl,fun j hj => sy j (by omega),?_,?_,?_,?_⟩ <;>
      simp (config := {decide := true}) [y,expInit,calculate,Prim.eval,Data.write,digPrefix,flag,
        Nat.mod_eq_of_lt one]
  have step (j : ℕ) (hj : j<d) (w : Data) (τ : ℕ → Fin (radix P n))
      (cur : w.reg 4=1+j) (stop : w.reg 27=1+d-1) (unit : w.reg 1=1) (inv : I j w) :
      ∃ b, Exec P X Y τ expStep w 8 b ∧ b.reg 4=1+j ∧ b.reg 27=1+d-1 ∧ b.reg 1=1 ∧
        I (j+1) (b.write (radix P n) 4 (1+j+1)) := by
    obtain ⟨mw,sw,w2,w3,w5,w6⟩ := inv
    let v := calculate P X Y τ w expOps
    have ev : Exec P X Y τ (straight expOps) w 6 v := straight_exec P X Y expOps τ w
    have sv (l : ℕ) (hl : l<2 ∨ l=3 ∨ l=4 ∨ 8<l) : v.reg l=w.reg l := by
      simp only [v,expOps,calculate,Prim.eval,Data.write,if_false,show l≠2 by omega,
        show l≠5 by omega,show l≠6 by omega,show l≠7 by omega,show l≠8 by omega]
    have quot : x/(2*K)^j < radix P n := (Nat.div_le_self _ _).trans_lt addr
    have dg : digit K x j < radix P n := (Nat.mod_le _ _).trans_lt quot
    have bp : (2*K)^(j+1)<radix P n :=
      (Nat.pow_le_pow_right (by omega) hj).trans_lt (by omega)
    have kp : K^(j+1)<radix P n :=
      (Nat.pow_le_pow_left (show K≤2*K by omega) _).trans_lt bp
    have ph := (prefix_lt x (j+1) hk).trans bp
    have high : digPrefix K x j + digit K x j*K^j <radix P n := (prefix_next K x j) ▸ ph
    have mul : digit K x j*K^j<radix P n := by omega
    have vals : v.reg 2=digPrefix K x (j+1) ∧ v.reg 5=K^(j+1) ∧ v.reg 6=(2*K)^(j+1) ∧
        v.reg 7=digit K x j := by
      have h20 : w.reg 20=x := (sw 20 (by decide)).trans ri
      have h25 := (sw 25 (by decide)).trans r25
      have h26 := (sw 26 (by decide)).trans r26
      rw [pow_succ] at bp kp
      unfold digit at dg high mul
      simp (config := {decide := true}) only [v,expOps,calculate,Prim.eval,Data.write,Op.eval,
        if_false,if_true,w2,w5,w6,h20,h25,h26,Nat.mod_eq_of_lt quot,Nat.mod_eq_of_lt dg,
        Nat.mod_eq_of_lt mul,Nat.mod_eq_of_lt high,Nat.mod_eq_of_lt bp,Nat.mod_eq_of_lt kp,
        prefix_next,digit,pow_succ,and_self]
    have v26 := (sv 26 (by decide)).trans ((sw 26 (by decide)).trans r26)
    have choose : ∃ b, Exec P X Y (dropTape τ 6) expFlag v 2 b ∧ b.mem=v.mem ∧
        (∀ l, l≠3 → b.reg l=v.reg l) ∧ b.reg 3=flag K x (j+1) := by
      rw [flag]
      split
      next yes =>
        have le : v.reg 26≤v.reg 7 := by rw [v26,vals.2.2.2]; exact yes
        refine ⟨_,.ifTrue le (.prim _),rfl,fun _ h => if_neg h,Nat.zero_mod _⟩
      next no =>
        have gt : ¬ v.reg 26≤v.reg 7 := by rw [v26,vals.2.2.2]; exact no
        exact ⟨v,.ifFalse gt .skip,rfl,fun _ _ => rfl,(sv _ (by decide)).trans w3⟩
    obtain ⟨b,eb,mb,sb,b3⟩ := choose
    refine ⟨b,.seq ev eb,?_,?_,?_,mb.trans mw,?_,?_,?_,?_,?_⟩
    · rw [sb _ (by decide),sv _ (by decide),cur]
    · rw [sb _ (by decide),sv _ (by decide),stop]
    · rw [sb _ (by decide),sv _ (by decide),unit]
    · intro l hl
      exact (show (b.write (radix P n) 4 (1+j+1)).reg l=b.reg l from if_neg (by omega)).trans
        ((sb l (by omega)).trans ((sv l (by omega)).trans (sw l hl)))
    · exact (sb _ (by decide)).trans vals.1
    · exact b3
    · exact (sb _ (by decide)).trans vals.2.1
    · exact (sb _ (by decide)).trans vals.2.2.1
  obtain ⟨z,ez,_,_,_,mz,sz,z2,z3,_⟩ := exec_range (base:=1) (m:=d) (cur:=4) (last:=27) (one:=1)
    P X Y (dropTape tape 5) y expStep I 8 (by decide) (by decide)
    (by omega) (by omega) (Nat.mod_eq_of_lt one) ((sy 27 (by decide)).trans (by omega))
    ((sy 1 (by decide)).trans base.2.1) start step
  exact ⟨_,by omega,z,.seq ey ez,mz,sz,z2.trans (prefix_full i),z3.trans (flag_full i)⟩

end XYSort.RAM.FM
end

-- Solutions.FastPad
section
namespace XYSort.RAM.FM
open XYSort.Fast MS
variable {n K d : ℕ}
theorem fits_exponent_lt {i : Vec (2*K) d} (h : Fits K i) :
    exponent K i < K^d := by
  let j : Vec K d := fun l => ⟨(i l).val,h l⟩
  have e : address j=exponent K i := by
    unfold address
    rw [finFunctionFinEquiv_apply]
    rfl
  exact e ▸ address_lt j

private theorem padRead_correct (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) (a x : ℕ) (i : Vec (2*K) d)
    (af : a+K^d<radix P n)
    (r2 : s.reg 2=exponent K i) (r3 : s.reg 3=(if Fits K i then 1 else 0))
    (r9 : s.reg 9=0) (ra : s.reg 22=a)
    (src : ∀ j<K^d, s.mem (a+j)=x/2^j%2) :
    ∃ u ≤ 4, ∃ z, Exec P X Y tape padRead s u z ∧ z.mem=s.mem ∧ Stable s z 19 ∧
      z.reg 2 = ((source K x i : ZMod (radix P n))).val := by
  by_cases h : Fits K i
  · have gt : ¬s.reg 3≤s.reg 9 := by rw [r3,if_pos h,r9]; decide
    let z := calculate P X Y (dropTape tape 1) s padLoad
    have ex : Exec P X Y (dropTape tape 1) (straight padLoad) s 2 z :=
      straight_exec P X Y padLoad _ _
    refine ⟨4,le_rfl,z,.ifFalse gt ex,rfl,?_,?_⟩
    · intro l hl
      simp only [z,padLoad,calculate,Prim.eval,Data.write,if_false,show l≠2 by omega]
    have bound := fits_exponent_lt h
    simp (config := {decide := true}) only [z,padLoad,calculate,Prim.eval,Data.write,Op.eval,
      if_true,r2,ra,Nat.mod_eq_of_lt (show a+exponent K i < radix P n by omega),
      src _ bound,source,if_pos h,ZMod.val_natCast]
  · have le : s.reg 3≤s.reg 9 := by rw [r3,if_neg h,r9]
    refine ⟨2,by decide,_,.ifTrue le (.prim _),rfl,fun l hl => if_neg (by omega),?_⟩
    change 0 % radix P n = _
    simp [source,h]

set_option maxHeartbeats 800000 in
theorem pad_correct (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) (a b x : ℕ)
    (hk : 2≤K) (space : 4*((2*K)^d)^3+2<radix P n)
    (af : a+K^d<radix P n) (bf : b+(2*K)^d<radix P n)
    (sep : Apart a (K^d) b ((2*K)^d)) (base : Base n s)
    (ra : s.reg 22=a) (rb : s.reg 23=b) (r24 : s.reg 24=(2*K)^d)
    (r25 : s.reg 25=2*K) (r26 : s.reg 26=K) (r27 : s.reg 27=d)
    (src : ∀ j<K^d, s.mem (a+j)=x/2^j%2) :
    ∃ u ≤ 60*(d+1)*((2*K)^d), ∃ z, Exec P X Y tape padCmd s u z ∧ Stable s z 29 ∧
      Frame s z b ((2*K)^d) ∧
      At P n z b (fun i : Vec (2*K) d => (source K x i : ZMod (radix P n))) := by
  have pos : 0 < (2*K)^d := by positivity
  let I := fun (j : ℕ) (w : Data) =>
    Stable s w 21 ∧ Frame s w b ((2*K)^d) ∧
    ∀ i : Vec (2*K) d, address i < j →
      w.mem (b+address i) = ((source K x i : ZMod (radix P n))).val
  let y := calculate P X Y tape s padInit
  have ey : Exec P X Y tape (straight padInit) s 2 y := straight_exec P X Y padInit tape s
  have sy : Stable s y 21 := by
    intro l hl
    simp only [y,padInit,calculate,Prim.eval,Data.write,if_false,show l≠20 by omega,
      show l≠21 by omega]
  have y20 : y.reg 20=0 := by simp [y,padInit,calculate,Prim.eval,Data.write]
  have y21 : y.reg 21=0+(2*K)^d-1 := by
    simp (config := {decide := true}) only [y,padInit,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,r24,base.2.1,show (2*K)^d+radix P n-1 = (2*K)^d-1+radix P n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (show (2*K)^d-1<radix P n by omega),zero_add]
  have start : I 0 y := ⟨sy,fun _ _ => rfl,fun _ h => absurd h (Nat.not_lt_zero _)⟩
  have step (j : ℕ) (hj : j<(2*K)^d) (w : Data) (τ : ℕ → Fin (radix P n))
      (cur : w.reg 20=0+j) (stop : w.reg 21=0+(2*K)^d-1) (unit : w.reg 1=1)
      (inv : I j w) :
      ∃ t z, Exec P X Y τ padStep w t z ∧ 0≤t ∧ t≤30*(d+1)+6 ∧
        z.reg 20=0+j ∧ z.reg 21=0+(2*K)^d-1 ∧ z.reg 1=1 ∧
        I (j+1) (z.write (radix P n) 20 (0+j+1)) := by
    obtain ⟨sw,mw,atw⟩ := inv
    let i : Vec (2*K) d := finFunctionFinEquiv.symm (⟨j,hj⟩ : Fin ((2*K)^d))
    have hi : address i=j := addr_eq hj
    obtain ⟨u,hu,v,ev,mv,sv,v2,v3⟩ := exponent_correct P X Y τ w i hk space
      (base_keep base sw) (cur.trans (by omega)) ((sw _ (by decide)).trans r25)
      ((sw _ (by decide)).trans r26) ((sw _ (by decide)).trans r27)
    have srcv (l : ℕ) (hl : l<K^d) : v.mem (a+l)=x/2^l%2 := by
      unfold Apart at sep
      rw [mv,mw _ (by omega),src _ hl]
    obtain ⟨p,hp,r,er,mr,sr,r2⟩ := padRead_correct P X Y (dropTape τ u) v a x i af v2 v3
      (base_keep (base_keep base sw) sv).2.2
      ((sv _ (by decide)).trans ((sw _ (by decide)).trans ra)) srcv
    have rwreg : Stable w r 19 := fun l h => (sr _ h).trans (sv _ h)
    let z := calculate P X Y (dropTape τ (u+p)) r padWrite
    have ez : Exec P X Y (dropTape τ (u+p)) (straight padWrite) r 2 z :=
      straight_exec P X Y padWrite _ _
    have sz : Stable w z 19 := by
      intro l hl
      simp only [z,padWrite,calculate,Prim.eval,Data.write,Data.store,if_false,show l≠4 by omega,
        rwreg l hl]
    have r23 := (rwreg 23 (by decide)).trans ((sw _ (by decide)).trans rb)
    have r20 : r.reg 20=j := (rwreg _ (by decide)).trans (cur.trans (zero_add _))
    have writes (l : ℕ) : z.mem l =
        if l=b+j then ((source K x i : ZMod (radix P n))).val else w.mem l := by
      simp (config := {decide := true}) only [z,padWrite,calculate,Prim.eval,Data.write,Data.store,
        Op.eval,if_true,if_false,r20,r23,r2,Nat.mod_eq_of_lt (show b+j<radix P n by omega),mr,mv]
    refine ⟨u+p+2,z,.seq (.seq ev er) ez,Nat.zero_le _,by omega,
      (sz _ (by decide)).trans cur,(sz _ (by decide)).trans stop,
      (sz _ (by decide)).trans unit,?_,?_,?_⟩
    · intro l hl
      exact (show (z.write (radix P n) 20 (0+j+1)).reg l=z.reg l from if_neg (by omega)).trans
        ((sz _ (by omega)).trans (sw _ hl))
    · intro l hl
      change z.mem l = _
      rw [writes,if_neg (by omega),mw _ hl]
    · intro k h
      change z.mem (b+address k) = _
      rw [writes]
      split
      next e => rw [addr_inj (show address i=address k by omega)]
      next e => exact atw _ (by omega)
  obtain ⟨t,z,ez,_,bound,_,_,_,sz,mz,atz⟩ := exec_range_bounds
    (base:=0) (m:=(2*K)^d) (cur:=20) (last:=21) (one:=1)
    P X Y (dropTape tape 2) y padStep I (fun _ => 0) (fun _ => 30*(d+1)+6)
    (by decide) (by decide) (by omega) (by omega) y20 y21
    ((sy _ (by decide)).trans base.2.1) start step
  refine ⟨2+t,?_,z,.seq ey ez,fun l h => sz l (by omega),mz,fun i => atz i (address_lt i)⟩
  rw [rangeCost_const] at bound
  have le := Nat.mul_le_mul_right ((2*K)^d)
    (show 30*(d+1)+6+3+4≤60*(d+1) by omega)
  rw [Nat.add_mul] at le
  omega

end XYSort.RAM.FM
end

-- Solutions.FastBuckets
section
namespace XYSort.Fast
open Finset
def bucket (K d x y i r : ℕ) :=
  ∑ j : Vec (2*K) d, if address j < i ∧ exponent K j = r then coeff K x y j else 0

theorem bucket_zero (K d x y r : ℕ) : bucket K d x y 0 r = 0 := by simp [bucket]

theorem bucket_le (K d x y i r : ℕ) : bucket K d x y i r ≤ ((2*K)^d)^3 := by
  unfold bucket
  refine (sum_le_sum (s := univ) (g := fun _ : Vec (2*K) d => ((2*K)^d)^2)
    (fun j _ => ?_)).trans ?_
  · split
    · exact coeff_bound K x y j
    · exact Nat.zero_le _
  · simp [Vec,show ∀ t : ℕ, t^3 = t*t^2 from fun t => by ring]

theorem bucket_succ {K d : ℕ} (x y r : ℕ) (j : Vec (2*K) d) :
    bucket K d x y (address j+1) r = bucket K d x y (address j) r +
      (if exponent K j = r then coeff K x y j else 0) := by
  let w (l : Vec (2*K) d) := if l = j then
      (if exponent K j = r then coeff K x y j else 0) else 0
  have hw : ∑ l, w l = (if exponent K j = r then coeff K x y j else 0) := by simp [w]
  unfold bucket
  conv_rhs => rw [← hw,← sum_add_distrib]
  apply sum_congr rfl
  intro l _
  by_cases he : l=j
  · simp [w,he]
  · have hn : address l ≠ address j := fun h => he (RAM.FM.addr_inj h)
    simp only [w,if_neg he,add_zero,show address l < address j+1 ↔ address l < address j by omega]

theorem bucket_sum {K d x y : ℕ} (hx : x < 2^(K^d)) (hy : y < 2^(K^d)) :
    ∑ r ∈ range (2*K^d), bucket K d x y ((2*K)^d) r * 2^r = x*y := by
  have hp : x*y < 2^(2*K^d) := by
    rw [two_mul,pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt hx hy
  conv_rhs => rw [← coeff_sum K d x y hx hy]
  simp only [bucket,sum_mul,address_lt,true_and,ite_mul,zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  simp only [sum_ite_eq,mem_range]
  split
  · rfl
  · rename_i h
    by_cases e : coeff K x y j = 0
    · rw [e,zero_mul]
    · have hb : coeff K x y j * 2^exponent K j ≤ x*y := by
        rw [← coeff_sum K d x y hx hy]
        exact single_le_sum (f := fun j : Vec (2*K) d => coeff K x y j * 2^exponent K j)
          (fun _ _ => Nat.zero_le _) (mem_univ _)
      have hm : 2^(2*K^d) ≤ 2^exponent K j :=
        Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt h)
      have hh : 2^exponent K j ≤ coeff K x y j * 2^exponent K j :=
        Nat.le_mul_of_pos_left _ (by omega)
      omega

def tailValue (f : ℕ → ℕ) (m i : ℕ) :=
  ∑ k ∈ range (m-i), f (i+k) * 2^k

theorem tailValue_succ (f : ℕ → ℕ) {m i : ℕ} (hi : i < m) :
    tailValue f m i = f i + tailValue f m (i+1) * 2 := by
  unfold tailValue
  rw [show m-i=m-(i+1)+1 by omega,sum_range_succ',add_comm,sum_mul]
  simp only [add_zero,pow_zero,mul_one,pow_succ,← mul_assoc]
  congr 1
  apply sum_congr rfl
  intro k _
  rw [show i+(k+1) = i+1+k by omega]

theorem tailValue_step {f : ℕ → ℕ} {m i c v : ℕ} (hi : i<m)
    (h : v / 2^i = c + tailValue f m i) :
    (c + f i) % 2 = v / 2^i % 2 ∧ v / 2^(i+1) = (c + f i) / 2 + tailValue f m (i+1) := by
  rw [tailValue_succ f hi,← add_assoc] at h
  rw [pow_succ,← Nat.div_div_eq_div_mul,h]
  omega

end XYSort.Fast
end

-- Solutions.FastScatter
section
namespace XYSort.RAM.FM
open XYSort.Fast MS
private theorem scatterOne_ok {n K d a b x y : ℕ} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) (j : Vec (2*K) d)
    (space : 4*((2*K)^d)^3+2 < radix P n)
    (re : s.reg 2 = exponent K j) (ri : s.reg 20 = address j)
    (ra : s.reg 22 = a) (rb : s.reg 23 = b)
    (r28 : s.reg 28 = scale K ^ d) (r29 : s.reg 29 = 2*K^d)
    (ha : a+(2*K)^d < radix P n) (hb : b+2*K^d < radix P n)
    (val : s.mem (a+address j) < radix P n)
    (read : s.mem (a+address j) / scale K ^ d = coeff K x y j)
    (tab : ∀ r < 2*K^d, s.mem (b+r) = Fast.bucket K d x y (address j) r) :
    ∃ u ≤ 9, ∃ z, Exec P X Y tape scatterOne s u z ∧ Stable s z 19 ∧ Frame s z b (2*K^d) ∧
      ∀ r < 2*K^d, z.mem (b+r) = Fast.bucket K d x y (address j+1) r := by
  by_cases hl : 2*K^d ≤ exponent K j
  · refine ⟨1,by decide,s,.ifTrue (by omega) .skip,fun _ _ => rfl,fun _ _ => rfl,?_⟩
    intro r hr
    rw [bucket_succ,if_neg (by omega),add_zero,tab r hr]
  · let z := calculate P X Y (dropTape tape 1) s addHere
    have fit : a+address j < radix P n := by have := address_lt j; omega
    have fit' : b+exponent K j < radix P n := by omega
    have ht := tab (exponent K j) (by omega)
    have hlim := bucket_le K d x y (address j+1) (exponent K j)
    rw [bucket_succ,if_pos rfl] at hlim
    have hprev : s.mem (b+exponent K j) < radix P n := by omega
    have hc : coeff K x y j < radix P n := by omega
    have hs : s.mem (b+exponent K j) + coeff K x y j < radix P n := by omega
    have update (i : ℕ) : z.mem i = if i=b+exponent K j then
        s.mem (b+exponent K j) + coeff K x y j else s.mem i := by
      simp (config := {decide := true}) only [z,addHere,calculate,Prim.eval,Data.store,Data.write,
        Op.eval,if_false,if_true,ra,rb,re,ri,r28,Nat.mod_eq_of_lt fit,Nat.mod_eq_of_lt val,
        read,Nat.mod_eq_of_lt hc,Nat.mod_eq_of_lt fit',Nat.mod_eq_of_lt hprev,Nat.mod_eq_of_lt hs]
    refine ⟨9,le_rfl,z,.ifFalse (by omega) (straight_exec P X Y addHere (dropTape tape 1) s),?_,?_,?_⟩
    · intro k hk
      simp only [z,addHere,calculate,Prim.eval,Data.store,Data.write,show k ≠ 3 by omega,
        show k ≠ 4 by omega,show k ≠ 5 by omega,if_false]
    · intro i hi
      rw [update,if_neg (by omega)]
    · intro r hr
      rw [update,bucket_succ]
      by_cases e : exponent K j = r
      · subst r
        rw [if_pos rfl,if_pos rfl,ht]
      · rw [if_neg e,if_neg (by omega),add_zero,tab r hr]

theorem scatter_correct {n K d a b x y : ℕ} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) {v : Vec (2*K) d → ZMod (radix P n)}
    (hk : 2≤K) (space : 4*((2*K)^d)^3+2<radix P n) (base : Base n s)
    (ra : s.reg 22 = a) (rb : s.reg 23 = b) (rl : s.reg 24 = (2*K)^d)
    (r25 : s.reg 25=2*K) (r26 : s.reg 26=K) (r27 : s.reg 27=d)
    (r28 : s.reg 28=scale K ^ d) (r29 : s.reg 29=2*K^d)
    (ha : a+(2*K)^d < radix P n) (hb : b+2*K^d < radix P n)
    (sep : Apart a ((2*K)^d) b (2*K^d)) (hv : At P n s a v)
    (hc : ∀ j, (v j).val / scale K ^ d = coeff K x y j)
    (empty : ∀ r < 2*K^d, s.mem (b+r) = 0) :
    ∃ t ≤ (30*(d+1)+12)*(2*K)^d + 4, ∃ z, Exec P X Y tape scatter s t z ∧
      Stable s z 21 ∧ Frame s z b (2*K^d) ∧
      ∀ r < 2*K^d, z.mem (b+r) = Fast.bucket K d x y ((2*K)^d) r := by
  let p := calculate P X Y tape s initScatter
  have first : Exec P X Y tape (straight initScatter) s 2 p := straight_exec P X Y _ _ _
  have stable : Stable s p 21 := by
    intro j hj
    simp only [p,initScatter,calculate,Prim.eval,Data.write,show j ≠ 20 by omega,
      show j ≠ 21 by omega,if_false]
  have hpos : 0 < (2*K)^d := Nat.pow_pos (by omega)
  have dec : ((2*K)^d+radix P n-1) % radix P n = (2*K)^d-1 := by
    rw [show (2*K)^d+radix P n-1 = radix P n+((2*K)^d-1) by omega,Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega)]
  have pp : p.reg 20=0 ∧ p.reg 21=(2*K)^d-1 := by
    simp (config := {decide := true}) only [p,initScatter,calculate,Prim.eval,Data.write,Op.eval,
      if_false,if_true,base.2.1,base.2.2,rl,add_zero,dec,Nat.zero_mod,and_self]
  let I (i : ℕ) (q : Data) := Stable s q 21 ∧ Frame s q b (2*K^d) ∧
    ∀ r < 2*K^d, q.mem (b+r) = Fast.bucket K d x y i r
  have init : I 0 p := by
    refine ⟨stable,fun _ _ => rfl,?_⟩
    intro r hr
    rw [bucket_zero]
    exact empty r hr
  have next (i : ℕ) (hi : i<(2*K)^d) (q : Data) (w : ℕ → Fin (radix P n))
      (q20 : q.reg 20=0+i) (q21 : q.reg 21=0+(2*K)^d-1) (q1 : q.reg 1=1) (inv : I i q) :
      ∃ t z, Exec P X Y w scatterBody q t z ∧ 0 ≤ t ∧ t ≤ 30*(d+1)+9 ∧
        z.reg 20=0+i ∧ z.reg 21=0+(2*K)^d-1 ∧ z.reg 1=1 ∧
        I (i+1) (z.write (radix P n) 20 (0+i+1)) := by
    obtain ⟨keep,frame,tab⟩ := inv
    let j : Vec (2*K) d := finFunctionFinEquiv.symm ⟨i,hi⟩
    have aj : address j=i := addr_eq hi
    obtain ⟨t,ht,w',ex,mem,km,re,_⟩ :=
      exponent_correct P X Y w q j hk space (base_keep base keep) (by omega)
        ((keep 25 (by decide)).trans r25) ((keep 26 (by decide)).trans r26)
        ((keep 27 (by decide)).trans r27)
    have ks : Stable s w' 21 := fun k h => (km k (by omega)).trans (keep k h)
    have read : w'.mem (a+address j) = (v j).val := by
      rw [mem]
      exact At.move hv frame sep j
    obtain ⟨u,hu,z,act,zk,zf,zt⟩ := scatterOne_ok P X Y (dropTape w t) w' j
      (x := x) (y := y) space re ((km 20 (by decide)).trans (by omega))
      ((ks 22 (by decide)).trans ra) ((ks 23 (by decide)).trans rb)
      ((ks 28 (by decide)).trans r28) ((ks 29 (by decide)).trans r29)
      ha hb (by rw [read]; exact ZMod.val_lt _) (by rw [read]; exact hc j)
      (by rw [mem,aj]; exact tab)
    have kq : Stable q z 19 := fun k h => (zk k h).trans (km k h)
    refine ⟨_,z,.seq ex act,Nat.zero_le _,by omega,(kq 20 (by decide)).trans q20,
      (kq 21 (by decide)).trans q21,(kq 1 (by decide)).trans q1,?_,?_,?_⟩
    · intro k h
      simp only [Data.write,if_neg (show k ≠ 20 by omega)]
      exact (kq k (by omega)).trans (keep k h)
    · intro k h
      change z.mem k = s.mem k
      rw [zf k h,mem,frame k h]
    · rw [aj] at zt
      exact zt
  obtain ⟨t,z,run,_,bound,_,_,_,keep,frame,arr⟩ :=
    exec_range_bounds P X Y (dropTape tape 2) p scatterBody I (fun _ => 0) (fun _ => 30*(d+1)+9)
      (cur := 20) (last := 21) (one := 1) (base := 0) (m := (2*K)^d)
      (by decide) (by decide) (by omega) (by omega) pp.1 (by rw [zero_add]; exact pp.2)
      ((stable 1 (by decide)).trans base.2.1) init next
  rw [rangeCost_const,Nat.add_assoc (30*(d+1)) 9 3] at bound
  change t ≤ (30*(d+1)+12)*(2*K)^d + 2 at bound
  exact ⟨2+t,by omega,z,.seq first run,keep,frame,arr⟩

end XYSort.RAM.FM
end

-- Solutions.FastCarry
section
namespace XYSort.RAM.FM
open XYSort.Fast MS Count Finset
theorem empty_correct {n b m : ℕ} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) (base : Base n s)
    (rb : s.reg 23 = b) (rm : s.reg 29 = m) (fit : b+m < radix P n) :
    ∃ z, Exec P X Y tape emptyOut s (5*m+3) z ∧ Stable s z 21 ∧
      Frame s z b m ∧ ∀ i < m, z.mem (b+i) = 0 := by
  let I (i : ℕ) (mem : ℕ → ℕ) :=
    (∀ j, j < b ∨ b+m ≤ j → mem j = s.mem j) ∧
    (∀ j, i ≤ j → j < m → mem (b+j) = 0)
  have init : I m s.mem := ⟨fun _ _ => rfl,fun _ _ _ => by omega⟩
  let ps : List Prim := [.bin 3 .add 23 2,.store 3 9]
  have step (i : ℕ) (hi : i < m) (v : Data) (u : ℕ → Fin (radix P n))
      (vi : v.reg 2 = i) (keep : Stable s v 21) (inv : I (i+1) v.mem) :
      ∃ z, Exec P X Y u (straight ps) v 2 z ∧ z.reg 2 = i ∧
        Stable v z 21 ∧ I i z.mem := by
    let z := calculate P X Y u v ps
    have write (j : ℕ) : z.mem j = if j = b+i then 0 else v.mem j := by
      simp (config := {decide := true}) only [z,ps,calculate,Prim.eval,Data.store,Data.write,
        Op.eval,if_false,if_true,(keep 23 (by decide)).trans rb,(keep 9 (by decide)).trans base.2.2,
        vi,Nat.mod_eq_of_lt (show b+i < radix P n by omega)]
    refine ⟨z,straight_exec P X Y ps u v,vi,?_,?_,?_⟩
    · intro j hj
      exact if_neg (by omega)
    · intro j hj
      rw [write,if_neg (by omega),inv.1 _ hj]
    · intro j hj h
      rw [write]
      split
      · rfl
      · exact inv.2 j (by omega) h
  obtain ⟨z,run,keep,frame,arr⟩ := exec_descend P X Y tape s 29 m
    (straight ps) 2 I base.2.1 base.2.2 rm (by omega) init step
  exact ⟨z,run,keep,frame,fun i hi => arr i (Nat.zero_le _) hi⟩

theorem carry_correct {n b m v L : ℕ} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) (f : ℕ → ℕ) (base : Base n s)
    (rb : s.reg 23 = b) (rm : s.reg 29 = m) (pos : 0 < m) (fit : b+m < radix P n)
    (space : 2*L+2 < radix P n) (bound : ∀ i, f i ≤ L)
    (total : ∑ i ∈ range m, f i * 2^i = v) (tab : ∀ i < m, s.mem (b+i) = f i) :
    ∃ z, Exec P X Y tape carry s (5+(8*m+2)) z ∧ Stable s z 21 ∧
      Frame s z b m ∧ ∀ i < m, z.mem (b+i) = v/2^i%2 := by
  let a := calculate P X Y tape s startCarry
  have first : Exec P X Y tape (straight startCarry) s 5 a := straight_exec P X Y _ _ _
  have stable : Stable s a 21 := by
    intro j hj
    simp only [a,startCarry,calculate,Prim.eval,Data.write,show j ≠ 2 by omega,show j ≠ 3 by omega,
      show j ≠ 4 by omega,show j ≠ 7 by omega,if_false]
  have dec : (b+m+radix P n-1) % radix P n = b+m-1 := by
    rw [show b+m+radix P n-1 = radix P n+(b+m-1) by omega,Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega)]
  have h2 : 2 < radix P n := by omega
  have aa : a.reg 2=b ∧ a.reg 3=b+m-1 ∧ a.reg 4=0 ∧ a.reg 7=2 := by
    simp (config := {decide := true}) only [a,startCarry,calculate,Prim.eval,Data.write,Op.eval,
      if_false,if_true,base.2.1,base.2.2,rb,rm,add_zero,Nat.mod_eq_of_lt (show b<radix P n by omega),
      Nat.mod_eq_of_lt fit,dec,show 1+1=2 by rfl,Nat.mod_eq_of_lt h2,Nat.zero_mod,and_self]
  let I (i : ℕ) (p : Data) := Stable s p 21 ∧ Frame s p b i ∧ p.reg 7=2 ∧
    p.reg 4 ≤ L ∧ v/2^i=p.reg 4 + tailValue f m i ∧
    ∀ j < i, p.mem (b+j) = v/2^j%2
  have init : I 0 a := by
    refine ⟨stable,fun _ _ => rfl,aa.2.2.2,by rw [aa.2.2.1]; omega,?_,fun _ h => by omega⟩
    simp [tailValue,aa.2.2.1,total]
  have next (i : ℕ) (hi : i<m) (p : Data) (w : ℕ → Fin (radix P n))
      (p2 : p.reg 2=b+i) (p3 : p.reg 3=b+m-1) (p1 : p.reg 1=1) (inv : I i p) :
      ∃ z, Exec P X Y w (straight carryOne) p 5 z ∧ z.reg 2=b+i ∧ z.reg 3=b+m-1 ∧
        z.reg 1=1 ∧ I (i+1) (z.write (radix P n) 2 (b+i+1)) := by
    obtain ⟨keep,frame,p7,p4,eq,bits⟩ := inv
    have read : p.mem (b+i) = f i := (frame _ (Or.inr le_rfl)).trans (tab i hi)
    have fi := bound i
    have hval : f i < radix P n := by omega
    have hsum : p.reg 4 + f i < radix P n := by omega
    have hdiv : (p.reg 4 + f i) / 2 < radix P n := by omega
    have hmod : v/2^i % 2 < radix P n := by omega
    obtain ⟨bit,cont⟩ := tailValue_step hi eq
    let z := calculate P X Y w p carryOne
    have update : z.reg 4 = (p.reg 4 + f i)/2 ∧
        ∀ j, z.mem j = if j = b+i then v/2^i%2 else p.mem j := by
      simp (config := {decide := true}) only [z,carryOne,calculate,Prim.eval,Data.write,Op.eval,
        Data.store,if_false,if_true,p2,p7,read,Nat.mod_eq_of_lt hval,Nat.mod_eq_of_lt hsum,
        Nat.mod_eq_of_lt hdiv,Nat.mod_eq_of_lt hmod,bit,forall_const, and_self]
    refine ⟨z,straight_exec P X Y carryOne w p,p2,p3,p1,?_,?_,p7,?_,?_,?_⟩
    · intro j hj
      simp only [z,carryOne,calculate,Prim.eval,Data.write,Data.store,show j ≠ 2 by omega,
        show j ≠ 4 by omega,show j ≠ 5 by omega,show j ≠ 6 by omega,if_false,keep j hj]
    · intro j hj
      change z.mem j = s.mem j
      rw [update.2,if_neg (by omega),frame _ (by omega)]
    · change z.reg 4 ≤ L
      rw [update.1]; omega
    · change _ = z.reg 4 + _
      rw [update.1,cont]
    · intro j hj
      change z.mem (b+j) = _
      rw [update.2]
      split
      · rw [show j=i by omega]
      · exact bits j (by omega)
  obtain ⟨z,run,_,_,_,keep,frame,_,_,_,arr⟩ :=
    exec_range P X Y (dropTape tape 5) a (straight carryOne) I 5 (cur := 2) (last := 3)
      (one := 1) (base := b) (m := m) (by decide) (by decide) (by omega) fit
      aa.1 aa.2.1 ((stable 1 (by decide)).trans base.2.1) init next
  exact ⟨z,.seq first run,keep,frame,arr⟩

end XYSort.RAM.FM
end

-- Solutions.FastRepack
section
namespace XYSort.RAM.FM
open XYSort.Fast MS
theorem repack_correct {n K d a b x y : ℕ} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) {v : Vec (2*K) d → ZMod (radix P n)}
    (hk : 2≤K) (space : 4*((2*K)^d)^3+2<radix P n) (base : Base n s)
    (ra : s.reg 22 = a) (rb : s.reg 23 = b) (rl : s.reg 24 = (2*K)^d)
    (r25 : s.reg 25=2*K) (r26 : s.reg 26=K) (r27 : s.reg 27=d)
    (r28 : s.reg 28=scale K ^ d) (r29 : s.reg 29=2*K^d)
    (ha : a+(2*K)^d < radix P n) (hb : b+2*K^d < radix P n)
    (sep : Apart a ((2*K)^d) b (2*K^d))
    (hx : x < 2^(K^d)) (hy : y < 2^(K^d)) (hv : At P n s a v)
    (hc : ∀ j, (v j).val / scale K ^ d = coeff K x y j) :
    ∃ t ≤ 100*(d+1)*(2*K)^d, ∃ z, Exec P X Y tape repack s t z ∧ Stable s z 21 ∧
      Frame s z b (2*K^d) ∧ ∀ i < 2*K^d, z.mem (b+i) = x*y/2^i%2 := by
  have hp : 0 < K^d := Nat.pow_pos (by omega)
  obtain ⟨p,first,pk,pf,zeros⟩ := empty_correct P X Y tape s base rb r29 hb
  let w := dropTape tape (5*(2*K^d)+3)
  obtain ⟨u,hu,q,second,qk,qf,buckets⟩ :=
    scatter_correct P X Y w p hk space (base_keep base pk)
      ((pk 22 (by decide)).trans ra) ((pk 23 (by decide)).trans rb)
      ((pk 24 (by decide)).trans rl) ((pk 25 (by decide)).trans r25)
      ((pk 26 (by decide)).trans r26) ((pk 27 (by decide)).trans r27)
      ((pk 28 (by decide)).trans r28) ((pk 29 (by decide)).trans r29)
      ha hb sep (hv.move pf sep) hc zeros
  have ks : Stable s q 21 := fun i h => (qk i h).trans (pk i h)
  obtain ⟨z,last,zk,zf,bits⟩ :=
    carry_correct P X Y (dropTape w u) q (Fast.bucket K d x y ((2*K)^d)) (base_keep base ks)
      ((ks 23 (by decide)).trans rb) ((ks 29 (by decide)).trans r29) (by omega) hb
      (L := ((2*K)^d)^3) (by omega) (bucket_le _ _ _ _ _) (bucket_sum hx hy) buckets
  refine ⟨_,?_,z,.seq first (.seq second last),fun i h => (zk i h).trans (ks i h),
    fun i h => (zf i h).trans ((qf i h).trans (pf i h)),bits⟩
  have h1 := Nat.pow_le_pow_left (show K≤2*K by omega) d
  have h2 : (2*K)^d ≤ (d+1)*(2*K)^d := Nat.le_mul_of_pos_left _ (by omega)
  rw [Nat.add_mul, Nat.mul_assoc 30] at hu
  rw [Nat.mul_assoc 100]
  omega

end XYSort.RAM.FM
end

-- Solutions.FastPrepare
section
namespace XYSort.RAM.FM
open XYSort.Fast MS
variable {n K d a b x y : ℕ} (P : Program) (X Y : Fin n → ℝ)
  (tape : ℕ → Fin (radix P n)) (s : Data)
theorem runPad_correct {src dst : ℕ} (hs : 38<src) (hd : 29<dst)
    (base : Base n s) (ra : s.reg src=a) (rb : s.reg dst=b)
    (rl : s.reg 33=(2*K)^d) (rr : s.reg 34=2*K) (rd : s.reg 35=d) (rk : s.reg 47=K)
    (hk : 2≤K) (dd : 0<d) (space : 4*((2*K)^d)^3+2<radix P n)
    (af : a+K^d<radix P n) (bf : b+(2*K)^d<radix P n)
    (sep : Apart a (K^d) b ((2*K)^d)) (bits : ∀ j<K^d, s.mem (a+j)=x/2^j%2) :
    ∃ u ≤ 70*(d+1)*((2*K)^d), ∃ z, Exec P X Y tape (runPad src dst) s u z ∧
      Stable s z 29 ∧ Frame s z b ((2*K)^d) ∧
      At P n z b (fun i : Vec (2*K) d => (source K x i : ZMod (radix P n))) := by
  let p := calculate P X Y tape s (padArgs src dst)
  have keep : Stable s p 29 := by
    intro i hi
    simp only [p,calculate,padArgs,Prim.eval,Data.write,show i ≠ 22 by omega,
      show i ≠ 23 by omega,show i ≠ 24 by omega,show i ≠ 25 by omega,show i ≠ 26 by omega,
      show i ≠ 27 by omega,if_false]
  obtain ⟨size,df,_⟩ := axis_room hk space
  have le := Nat.le_self_pow (show d≠0 by omega) (2*K)
  have regs : p.reg 22=a ∧ p.reg 23=b ∧ p.reg 24=(2*K)^d ∧ p.reg 25=2*K ∧
      p.reg 26=K ∧ p.reg 27=d := by
    simp (config := {decide := true}) only [p,calculate,padArgs,Prim.eval,Data.write,Op.eval,
      if_false,if_true,ra,rb,rl,rr,rd,rk,base.2.2,Nat.add_zero,show dst≠22 by omega,
      Nat.mod_eq_of_lt (show a<radix P n by omega),Nat.mod_eq_of_lt (show b<radix P n by omega),
      Nat.mod_eq_of_lt (show (2*K)^d<radix P n by omega),Nat.mod_eq_of_lt (show 2*K<radix P n by omega),
      Nat.mod_eq_of_lt (show K<radix P n by omega),Nat.mod_eq_of_lt (show d<radix P n by omega),and_self]
  obtain ⟨pa,pb,pl,pr,pk,pd⟩ := regs
  obtain ⟨u,hu,z,run,stay,frame,out⟩ := pad_correct P X Y (dropTape tape 6) p a b x
    hk space af bf sep (base_keep base keep) pa pb pl pr pk pd bits
  refine ⟨6+u,?_,z,.seq (straight_exec P X Y (padArgs src dst) tape s) run,
    fun i hi => (stay i hi).trans (keep i hi),frame,out⟩
  have h : 0 < (d+1)*(2*K)^d := Nat.mul_pos (by omega) (by omega)
  rw [Nat.mul_assoc 60] at hu
  rw [Nat.mul_assoc 70]; omega

theorem runRepack_correct {v : Vec (2*K) d → ZMod (radix P n)}
    (hk : 2≤K) (dd : 0<d) (space : 4*((2*K)^d)^3+2<radix P n)
    (scale_fit : scale K^d < radix P n) (base : Base n s)
    (ra : s.reg 30 = a) (rb : s.reg 46 = b) (rl : s.reg 33 = (2*K)^d)
    (r25 : s.reg 34=2*K) (r26 : s.reg 47=K) (r27 : s.reg 35=d)
    (r28 : s.reg 43=scale K ^ d) (r29 : s.reg 44=2*K^d)
    (ha : a+(2*K)^d < radix P n) (hb : b+2*K^d < radix P n)
    (sep : Apart a ((2*K)^d) b (2*K^d))
    (hx : x < 2^(K^d)) (hy : y < 2^(K^d)) (hv : At P n s a v)
    (hc : ∀ j, (v j).val / scale K ^ d = coeff K x y j) :
    ∃ t ≤ 110*(d+1)*(2*K)^d, ∃ z, Exec P X Y tape runRepack s t z ∧ Stable s z 29 ∧
      Frame s z b (2*K^d) ∧ ∀ i < 2*K^d, z.mem (b+i) = x*y/2^i%2 := by
  let p := calculate P X Y tape s repackArgs
  have keep : Stable s p 29 := by
    intro i hi
    simp only [p,calculate,repackArgs,Prim.eval,Data.write,show i ≠ 22 by omega,
      show i ≠ 23 by omega,show i ≠ 24 by omega,show i ≠ 25 by omega,show i ≠ 26 by omega,
      show i ≠ 27 by omega,show i ≠ 28 by omega,show i ≠ 29 by omega,if_false]
  obtain ⟨size,df,_⟩ := axis_room hk space
  have le := Nat.le_self_pow (show d≠0 by omega) (2*K)
  have regs : p.reg 22=a ∧ p.reg 23=b ∧ p.reg 24=(2*K)^d ∧ p.reg 25=2*K ∧
      p.reg 26=K ∧ p.reg 27=d ∧ p.reg 28=scale K^d ∧ p.reg 29=2*K^d := by
    simp (config := {decide := true}) only [p,calculate,repackArgs,Prim.eval,Data.write,Op.eval,
      if_false,if_true,ra,rb,rl,r25,r26,r27,r28,r29,base.2.2,Nat.add_zero,
      Nat.mod_eq_of_lt (show a<radix P n by omega),Nat.mod_eq_of_lt (show b<radix P n by omega),
      Nat.mod_eq_of_lt (show (2*K)^d<radix P n by omega),Nat.mod_eq_of_lt (show 2*K<radix P n by omega),
      Nat.mod_eq_of_lt (show K<radix P n by omega),Nat.mod_eq_of_lt (show d<radix P n by omega),
      Nat.mod_eq_of_lt scale_fit,Nat.mod_eq_of_lt (show 2*K^d<radix P n by omega),and_self]
  obtain ⟨pa,pb,pl,pr,pk,pd,ps,pm⟩ := regs
  obtain ⟨u,hu,z,run,stay,frame,out⟩ := repack_correct P X Y (dropTape tape 8) p
    hk space (base_keep base keep) pa pb pl pr pk pd ps pm ha hb sep hx hy hv hc
  refine ⟨8+u,?_,z,.seq (straight_exec P X Y repackArgs tape s) run,
    fun i hi => (stay i (by omega)).trans (keep i hi),frame,out⟩
  have h : 0 < (d+1)*(2*K)^d := Nat.mul_pos (by omega) (by omega)
  rw [Nat.mul_assoc 100] at hu
  rw [Nat.mul_assoc 110]; omega

end XYSort.RAM.FM
end

-- Solutions.FastSpec
section
namespace XYSort.RAM.FM
open XYSort.Fast MS
def DisjointMul (K d a u b c e : ℕ) : Prop :=
  Apart a (3*(2*K)^d) u (2*((2*K)*(2*K))) ∧
  Apart a (3*(2*K)^d) b (K^d) ∧ Apart a (3*(2*K)^d) c (K^d) ∧
  Apart a (3*(2*K)^d) e (2*K^d) ∧
  Apart u (2*((2*K)*(2*K))) b (K^d) ∧ Apart u (2*((2*K)*(2*K))) c (K^d)

def MulSpec (K : ℕ) (cmd : Cmd) : Prop :=
  ∀ {n d a u x y b c e : ℕ} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data),
    2≤K → 0<d → 4*((2*K)^d)^3+2<radix P n →
    scale K ^ d * ((2*K)^d)^2 < radix P n →
    a+3*(2*K)^d < radix P n → u+2*((2*K)*(2*K)) < radix P n →
    b+K^d < radix P n → c+K^d < radix P n → e+2*K^d < radix P n →
    Base n s → s.reg 30=a → s.reg 35=d → s.reg 36=u →
    s.reg 39=b → s.reg 45=c → s.reg 46=e →
    DisjointMul K d a u b c e → x < 2^(K^d) → y < 2^(K^d) →
    (∀ j<K^d, s.mem (b+j)=x/2^j%2) → (∀ j<K^d, s.mem (c+j)=y/2^j%2) →
    ∃ t ≤ (100*K*K+1000)*(d+1)*(2*K)^d, ∃ z,
      Exec P X Y tape cmd s t z ∧ Stable s z 47 ∧
      (∀ k, (k<a ∨ a+3*(2*K)^d≤k) → (k<u ∨ u+2*((2*K)*(2*K))≤k) →
        (k<e ∨ e+2*K^d≤k) → z.mem k=s.mem k) ∧
      ∀ i < 2*K^d, z.mem (e+i) = x*y/2^i%2

end XYSort.RAM.FM
end

-- Solutions.FastPair
section
namespace XYSort.RAM.FM
open XYSort.Fast MS
variable {n R K d a u x y b c : ℕ} (P : Program) (X Y : Fin n → ℝ)
  (tape : ℕ → Fin (radix P n)) (s : Data)
theorem put_correct {src : ℕ} (M : Mat R ℤ)
    (base : Base n s) (ra : s.reg src=a) (ha : a+R*R < radix P n) :
    ∃ t ≤ 10*R*R+2, ∃ z, Exec P X Y tape (put src M) s t z ∧ Stable s z 29 ∧
      Frame s z a (R*R) ∧ Table P n z a (fun i j => (M i j : ZMod (radix P n))) := by
  let p := s.write (radix P n) 22 (s.reg src+s.reg 9)
  have ex : Exec P X Y tape (.bin 22 .add src 9) s 1 p := .prim _
  have k : Stable s p 29 := fun i hi => if_neg (by omega)
  have reg : p.reg 22=a := by
    change (s.reg src+s.reg 9)%radix P n=_
    rw [ra,base.2.2,Nat.add_zero,Nat.mod_eq_of_lt (by omega)]
  obtain ⟨t,ht,z,run,keep,fr,out⟩ := install_correct P X Y (dropTape tape 1) p M
    (base_keep base k) reg ha
  exact ⟨1+t,by omega,z,.seq ex run,fun i hi => (keep i (by omega)).trans (k i hi),fr,out⟩

theorem tables_correct {K : ℕ}
    (base : Base n s) (ru : s.reg 36=u) (rw : s.reg 38=u+(2*K)*(2*K))
    (hu : u+2*((2*K)*(2*K)) < radix P n) :
    ∃ t ≤ 80*K*K+4, ∃ z, Exec P X Y tape (tables K) s t z ∧ Stable s z 29 ∧
      Frame s z u (2*((2*K)*(2*K))) ∧
      Table P n z u (fun i j => (forward K i j : ZMod (radix P n))) ∧
      Table P n z (u+(2*K)*(2*K)) (fun i j => (back K i j : ZMod (radix P n))) := by
  obtain ⟨t,ht,p,r₁,k₁,f₁,o₁⟩ := put_correct P X Y tape s (forward K) base ru (by omega)
  obtain ⟨l,hl,z,r₂,k₂,f₂,o₂⟩ := put_correct P X Y (dropTape tape t) p (back K)
    (base_keep base k₁) ((k₁ 38 (by decide)).trans rw) (by omega)
  refine ⟨t+l,?_,z,.seq r₁ r₂,fun i hi => (k₂ i hi).trans (k₁ i hi),
    fun i hi => (f₂ i (by omega)).trans (f₁ i (by omega)),o₁.move f₂ (.inl le_rfl),o₂⟩
  rw [show 80*K*K+4=(10*(2*K)*(2*K)+2)+(10*(2*K)*(2*K)+2) by ring]
  exact Nat.add_le_add ht hl

theorem pads_correct
    (hk : 2≤K) (dd : 0<d) (space : 4*((2*K)^d)^3+2<radix P n)
    (ha : a+3*(2*K)^d < radix P n) (hb : b+K^d < radix P n) (hc : c+K^d < radix P n)
    (base : Base n s) (ra : s.reg 30=a) (ra' : s.reg 31=a+(2*K)^d)
    (rl : s.reg 33=(2*K)^d) (rr : s.reg 34=2*K) (rd : s.reg 35=d)
    (rb : s.reg 39=b) (rc : s.reg 45=c) (rk : s.reg 47=K)
    (ab : Apart a (3*(2*K)^d) b (K^d)) (ac : Apart a (3*(2*K)^d) c (K^d))
    (vx : ∀ j<K^d, s.mem (b+j)=x/2^j%2) (vy : ∀ j<K^d, s.mem (c+j)=y/2^j%2) :
    ∃ t ≤ 140*(d+1)*(2*K)^d, ∃ z, Exec P X Y tape pads s t z ∧ Stable s z 29 ∧
      Frame s z a (3*(2*K)^d) ∧
      At P n z a (fun i : Vec (2*K) d => (source K x i : ZMod (radix P n))) ∧
      At P n z (a+(2*K)^d) (fun i : Vec (2*K) d => (source K y i : ZMod (radix P n))) := by
  unfold Apart at ab ac
  obtain ⟨t,ht,p,r₁,k₁,f₁,o₁⟩ := runPad_correct P X Y tape s (src:=39) (dst:=30)
    (by decide) (by decide) base rb ra rl rr rd rk hk dd space hb (by omega)
    (by unfold Apart; omega) vx
  obtain ⟨l,hl,z,r₂,k₂,f₂,o₂⟩ := runPad_correct P X Y (dropTape tape t) p (src:=45) (dst:=31)
    (by decide) (by decide) (base_keep base k₁) ((k₁ 45 (by decide)).trans rc)
    ((k₁ 31 (by decide)).trans ra') ((k₁ 33 (by decide)).trans rl)
    ((k₁ 34 (by decide)).trans rr) ((k₁ 35 (by decide)).trans rd)
    ((k₁ 47 (by decide)).trans rk) hk dd space hc (by omega) (by unfold Apart; omega)
    (x:=y) (fun j hj => (f₁ (c+j) (by omega)).trans (vy j hj))
  refine ⟨t+l,?_,z,.seq r₁ r₂,fun i hi => (k₂ i hi).trans (k₁ i hi),
    fun i hi => (f₂ i (by omega)).trans (f₁ i (by omega)),o₁.move f₂ (.inl le_rfl),o₂⟩
  rw [show 140*(d+1)*(2*K)^d=70*(d+1)*(2*K)^d+70*(d+1)*(2*K)^d by ring]
  exact Nat.add_le_add ht hl

end XYSort.RAM.FM
end

-- Solutions.FastBody
section
namespace XYSort.RAM.FM
open XYSort.Fast MS
theorem body_correct {n K d a u x y b c e : ℕ} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data)
    (hk : 2≤K) (dd : 0<d) (space : 4*((2*K)^d)^3+2<radix P n)
    (room : scale K ^ d * ((2*K)^d)^2 < radix P n)
    (ha : a+3*(2*K)^d < radix P n) (hu : u+2*((2*K)*(2*K)) < radix P n)
    (hb : b+K^d < radix P n) (hc : c+K^d < radix P n) (he : e+2*K^d < radix P n)
    (base : Base n s) (ra : s.reg 30=a) (rd : s.reg 35=d) (ru : s.reg 36=u)
    (rb : s.reg 39=b) (rc : s.reg 45=c) (re : s.reg 46=e)
    (r31 : s.reg 31=a+(2*K)^d) (r32 : s.reg 32=a+2*(2*K)^d)
    (r33 : s.reg 33=(2*K)^d) (r34 : s.reg 34=2*K)
    (r37 : s.reg 37=u) (r38 : s.reg 38=u+(2*K)*(2*K))
    (r43 : s.reg 43=scale K^d) (r44 : s.reg 44=2*K^d) (r47 : s.reg 47=K)
    (tU : Table P n s u (fun i j => (forward K i j : ZMod (radix P n))))
    (tW : Table P n s (u+(2*K)*(2*K)) (fun i j => (back K i j : ZMod (radix P n))))
    (sep : DisjointMul K d a u b c e)
    (hx : x < 2^(K^d)) (hy : y < 2^(K^d))
    (vx : ∀ j<K^d, s.mem (b+j)=x/2^j%2) (vy : ∀ j<K^d, s.mem (c+j)=y/2^j%2) :
    ∃ t ≤ (60*K+450)*(d+1)*(2*K)^d, ∃ z,
      Exec P X Y tape body s t z ∧ Stable s z 29 ∧
      (∀ k, (k<a ∨ a+3*(2*K)^d≤k) → (k<e ∨ e+2*K^d≤k) → z.mem k=s.mem k) ∧
      ∀ i < 2*K^d, z.mem (e+i) = x*y/2^i%2 := by
  obtain ⟨au,ab,ac,ae,_⟩ := sep
  obtain ⟨t,ht,p,r₁,k₁,f₁,v₁,v₂⟩ := pads_correct P X Y tape s hk dd space ha hb hc
    base ra r31 r33 r34 rd rb rc r47 ab ac vx vy
  have U : Apart u ((2*K)*(2*K)) a (3*(2*K)^d) := by unfold Apart at *; omega
  have W : Apart (u+(2*K)*(2*K)) ((2*K)*(2*K)) a (3*(2*K)^d) := by unfold Apart at *; omega
  have af : u+(2*K)*(2*K) < radix P n := by omega
  have fit : d < radix P n := Nat.lt_of_succ_lt (axis_room hk space).2.1
  obtain ⟨l,hl,q,r₂,k₂,f₂,arr⟩ := kernel_correct P X Y (dropTape tape t) p
    (base_keep base k₁) ((k₁ 30 (by decide)).trans ra) ((k₁ 31 (by decide)).trans r31)
    ((k₁ 32 (by decide)).trans r32) ((k₁ 33 (by decide)).trans r33)
    ((k₁ 34 (by decide)).trans r34) ((k₁ 35 (by decide)).trans rd)
    ((k₁ 36 (by decide)).trans ru) ((k₁ 37 (by decide)).trans r37) ((k₁ 38 (by decide)).trans r38)
    (by omega) dd fit ha af af (by omega) U U W v₁ v₂ (tU.move f₁ U) (tU.move f₁ U) (tW.move f₁ W)
  have g : Stable s q 29 := fun i hi => (k₂ i hi).trans (k₁ i hi)
  have sf : scale K ^ d < radix P n := (Nat.le_mul_of_pos_right _ (by positivity)).trans_lt room
  obtain ⟨m,hm,z,r₃,k₃,f₃,out⟩ := runRepack_correct P X Y (dropTape (dropTape tape t) l) q
    hk dd space sf (base_keep base g) ((g 30 (by decide)).trans ra) ((g 46 (by decide)).trans re)
    ((g 33 (by decide)).trans r33) ((g 34 (by decide)).trans r34) ((g 47 (by decide)).trans r47)
    ((g 35 (by decide)).trans rd) ((g 43 (by decide)).trans r43) ((g 44 (by decide)).trans r44)
    (by omega) he (by unfold Apart at *; omega) hx hy arr (fun j => restore K x y j room)
  refine ⟨t+(l+m),?_,z,.seq r₁ (.seq r₂ r₃),fun i hi => (k₃ i hi).trans (g i hi),
    fun i ai ei => (f₃ i ei).trans ((f₂ i ai).trans (f₁ i ai)),out⟩
  exact (Nat.add_le_add ht (Nat.add_le_add hl hm)).trans_eq (by ring)

end XYSort.RAM.FM
end

-- Solutions.FastInitialize
section
namespace XYSort.RAM.FM
open XYSort.Fast MS
private def Fixed (i : ℕ) : Prop :=
  i<2 ∨ 4 < i ∧ i≠33 ∧ i≠34 ∧ i≠43 ∧ i≠47

set_option maxHeartbeats 1200000 in
theorem initialize_correct {n K d a u : ℕ} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data)
    (hk : 2≤K) (dd : 0<d) (space : 4*((2*K)^d)^3+2<radix P n)
    (room : scale K ^ d * ((2*K)^d)^2 < radix P n)
    (ha : a+3*(2*K)^d < radix P n) (hu : u+2*((2*K)*(2*K)) < radix P n)
    (base : Base n s) (ra : s.reg 30=a) (rd : s.reg 35=d) (ru : s.reg 36=u) :
    ∃ t ≤ 100*(d+1), ∃ z, Exec P X Y tape (initParams K) s t z ∧ Stable s z 47 ∧
      (∀ i, 30 ≤ i → i≠31 → i≠32 → i≠33 → i≠34 → i≠37 → i≠38 → i≠43 → i≠44 → i≠47 →
        z.reg i=s.reg i) ∧ z.mem=s.mem ∧
      z.reg 31=a+(2*K)^d ∧ z.reg 32=a+2*(2*K)^d ∧ z.reg 33=(2*K)^d ∧ z.reg 34=2*K ∧
      z.reg 37=u ∧ z.reg 38=u+(2*K)*(2*K) ∧ z.reg 43=scale K^d ∧ z.reg 44=2*K^d ∧
      z.reg 47=K := by
  obtain ⟨size,hd,one⟩ := axis_room hk space
  have sfit : scale K ^ d < radix P n := (Nat.le_mul_of_pos_right _ (by positivity)).trans_lt room
  have rfit : 2*K < radix P n := (Nat.le_self_pow dd.ne' _).trans_lt (show (2*K)^d < _ by omega)
  have kfit : K < radix P n := by omega
  have scfit : scale K < radix P n := (Nat.le_self_pow dd.ne' _).trans_lt sfit
  let I := fun (j : ℕ) (w : Data) => w.mem=s.mem ∧ (∀ i, Fixed i → w.reg i=s.reg i) ∧
    w.reg 3=scale K ∧ w.reg 4=K^j ∧ w.reg 33=(2*K)^j ∧ w.reg 34=2*K ∧
    w.reg 43=scale K^j ∧ w.reg 47=K
  let y := calculate P X Y tape s (initPowers K)
  have ey : Exec P X Y tape (straight (initPowers K)) s 7 y := straight_exec P X Y _ _ _
  have sy (i : ℕ) (h : Fixed i) : y.reg i=s.reg i := by
    unfold Fixed at h
    simp only [y,initPowers,calculate,Prim.eval,Data.write,if_false,
      show i≠2 by omega,show i≠3 by omega,show i≠4 by omega,show i≠33 by omega,
      show i≠34 by omega,show i≠43 by omega,show i≠47 by omega]
  have start : I 0 y := by
    refine ⟨rfl,sy,?_⟩
    simp (config := {decide := true}) only [y,initPowers,calculate,Prim.eval,Data.write,
      if_false,if_true,pow_zero,Nat.mod_eq_of_lt one,Nat.mod_eq_of_lt rfit,
      Nat.mod_eq_of_lt kfit,Nat.mod_eq_of_lt scfit,and_self]
  have step (j : ℕ) (hj : j<d) (w : Data) (τ : ℕ → Fin (radix P n))
      (cur : w.reg 2=1+j) (stop : w.reg 35=1+d-1) (unit : w.reg 1=1) (inv : I j w) :
      ∃ v, Exec P X Y τ (straight powerStep) w 3 v ∧ v.reg 2=1+j ∧ v.reg 35=1+d-1 ∧
        v.reg 1=1 ∧ I (j+1) (v.write (radix P n) 2 (1+j+1)) := by
    obtain ⟨mw,sw,w3,w4,w33,w34,w43,w47⟩ := inv
    let v := calculate P X Y τ w powerStep
    have ev : Exec P X Y τ (straight powerStep) w 3 v := straight_exec P X Y powerStep τ w
    have sv (i : ℕ) (h : Fixed i) : v.reg i=w.reg i := by
      unfold Fixed at h
      simp only [v,powerStep,calculate,Prim.eval,Data.write,if_false,show i≠4 by omega,
        show i≠33 by omega,show i≠43 by omega]
    have bp : (2*K)^(j+1)<radix P n :=
      (Nat.pow_le_pow_right (by omega) hj).trans_lt (by omega)
    have kp : K^(j+1)<radix P n :=
      (Nat.pow_le_pow_left (show K≤2*K by omega) _).trans_lt bp
    have sp : scale K^(j+1)<radix P n :=
      (Nat.pow_le_pow_right (scale_pos K) hj).trans_lt sfit
    rw [pow_succ] at bp kp sp
    refine ⟨v,ev,cur,stop,unit,mw,?_,?_⟩
    · intro i hi
      exact (show (v.write (radix P n) 2 (1+j+1)).reg i=v.reg i from
        if_neg (by unfold Fixed at hi; omega)).trans ((sv _ hi).trans (sw _ hi))
    simp (config := {decide := true}) only [v,powerStep,calculate,Prim.eval,Data.write,Op.eval,
      if_false,if_true,w3,w4,w33,w34,w43,w47,Nat.mod_eq_of_lt bp,Nat.mod_eq_of_lt kp,
      Nat.mod_eq_of_lt sp,pow_succ,and_self]
  obtain ⟨v,ev,_,_,_,mv,sv,_,v4,v33,v34,v43,v47⟩ :=
    exec_range (base:=1) (m:=d) (cur:=2) (last:=35) (one:=1) P X Y
      (dropTape tape 7) y (straight powerStep) I 3 (by decide) (by decide)
      (by omega) (by omega) (Nat.mod_eq_of_lt one)
      ((sy _ (by unfold Fixed; omega)).trans (by omega))
      ((sy _ (by unfold Fixed; omega)).trans base.2.1) start step
  let τ := dropTape (dropTape tape 7) ((3+3)*d+2)
  let z := calculate P X Y τ v initOffsets
  have ez : Exec P X Y τ (straight initOffsets) v 6 z := straight_exec P X Y initOffsets τ v
  have sz (i : ℕ) (hi : Fixed i) (h31 : i≠31) (h32 : i≠32) (h37 : i≠37)
      (h38 : i≠38) (h44 : i≠44) : z.reg i=s.reg i := by
    simp only [z,initOffsets,calculate,Prim.eval,Data.write,if_false,h31,h32,h37,h38,h44,sv i hi]
  refine ⟨_,by omega,z,.seq ey (.seq ev ez),?_,?_,mv,?_⟩
  · intro i hi
    apply sz <;> first | (unfold Fixed; omega) | omega
  · intro i hi h31 h32 h33 h34 h37 h38 h43 h44 h47
    exact sz _ (by unfold Fixed; omega) h31 h32 h37 h38 h44
  have v30 := (sv 30 (by unfold Fixed; omega)).trans ra
  have v36 := (sv 36 (by unfold Fixed; omega)).trans ru
  have v9 := (sv 9 (by unfold Fixed; omega)).trans base.2.2
  have kp := Nat.pow_le_pow_left (show K≤2*K by omega) d
  simp (config := {decide := true}) only [z,initOffsets,calculate,Prim.eval,Data.write,Op.eval,
    if_false,if_true,v4,v33,v34,v43,v47,v30,v36,v9,Nat.add_zero,
    Nat.mod_eq_of_lt (show a+(2*K)^d<radix P n by omega),
    Nat.mod_eq_of_lt (show a+(2*K)^d+(2*K)^d<radix P n by omega),
    Nat.mod_eq_of_lt (show u<radix P n by omega),
    Nat.mod_eq_of_lt (show (2*K)*(2*K)<radix P n by omega),
    Nat.mod_eq_of_lt (show u+(2*K)*(2*K)<radix P n by omega),
    Nat.mod_eq_of_lt (show K^d+K^d<radix P n by omega),true_and,and_true]
  omega

end XYSort.RAM.FM
end

-- Solutions.FastProduct
section
namespace XYSort.RAM.FM
open XYSort.Fast MS
theorem multiply_cost {K d i j l : ℕ} (hk : 2≤K) (hi : i ≤ 100*(d+1)) (hj : j ≤ 80*K*K+4)
    (hl : l ≤ (60*K+450)*(d+1)*(2*K)^d) :
    i+(j+l) ≤ (100*K*K+1000)*(d+1)*(2*K)^d := by
  have hp : 0<(2*K)^d := by positivity
  have ih := hi.trans (Nat.le_mul_of_pos_right _ hp)
  have jh := (hj.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos d))).trans
    (Nat.le_mul_of_pos_right _ hp)
  apply (Nat.add_le_add ih (Nat.add_le_add jh hl)).trans
  simp only [← Nat.add_mul]
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_right
  have h : 3*K ≤ K*K+2 := by
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hk
    ring_nf
    omega
  simp only [Nat.mul_assoc]
  omega

theorem multiply_correct (K : ℕ) : MulSpec K (multiply K) := by
  intro n d a u x y b c e P X Y tape s hk dd space room ha hu hb hc he base ra rd ru rb rc re
    sep hx hy vx vy
  obtain ⟨i,hi,p,r₁,k₁,g,f₁,r31,r32,r33,r34,r37,r38,r43,r44,r47⟩ :=
    initialize_correct P X Y tape s hk dd space room ha hu base ra rd ru
  have ku := (g 36 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)).trans ru
  obtain ⟨j,hj,q,r₂,k₂,f₂,o₂,t₂⟩ :=
    tables_correct P X Y (dropTape tape i) p (base_keep base k₁) ku r38 hu
  have same (m : ℕ) (hm : m=30 ∨ m=35 ∨ m=36 ∨ m=39 ∨ m=45 ∨ m=46) : q.reg m=s.reg m :=
    (k₂ m (by omega)).trans (g m (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega))
  have stable : Stable s q 47 := fun m hm => (k₂ m (by omega)).trans (k₁ m hm)
  have ub := sep.2.2.2.2.1
  have uc := sep.2.2.2.2.2
  unfold Apart at ub uc
  obtain ⟨l,hl,z,r₃,k₃,f₃,out⟩ := body_correct P X Y (dropTape (dropTape tape i) j) q
    hk dd space room ha hu hb hc he (base_keep base stable)
    ((same 30 (by decide)).trans ra) ((same 35 (by decide)).trans rd)
    ((same 36 (by decide)).trans ru) ((same 39 (by decide)).trans rb)
    ((same 45 (by decide)).trans rc) ((same 46 (by decide)).trans re)
    ((k₂ 31 (by decide)).trans r31) ((k₂ 32 (by decide)).trans r32)
    ((k₂ 33 (by decide)).trans r33) ((k₂ 34 (by decide)).trans r34)
    ((k₂ 37 (by decide)).trans r37) ((k₂ 38 (by decide)).trans r38)
    ((k₂ 43 (by decide)).trans r43) ((k₂ 44 (by decide)).trans r44)
    ((k₂ 47 (by decide)).trans r47) o₂ t₂ sep hx hy
    (fun m hm => (f₂ (b+m) (by omega)).trans (by rw [f₁]; exact vx m hm))
    (fun m hm => (f₂ (c+m) (by omega)).trans (by rw [f₁]; exact vy m hm))
  exact ⟨_,multiply_cost hk hi hj hl,z,.seq r₁ (.seq r₂ r₃),
    fun m hm => (k₃ m (by omega)).trans (stable m hm),
    fun m ma mu me => (f₃ m ma me).trans ((f₂ m mu).trans (congrFun f₁ m)),out⟩

end XYSort.RAM.FM
end

-- Solutions.DivNumerator
section
namespace XYSort.RAM.DV
open MS
variable {L : Layout} {n b p a : ℕ}
  (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
theorem wipe_correct (r : ℕ) (h : Base n s) (hr : s.reg r=a) (hp : s.reg 51=p)
    (fit : a+p<radix P n) :
    ∃ z, Exec P X Y tape (wipe r) s (2+(5*p+3)) z ∧ Stable s z 47 ∧
      Frame s z a p ∧ Bits z p a 0 := by
  let w := calculate P X Y tape s (wipeOps r)
  have ew : Exec P X Y tape (straight (wipeOps r)) s 2 w := straight_exec P X Y _ _ _
  have sw : Stable s w 47 := by
    intro i hi
    simp only [w,wipeOps,calculate,Prim.eval,Data.write,show i≠23 by omega,show i≠29 by omega,if_false]
  have args : w.reg 23=a ∧ w.reg 29=p := by
    simp (config := {decide := true}) only [w,wipeOps,calculate,Prim.eval,Data.write,Op.eval,
      if_false,if_true,hr,hp,h.2.2,add_zero,Nat.mod_eq_of_lt (show a<radix P n by omega),
      Nat.mod_eq_of_lt (show p<radix P n by omega),and_self]
  obtain ⟨z,ez,sz,fz,bz⟩ := FM.empty_correct P X Y (dropTape tape 2) w (FM.base_keep h sw)
    args.1 args.2 fit
  refine ⟨z,.seq ew ez,fun i hi => (sz i (by omega)).trans (sw i hi),fz,?_⟩
  intro j hj
  rw [bz _ hj,Nat.zero_div,Nat.zero_mod]

end XYSort.RAM.DV
end

-- Solutions.SignedBits
section
namespace XYSort.RAM.FP
open DV MS Projection
variable {p t a c : ℕ} {s z : Data} {x y : ℤ}
theorem cast_res (p : ℕ) (x : ℤ) : (res p x : ℤ) = x % 2^p :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))

theorem res_lt (p : ℕ) (x : ℤ) : res p x < 2^p := by
  have h : (res p x : ℤ) < 2^p := by rw [cast_res]; exact Int.emod_lt_of_pos _ (by positivity)
  exact_mod_cast h

theorem res_cast (p x : ℕ) : res p (x : ℤ) = x % 2^p := by
  apply Int.ofNat_inj.mp
  rw [cast_res,Int.natCast_mod, Nat.cast_pow,Nat.cast_ofNat]

theorem res_eq (h : x ≡ y [ZMOD (2:ℤ)^p]) : res p x = res p y := by
  simp only [res,h.eq]

theorem res_mod (p : ℕ) (x : ℤ) : (res p x : ℤ) ≡ x [ZMOD (2:ℤ)^p] := by
  rw [cast_res]
  exact Int.emod_emod _ _

theorem code_move (h : Code s p a x) {d l : ℕ} (fr : Frame s z d l) (sep : Apart a p d l) :
    Code z p a x := Bits.move h fr sep

theorem res_sum (p : ℕ) (x y : ℤ) (c : ℕ) :
    res p (x+y+c) = (res p x+res p y+c)%2^p := by
  rw [←res_cast, Nat.cast_add,Nat.cast_add]
  exact res_eq (((res_mod p x).add (res_mod p y)).add (Int.ModEq.refl _)).symm

theorem res_diff (p : ℕ) (x y : ℤ) (hc : c≤1) :
    res p (x-y-c) = diff p (res p x) (res p y) c := by
  have hy := res_lt p y
  unfold diff
  rw [←res_cast, Nat.cast_sub (by omega : res p y+c ≤ res p x+2^p),Nat.cast_add,
    Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat]
  have key : (2:ℤ)^p ≡ 0 [ZMOD (2:ℤ)^p] := by simp [Int.ModEq]
  have h := ((res_mod p x).add key).sub ((res_mod p y).add (Int.ModEq.refl (↑c : ℤ)))
  rw [add_zero,←sub_sub x y] at h
  exact res_eq h.symm

theorem div_mod (x : ℤ) (k p : ℕ) :
    (x/2^k) ≡ (res (k+p) x : ℤ)/2^k [ZMOD (2:ℤ)^p] := by
  let a : ℤ := 2^k
  let b : ℤ := 2^p
  have ha : a ≠ 0 := by unfold a; positivity
  rw [cast_res,pow_add]
  have split : x / a = x%(a*b) / a + b*(x/(a*b)) := by
    conv_lhs => rw [←Int.emod_add_mul_ediv x (a*b)]
    rw [mul_assoc a b,Int.add_mul_ediv_left _ _ ha]
  change x / a ≡ _ [ZMOD b]
  rw [split]
  exact Int.add_mul_emod_self_left _ _ _

theorem res_shift (x : ℤ) (k p : ℕ) :
    res (k+p) x / 2^k = res p (x/2^k) := by
  have b := res_lt (k+p) x
  rw [pow_add,mul_comm] at b
  have h := (Nat.div_lt_iff_lt_mul (by positivity : 0<2^k)).mpr b
  rw [res_eq (div_mod x k p),show (2:ℤ)^k = ↑((2:ℕ)^k) by simp,←Int.natCast_ediv,res_cast,Nat.mod_eq_of_lt h]

theorem res_prefix (x : ℤ) {p q : ℕ} (lower : p ≤ q) :
    res q x % 2^p = res p x := by
  rw [←res_cast]
  exact res_eq (Int.ModEq.of_dvd (pow_dvd_pow 2 lower) (res_mod q x))

theorem Code.low {q : ℕ} (h : Code s q a x) (hp : p ≤ q) : Code s p a x := by
  intro j hj
  have b := h j (hj.trans_le hp)
  change s.mem (a+j) = _
  rw [b,←res_prefix x hp]
  have ht : 2^j*2 ∣ 2^p := by rw [←pow_succ]; exact pow_dvd_pow _ hj
  have eq (u : ℕ) : (u % 2^p) / 2^j % 2 = u / 2^j % 2 := by
    rw [←Nat.mod_mul_right_div_self,←Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ ht]
  exact (eq _).symm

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

-- Solutions.UnionForward
section
namespace XYSort.RAM.UF
open MS Forest Finset
variable {N h k m d n a p b : ℕ} {s z : Data} {V I : Type} [DecidableEq V] [Fintype V]
  {enc : V ≃ Fin N} {e : ℕ → I → ℤ} {S : Forest.State V I}
  {U : Finset V} {x y : V} {j : ℕ}
theorem Built.cut (ok : Built s h enc S e m k U) (hj : j≤k) :
    ∃ T, Built s h enc S e m j T := by
  induction ok with
  | start => have : j=0 := by omega
             subst j; exact ⟨_,.start⟩
  | @add k U x y b old hx hy op ih =>
    by_cases eq : j=k+1
    · subst j; exact ⟨_,.add old hx hy op⟩
    · exact ih (by omega)

theorem Built.unique (ok : Built s h enc S e m k U)
    {T : Finset V} (ok' : Built s h enc S e m k T) : U=T := by
  induction ok generalizing T with
  | start => cases ok';rfl
  | @add k U x y b old hx hy op ih =>
    cases ok' with
    | @add _ T x' y' b' prev _ _ op' =>
      have same : x=x' := enc.injective (Fin.ext (op.child.symm.trans op'.child))
      rw [ih prev,same]

variable (P : Program) (X Y : Fin n → ℝ) (w : ℕ → Fin (radix P n))
omit [DecidableEq V] [Fintype V] in
private theorem fetchForward_run (op : Instruction s h enc S e m k x y b)
    (code : h+4*(k+1)<radix P n) (room : N<radix P n) (base : Base n s)
    (r20 : s.reg 20=h) (r18 : s.reg 18=1+k) :
    ∃ z, Exec P X Y w (straight fetchForward) s 10 z ∧ z.mem=s.mem ∧ Stable s z 8 ∧
      z.reg 8=k ∧ z.reg 3=(enc x).val ∧ z.reg 4=(enc y).val ∧ z.reg 5=b := by
  have sub : (1+k+radix P n-1)%radix P n=k := by
    rw [show 1+k+radix P n-1=k+radix P n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  have a : 4<radix P n := by omega
  have b' : 4*k<radix P n := by omega
  have c : h+4*k<radix P n := by omega
  have d : h+4*k+1<radix P n := by omega
  have f : h+4*k+1+1<radix P n := by omega
  have g : h+4*k+1+1+1<radix P n := by omega
  have h₃ := (enc x).isLt.trans room
  have h₄ := (enc y).isLt.trans room
  have h₅ := op.bit.trans_lt (by omega : 1<radix P n)
  have eq₃ := op.child
  have eq₄ := op.par
  have eq₅ : s.mem (addr h k+1+1+1)=b := op.flag
  unfold addr at eq₃ eq₄ eq₅
  refine ⟨_,straight_exec P X Y fetchForward w s,rfl,?_,?_⟩
  · intro j hj
    simp only [fetchForward,calculate,Prim.eval,Data.write,show j≠2 by omega,show j≠3 by omega,
      show j≠4 by omega,show j≠5 by omega,show j≠8 by omega,if_false]
  simp (config := {decide := true}) only [fetchForward,calculate,Prim.eval,Data.write,Op.eval,
    if_true,if_false,r18,base.2.1,r20,sub,Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b',
    Nat.mod_eq_of_lt c,Nat.mod_eq_of_lt d,Nat.mod_eq_of_lt f,Nat.mod_eq_of_lt g,
    eq₃,eq₄,eq₅,Nat.mod_eq_of_lt h₃,Nat.mod_eq_of_lt h₄,Nat.mod_eq_of_lt h₅,and_self]

variable [NeZero p] {u v : ZMod p}
omit [DecidableEq V] [Fintype V] in
private theorem inputsForward_run (room : d+N<radix P n) (src : a+k<radix P n)
    (prime : 2*p<radix P n) (r21 : s.reg 21=d) (r23 : s.reg 23=a)
    (r3 : s.reg 3=(enc x).val) (r4 : s.reg 4=(enc y).val) (r8 : s.reg 8=k)
    (val : s.mem (d+(enc y).val)=u.val) (lab : s.mem (a+k)=v.val) :
    ∃ z, Exec P X Y w (straight inputsForward) s 5 z ∧ z.mem=s.mem ∧ Stable s z 8 ∧
      z.reg 3=d+(enc x).val ∧ z.reg 5=s.reg 5 ∧ z.reg 6=u.val ∧ z.reg 7=v.val := by
  have hx := (enc x).isLt
  have hy := (enc y).isLt
  have fitx : d+(enc x).val<radix P n := by omega
  have fity : d+(enc y).val<radix P n := by omega
  have h₆ := u.val_lt.trans (by omega : p<radix P n)
  have h₇ := v.val_lt.trans (by omega : p<radix P n)
  refine ⟨_,straight_exec P X Y inputsForward w s,rfl,?_,?_⟩
  · intro j hj
    simp only [inputsForward,calculate,Prim.eval,Data.write,show j≠3 by omega,show j≠4 by omega,
      show j≠6 by omega,show j≠7 by omega,show j≠8 by omega,if_false]
  simp (config := {decide := true}) only [inputsForward,calculate,Prim.eval,Data.write,Op.eval,
    if_true,if_false,r3,r4,r8,r21,r23,Nat.mod_eq_of_lt fitx,Nat.mod_eq_of_lt fity,
    Nat.mod_eq_of_lt src,val,lab,Nat.mod_eq_of_lt h₆,Nat.mod_eq_of_lt h₇,and_self]

def combine (u v : ZMod p) (b : ℕ) := if b=1 then u+v else u-v

theorem forward_sub (u v : ZMod p) : (u.val+p-v.val)%p=(u-v).val := by
  have h := v.val_lt
  rw [←ZMod.val_natCast,Nat.cast_sub (by omega : v.val≤u.val+p),Nat.cast_add,
    ZMod.natCast_self,add_zero,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]

theorem combine_run (prime : 2*p<radix P n) (bit : b≤1) (base : Base n s)
    (r5 : s.reg 5=b) (r6 : s.reg 6=u.val) (r7 : s.reg 7=v.val) (r24 : s.reg 24=p) :
    ∃ t ≤ 4, ∃ z, Exec P X Y w combineForward s t z ∧ z.mem=s.mem ∧ Stable s z 6 ∧
      z.reg 3=s.reg 3 ∧ z.reg 6%p=(combine u v b).val := by
  have hu := u.val_lt
  have hv := v.val_lt
  by_cases hb : b=1
  · refine ⟨2,by decide,_,.ifTrue (by rw [r5,hb,base.2.1]) (.prim _),rfl,?_,rfl,?_⟩
    · intro j hj
      simp only [Prim.eval,Data.write,show j≠6 by omega,if_false]
    · simp [Prim.eval,Data.write,Op.eval,r6,r7,Nat.mod_eq_of_lt (by omega : u.val+v.val<radix P n),
        combine,hb,ZMod.val_add]
  have sum : u.val+p<radix P n := by omega
  have sub : (u.val+p+radix P n-v.val)%radix P n=u.val+p-v.val := by
    rw [show u.val+p+radix P n-v.val=u.val+p-v.val+radix P n by omega,
      Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  refine ⟨4,by decide,_,.ifFalse (by rw [r5,base.2.1]; omega) (.seq (.prim _) (.prim _)),rfl,?_,rfl,?_⟩
  · intro j hj
    simp only [Prim.eval,Data.write,show j≠6 by omega,if_false]
  · simp [Prim.eval,Data.write,Op.eval,r6,r7,r24,Nat.mod_eq_of_lt sum,sub,combine,hb,forward_sub]

omit [DecidableEq V] [Fintype V] in
theorem stepForward_run (op : Instruction s h enc S e m k x y b)
    (code : h+4*(k+1)<radix P n) (room : d+N<radix P n) (src : a+k<radix P n)
    (prime : 2*p<radix P n) (base : Base n s) (r18 : s.reg 18=1+k)
    (r20 : s.reg 20=h) (r21 : s.reg 21=d) (r23 : s.reg 23=a) (r24 : s.reg 24=p)
    (val : s.mem (d+(enc y).val)=u.val) (lab : s.mem (a+k)=v.val) :
    ∃ t ≤ 21, ∃ z, Exec P X Y w stepForward s t z ∧ Stable s z 8 ∧
      z.mem (d+(enc x).val)=(combine u v b).val ∧ Frame s z (d+(enc x).val) 1 := by
  obtain ⟨q,eq,mq,sq,q8,q3,q4,q5⟩ := fetchForward_run P X Y w op code (by omega) base r20 r18
  obtain ⟨o,eo,mo,so,o3,o5,o6,o7⟩ := inputsForward_run P X Y (dropTape w 10) room src prime
    ((sq 21 (by decide)).trans r21) ((sq 23 (by decide)).trans r23) q3 q4 q8
    ((congrFun mq _).trans val) ((congrFun mq _).trans lab)
  have o24 := (so 24 (by decide)).trans ((sq 24 (by decide)).trans r24)
  obtain ⟨t,ht,l,el,ml,sl,l3,l6⟩ := combine_run P X Y (dropTape (dropTape w 10) 5)
    prime op.bit (base_eq (base_eq base sq) so) (o5.trans q5) o6 o7 o24
  have l24 := (sl 24 (by decide)).trans o24
  have l3' := l3.trans o3
  have lim := (combine u v b).val_lt.trans (by omega : p<radix P n)
  refine ⟨10+(5+(t+(1+1))),by omega,_,.seq eq (.seq eo (.seq el (.seq (.prim _) (.prim _)))),
    ?_,?_,?_⟩
  · intro j hj
    simp only [Prim.eval,Data.store,Data.write,show j≠6 by omega,if_false]
    exact (sl j (by omega)).trans ((so j hj).trans (sq j hj))
  · simp [Prim.eval,Data.write,Data.store,Op.eval,l24,l3',l6,Nat.mod_eq_of_lt lim]
  · intro j hj
    simp [Prim.eval,Data.write,Data.store,l3',show j≠d+(enc x).val by omega,ml,mo,mq]

end XYSort.RAM.UF
end

-- Solutions.UnionEval
section
namespace XYSort.RAM.UF
open MS Forest Finset
variable {N h k m d n a p b : ℕ} {s z : Data} {V I : Type} [DecidableEq V] [Fintype V]
  {enc : V ≃ Fin N} {e : ℕ → I → ℤ} {S : Forest.State V I}
  {U : Finset V} {x y : V} {j : ℕ} {l r : ℕ → V}
omit [DecidableEq V] [Fintype V] in
theorem Instruction.move (op : Instruction s h enc S e m j x y b)
    (mem : ∀ i, h ≤ i → i<h+4*(j+1) → z.mem i=s.mem i) :
    Instruction z h enc S e m j x y b := by
  have eq : ticket z h j=ticket s h j := mem _ (by unfold addr; omega) (by unfold addr; omega)
  refine ⟨?_,?_,?_,op.bit,by rw [eq]; exact op.bound,by rw [eq]; exact op.equation⟩
  · exact (mem _ (by unfold addr; omega) (by unfold addr; omega)).trans op.child
  · exact (mem _ (by unfold addr; omega) (by unfold addr; omega)).trans op.par
  · exact (mem _ (by unfold addr; omega) (by unfold addr; omega)).trans op.flag

variable [NeZero p] (P : Program) (X Y : Fin n → ℝ) (w : ℕ → Fin (radix P n))
set_option maxHeartbeats 1000000 in
theorem eval_general (pr : Built s h enc S e m k U)
    (val : V → ZMod p) (label : ℕ → ZMod p)
    (zero : ∀ x ∈ roots S, s.mem (d+(enc x).val)=(val x).val)
    (rule : ∀ j < k, ∀ {x y : V} {b : ℕ}, Instruction s h enc S e m j x y b →
      combine (val y) (label j) b=val x)
    (src : ∀ j < k, s.mem (a+j)=(label j).val)
    (code : h+4*k<radix P n) (room : d+N+1<radix P n) (fit : a+k<radix P n)
    (sep : Apart h (4*k) d N) (sep' : Apart a k d N)
    (prime : 2*p<radix P n) (base : Base n s)
    (r20 : s.reg 20=h) (r21 : s.reg 21=d) (r22 : s.reg 22=k)
    (r23 : s.reg 23=a) (r24 : s.reg 24=p) :
    ∃ t ≤ 24*k+3, ∃ z, Exec P X Y w evalPath s t z ∧ Stable s z 18 ∧ Frame s z d N ∧
      ∀ x ∈ U, z.mem (d+(enc x).val)=(val x).val := by
  let inv (i : ℕ) (v : Data) := Stable s v 18 ∧ Frame s v d N ∧
    ∃ T, Built s h enc S e m i T ∧ ∀ x ∈ T, v.mem (d+(enc x).val)=(val x).val
  let v := s.write (radix P n) 18 1
  have init : inv 0 v := by
    refine ⟨?_,fun _ _ => rfl,_,.start,zero⟩
    intro j hj; simp only [v,Data.write,if_neg (show j≠18 by omega)]
  have body (i : ℕ) (hi : i<k) (u : Data) (tape : ℕ → Fin (radix P n))
      (idx : u.reg 18=1+i) (last : u.reg 22=1+k-1) (one : u.reg 1=1) (iu : inv i u) :
      ∃ t z, Exec P X Y tape stepForward u t z ∧
        0 ≤ t ∧ t ≤ 21 ∧ z.reg 18=1+i ∧ z.reg 22=1+k-1 ∧ z.reg 1=1 ∧
        inv (i+1) (z.write (radix P n) 18 (1+i+1)) := by
    obtain ⟨su,mu,T,ou,valid⟩ := iu
    obtain ⟨R,pr'⟩ := pr.cut (j:=i+1) hi
    cases pr' with
    | @add _ T' x y b prev hx hy op =>
      have eq := ou.unique prev
      subst T'
      unfold Apart at sep sep'
      have opu := op.move (z:=u) (fun j hj hj' => mu j (by omega))
      have read : u.mem (a+i)=(label i).val := (mu _ (by omega)).trans (src i hi)
      obtain ⟨t,ht,z,ez,sz,cell,mz⟩ := stepForward_run P X Y tape opu
        (by omega) (by omega) (by omega) prime (base_eq base su) idx ((su 20 (by decide)).trans r20)
        ((su 21 (by decide)).trans r21) ((su 23 (by decide)).trans r23) ((su 24 (by decide)).trans r24)
        (valid y hy) read
      have lim := (enc x).isLt
      refine ⟨t,z,ez,by omega,ht,(sz 18 (by decide)).trans idx,(sz 22 (by decide)).trans last,
        (sz 1 (by decide)).trans one,?_,fun j hj => (mz j (by omega)).trans (mu j hj),
        _,.add prev hx hy op,?_⟩
      · intro j hj
        simp only [Data.write,if_neg (show j≠18 by omega)]
        exact (sz j (by omega)).trans (su j hj)
      · intro u hu
        change z.mem _=_
        rcases mem_insert.mp hu with he|he
        · subst u; rw [cell,rule i hi op]
        · have ne : (enc u).val≠(enc x).val :=
            fun he' => hx ((enc.injective (Fin.ext he')) ▸ he)
          exact (mz _ (by omega)).trans (valid u he)
  have count := pr.bound
  obtain ⟨t,z,ez,_,cost,_,_,_,sz,mz,T,oz,post⟩ :=
    exec_range_bounds (cur:=18) (last:=22) (one:=1) (base:=1) (m:=k) P X Y
      (dropTape w 1) v stepForward inv (fun _ => 0) (fun _ => 21)
      (by decide) (by decide) (by omega) (by omega) (Nat.mod_eq_of_lt (by omega))
      (by rw [init.1 22 (by decide),r22];omega)
      (init.1 1 (by decide) |>.trans base.2.1) init body
  rw [rangeCost_const] at cost
  exact ⟨1+t,by omega,z,.seq (.prim (.const 18 1)) ez,sz,mz,(oz.unique pr) ▸ post⟩

variable [Fintype I]
def dotMod (v : I → ZMod p) (row : I → ℤ) := ∑ i, (row i : ZMod p)*v i

omit [DecidableEq V] [Fintype V] in
theorem Instruction.evaluated (op : Instruction s h enc S e m j x y b) (v : I → ZMod p) :
    combine (dotMod v (S.pot y)) (dotMod v (e (ticket s h j))) b = dotMod v (S.pot x) := by
  by_cases he : b=1
  · rw [combine,if_pos he,dotMod,dotMod,dotMod,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    have eq := op.equation i
    rw [signed,if_pos he] at eq
    rw [←eq,Int.cast_sub]; ring
  · rw [combine,if_neg he,dotMod,dotMod,dotMod,←sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    have eq := op.equation i
    rw [signed,if_neg he] at eq
    rw [←neg_eq_iff_eq_neg.mpr eq,Int.cast_neg,Int.cast_sub]; ring

end XYSort.RAM.UF
end

-- Solutions.UnionSignals
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
open scoped Classical
variable {n M K q : ℕ} {s z : Data} {tag : Fin M → Fin (matchingCount n)}
  {P Q : Fin M → IndexPair n} {D : HeavyData n M K} {T : RoundTape n}
  {σ : Fin q ≃ ↥(sources D T)} {R : ℕ → Fin q → ℤ}
theorem bank_zero (A : Vertex n → Fin q → ℤ) (j : Fin q) : bank q A 0 j=0 := by
  simp [bank]

theorem bank_one (A : Vertex n → Fin q → ℤ) (i j : Fin q) :
    bank q A (i.val+1) j=if j=i then 1 else 0 := by
  rw [bank,if_pos (show i.val+1≤q from i.isLt)]
  simp [Fin.val_inj]

theorem bank_aux (A : Vertex n → Fin q → ℤ) (x : Vertex n) (j : Fin q) :
    bank q A (q+1+(Propose.enc n x).val) j=A x j := by
  have hx := (Propose.enc n x).isLt
  simp [bank,show ¬ q+1+(Propose.enc n x).val≤q by omega,hx]

section Aux
end Aux
end XYSort.RAM.Gap.OpMap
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

-- Solutions.PivotOracle
section
namespace XYSort.RAM.PJ
open XYSort.Signed MS Pivot.Project
def idx {n : ℕ} (i : Input n) := (if i.1 then n else 0)+i.2.val

def Protected (n : ℕ) (s z : Data) (a l : ℕ) :=
  ∀ k, k<100*n^5 ∨ 102*n^5≤k → k<a ∨ a+l≤k → z.mem k=s.mem k

def Vector {q p : ℕ} (s : Data) (a : ℕ) (v : Vec q (ZMod p)) :=
  ∀ i, s.mem (a+i.val)=(v i).val

def Values {n q p : ℕ} (s : Data) (a : ℕ)
    (Φ : Input n → Fin q → ℤ) (v : Vec q (ZMod p)) :=
  ∀ i : Input n, s.mem (a+idx i)=(UF.dotMod v (Φ i)).val

end XYSort.RAM.PJ
end

-- Solutions.UnionContribute
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
variable {n p b t x y : ℕ} {s z : Data} [NeZero p] {u v : ZMod p}
def applySign (b : ℕ) (v : ZMod p) := if b=1 then v else -v

structure Updated (s z : Data) (x w : ℕ) : Prop where
  cell : z.mem x=w
  rest : ∀ j, j≠x → z.mem j=s.mem j

variable (A : Program) (X Y : Fin n → ℝ) (w : ℕ → Fin (radix A n))
theorem plus_run {flag : ℕ} (prime : 2*p<radix A n) (bit : b≤1) (base : Base n s)
    (rf : s.reg flag=b) (r6 : s.reg 6=u.val) (r7 : s.reg 7=v.val) (r24 : s.reg 24=p) :
    ∃ t ≤ 4, ∃ z, Exec A X Y w (plus flag) s t z ∧ z.mem=s.mem ∧ Stable s z 6 ∧
      z.reg 6%p=(u+applySign b v).val := by
  have hu := u.val_lt
  have hv := v.val_lt
  by_cases hb : b=1
  · refine ⟨2,by decide,_,.ifTrue (by rw [rf,hb,base.2.1]) (.prim _),rfl,?_,?_⟩
    · intro j hj
      simp only [Prim.eval,Data.write,show j≠6 by omega,if_false]
    · simp [Prim.eval,Data.write,Op.eval,r6,r7,Nat.mod_eq_of_lt (by omega : u.val+v.val<radix A n),
        applySign,hb,ZMod.val_add]
  have sum : u.val+p<radix A n := by omega
  have sub : (u.val+p+radix A n-v.val)%radix A n=u.val+p-v.val := by
    rw [show u.val+p+radix A n-v.val=u.val+p-v.val+radix A n by omega,
      Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  refine ⟨4,by decide,_,.ifFalse (by rw [rf,base.2.1]; omega) (.seq (.prim _) (.prim _)),rfl,?_,?_⟩
  · intro j hj
    simp only [Prim.eval,Data.write,show j≠6 by omega,if_false]
  · simp [Prim.eval,Data.write,Op.eval,r6,r7,r24,Nat.mod_eq_of_lt sum,sub,applySign,hb,forward_sub,
      sub_eq_add_neg]

theorem addWord_run {dst src flag : ℕ} (cd : 7<dst) (cs : 7<src)
    (cf : flag=1 ∨ 7<flag) (prime : 2*p<radix A n) (bit : b≤1) (base : Base n s)
    (rd : s.reg dst=x) (rs : s.reg src=y) (rf : s.reg flag=b) (r24 : s.reg 24=p)
    (old : s.mem x=u.val) (value : s.mem y=v.val) :
    ∃ t ≤ 8, ∃ z, Exec A X Y w (addWord dst src flag) s t z ∧ Stable s z 7 ∧
      Updated s z x (u+applySign b v).val := by
  let m := calculate A X Y w s (readAdd dst src)
  have sm : Stable s m 7 := by
    intro j hj
    simp only [m,readAdd,calculate,Prim.eval,Data.write,show j≠6 by omega,show j≠7 by omega,if_false]
  have m6 : m.reg 6=u.val := by
    simp [m,readAdd,calculate,Prim.eval,Data.write,rd,old,
      Nat.mod_eq_of_lt (u.val_lt.trans (by omega : p<radix A n))]
  have m7 : m.reg 7=v.val := by
    simp [m,readAdd,calculate,Prim.eval,Data.write,show src≠6 by omega,rs,value,
      Nat.mod_eq_of_lt (v.val_lt.trans (by omega : p<radix A n))]
  obtain ⟨t,ht,r,er,mr,sr,r6⟩ := plus_run A X Y (dropTape w 2) prime bit (base_eq base sm)
    ((sm flag (by omega)).trans rf) m6 m7 ((sm 24 (by decide)).trans r24)
  have r24' := (sr 24 (by decide)).trans ((sm 24 (by decide)).trans r24)
  have dr := (sr dst (by omega)).trans ((sm dst (by omega)).trans rd)
  have lim := (u+applySign b v).val_lt.trans (by omega : p<radix A n)
  refine ⟨2+(t+(1+1)),by omega,_,.seq (straight_exec A X Y _ w s)
    (.seq er (.seq (.prim _) (.prim _))),?_,?_,?_⟩
  · intro j hj
    simp only [Prim.eval,Data.store,Data.write,show j≠6 by omega,if_false]
    exact (sr j (by omega)).trans (sm j hj)
  · simp [Prim.eval,Data.write,Data.store,Op.eval,r24',r6,Nat.mod_eq_of_lt lim,show dst≠6 by omega,dr]
  · intro j hj
    simp only [Prim.eval,Data.write,Data.store,show dst≠6 by omega,if_false,dr,if_neg hj]
    exact congrFun mr _

theorem dot_packet {q : ℕ} (w : Fin q → ZMod p) {R : ℕ → Fin q → ℤ}
    {f : Fin q → ℤ} {a c : ℕ} (ok : Packet n R f x y a c) :
    dotMod w f=applySign a (dotMod w (R x))+applySign c (dotMod w (R y)) := by
  have sign (b : ℕ) (row : Fin q → ℤ) :
      applySign b (dotMod w row)=∑ i, ((signed b (row i) : ℤ) : ZMod p)*w i := by
    by_cases eq : b=1 <;> simp [signed,applySign,eq,dotMod,sum_neg_distrib]
  rw [sign,sign,←sum_add_distrib,dotMod]
  apply sum_congr rfl; intro j _
  rw [ok.2.2.2.2,Int.cast_add,add_mul]

end XYSort.RAM.Gap.OpMap
end

-- Solutions.UnionLoop
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
variable {n p b t x y a h k q j : ℕ} {s z : Data} {cmd : Cmd}
  {R F : ℕ → Fin q → ℤ}
def Kept (s z : Data) := ∀ j, j<2 ∨ j=9 ∨ 15<j ∧ j≠18 → z.reg j=s.reg j

theorem Kept.base (h : Kept s z) (base : Base n s) : Base n z :=
  base_eq (k:=18) base (fun i hi => h i (by omega))

variable (A : Program) (X Y : Fin n → ℝ) (w : ℕ → Fin (radix A n))
theorem loopOver_run {lim : ℕ} (cost : ℕ) (diff : 18<lim) (base : Base n s)
    (fit : k+1<radix A n) (stop : s.reg lim=k) (inv : ℕ → (ℕ → ℕ) → Prop)
    (init : inv 0 s.mem)
    (step : ∀ j<k, ∀ (u : Data) (tape : ℕ → Fin (radix A n)), Kept s u →
      u.reg 18=1+j → inv j u.mem → ∃ t ≤ cost, ∃ z, Exec A X Y tape cmd u t z ∧
        Stable u z 15 ∧ inv (j+1) z.mem) :
    ∃ t ≤ (cost+3)*k+3, ∃ z, Exec A X Y w (loopOver lim cmd) s t z ∧
      Kept s z ∧ inv k z.mem := by
  let pred (i : ℕ) (v : Data) := Kept s v ∧ inv i v.mem
  let v := s.write (radix A n) 18 1
  have iv : pred 0 v := by
    refine ⟨?_,init⟩
    intro i hi;simp only [v,Data.write,if_neg (show i≠18 by omega)]
  have body (i : ℕ) (hi : i<k) (u : Data) (tape : ℕ → Fin (radix A n))
      (idx : u.reg 18=1+i) (last : u.reg lim=1+k-1) (one : u.reg 1=1) (iu : pred i u) :
      ∃ t z, Exec A X Y tape cmd u t z ∧
        0 ≤ t ∧ t ≤ cost ∧ z.reg 18=1+i ∧ z.reg lim=1+k-1 ∧ z.reg 1=1 ∧
        pred (i+1) (z.write (radix A n) 18 (1+i+1)) := by
    obtain ⟨t,ht,z,ez,sz,post⟩ := step i hi u tape iu.1 idx iu.2
    refine ⟨t,z,ez,by omega,ht,(sz 18 (by decide)).trans idx,(sz lim (by omega)).trans last,
      (sz 1 (by decide)).trans one,?_,post⟩
    intro j hj
    simp only [Data.write,if_neg (show j≠18 by omega)]
    exact (sz j (by omega)).trans (iu.1 j hj)
  obtain ⟨t,z,ez,_,charge,_,_,_,post⟩ :=
    exec_range_bounds (cur:=18) (last:=lim) (one:=1) (base:=1) (m:=k) A X Y
      (dropTape w 1) v cmd pred (fun _ => 0) (fun _ => cost)
      (by omega) (by decide) (by omega) (by omega) (Nat.mod_eq_of_lt (by omega))
      (by rw [iv.1 lim (by omega),stop];omega)
      (iv.1 1 (by decide) |>.trans base.2.1) iv body
  rw [rangeCost_const] at charge
  exact ⟨1+t,by omega,z,.seq (.prim (.const 18 1)) ez,post⟩

structure RegPacket (z : Data) (x y a b t : ℕ) : Prop where
  left : z.reg 11=x
  right : z.reg 12=y
  u : z.reg 13=a
  v : z.reg 14=b
  out : z.reg 15=t

theorem readPacket_run {x y u v : ℕ} (base : Base n s) (code : h+4*(j+1)<radix A n)
    (fit : a+j<radix A n) (room : b+q+4*n<radix A n)
    (r18 : s.reg 18=1+j) (r19 : s.reg 19=h) (r23 : s.reg 23=a) (r25 : s.reg 25=b)
    (op : Packet n R (F j) x y u v)
    (rx : s.mem (addr h j)=x) (ry : s.mem (addr h j+1)=y)
    (ru : s.mem (addr h j+2)=u) (rv : s.mem (addr h j+3)=v) :
    ∃ z, Exec A X Y w (straight readPacket) s 14 z ∧ z.mem=s.mem ∧ Stable s z 15 ∧
      RegPacket z (b+x) (b+y) u v (a+j) := by
  obtain ⟨hx,hy,hu,hv,_⟩ := op
  have sub : (1+j+radix A n-1)%radix A n=j := by
    rw [show 1+j+radix A n-1=j+radix A n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  have f₁ : 4<radix A n := by omega
  have f₂ : 4*j<radix A n := by omega
  have f₃ : h+4*j<radix A n := by omega
  have f₄ : h+4*j+1<radix A n := by omega
  have f₅ : h+4*j+1+1<radix A n := by omega
  have f₆ : h+4*j+1+1+1<radix A n := by omega
  have f₇ : x<radix A n := by omega
  have f₈ : y<radix A n := by omega
  have f₉ : u<radix A n := by omega
  have f₁₀ : v<radix A n := by omega
  have f₁₁ : b+x<radix A n := by omega
  have f₁₂ : b+y<radix A n := by omega
  change s.mem (addr h j+1+1)=u at ru
  change s.mem (addr h j+1+1+1)=v at rv
  unfold addr at rx ry ru rv
  refine ⟨_,straight_exec A X Y _ w s,rfl,?_,?_⟩
  · intro i hi; simp only [readPacket,calculate,Prim.eval,Data.write,
      show i≠2 by omega,show i≠11 by omega,show i≠12 by omega,show i≠13 by omega,
      show i≠14 by omega,show i≠15 by omega,if_false]
  constructor <;> simp (config:={decide:=true}) only [readPacket,calculate,Prim.eval,Data.write,Op.eval,
    if_true,if_false,r18,r19,r23,r25,base.2.1,sub,rx,ry,ru,rv,
    Nat.mod_eq_of_lt f₁,Nat.mod_eq_of_lt f₂,Nat.mod_eq_of_lt f₃,
    Nat.mod_eq_of_lt f₄,Nat.mod_eq_of_lt f₅,Nat.mod_eq_of_lt f₆,Nat.mod_eq_of_lt f₇,
    Nat.mod_eq_of_lt f₈,Nat.mod_eq_of_lt f₉,Nat.mod_eq_of_lt f₁₀,Nat.mod_eq_of_lt f₁₁,
    Nat.mod_eq_of_lt f₁₂,Nat.mod_eq_of_lt fit]

end XYSort.RAM.Gap.OpMap
end

-- Solutions.UnionGather
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
variable {n p b t x y a h k q j : ℕ} {s z : Data} {cmd : Cmd}
  {R F : ℕ → Fin q → ℤ} [NeZero p] {v : Fin q → ZMod p}
def Values (s : Data) (b n : ℕ) (R : ℕ → Fin q → ℤ) (v : Fin q → ZMod p) :=
  ∀ i ≤ q+4*n, s.mem (b+i)=(dotMod v (R i)).val

variable (A : Program) (X Y : Fin n → ℝ) (w : ℕ → Fin (radix A n))
set_option maxHeartbeats 700000 in
theorem gather_run (base : Base n s) (code : h+4*k<radix A n)
    (fit : a+k<radix A n) (room : b+q+4*n<radix A n) (sep : b+q+4*n<a)
    (r18 : s.reg 18=1+j) (r19 : s.reg 19=h) (r23 : s.reg 23=a) (r25 : s.reg 25=b)
    (r24 : s.reg 24=p) (prime : 2*p<radix A n) (pack : Packets s n h k R F)
    (values : Values s b n R v) (hj : j<k) (blank : s.mem (a+j)=0) :
    ∃ t ≤ 30, ∃ z, Exec A X Y w gather s t z ∧ Stable s z 15 ∧
      Updated s z (a+j) (dotMod v (F j)).val := by
  have op := pack j hj
  obtain ⟨u,eu,mu,su,ptr⟩ := readPacket_run A X Y w base
    (by omega) (by omega) room r18 r19 r23 r25 op rfl rfl rfl rfl
  have bu := base_eq base su
  have u24 := (su 24 (by decide)).trans r24
  have init : u.mem (a+j)=(0:ZMod p).val := by rw [mu,blank,ZMod.val_zero]
  obtain ⟨t,ht,l,el,sl,ul⟩ := addWord_run A X Y (dropTape w 14)
    (by decide) (by decide) (by decide) prime op.2.2.1 bu ptr.out ptr.left ptr.u u24
    init ((congrFun mu _).trans (values _ op.1))
  have my := op.2.1
  have cell := (ul.rest (b+s.mem (addr h j+1)) (by omega)).trans
    ((congrFun mu _).trans (values _ my))
  obtain ⟨r,hr,z,ez,sz,uz⟩ := addWord_run A X Y (dropTape (dropTape w 14) t)
    (by decide : 7<15) (by decide : 7<12) (by decide : 14=1 ∨ 7<14)
    prime op.2.2.2.1 (base_eq bu sl)
    ((sl 15 (by decide)).trans ptr.out) ((sl 12 (by decide)).trans ptr.right)
    ((sl 14 (by decide)).trans ptr.v) ((sl 24 (by decide)).trans u24) ul.cell cell
  refine ⟨14+(t+r),by omega,z,.seq eu (.seq el ez),
    fun i hi => (sz i (by omega)).trans ((sl i (by omega)).trans (su i hi)),?_,?_⟩
  · rw [uz.cell,dot_packet v op,zero_add]
  · intro i hi;exact (uz.rest i hi).trans ((ul.rest i hi).trans (congrFun mu _))

set_option maxHeartbeats 750000 in
theorem gatherAll_run (base : Base n s) (code : h+4*k+1<radix A n)
    (fit : a+k<radix A n) (room : b+q+4*n<radix A n)
    (sep : b+q+4*n<a) (sepc : Apart h (4*k) a k)
    (r19 : s.reg 19=h) (r22 : s.reg 22=k) (r23 : s.reg 23=a) (r25 : s.reg 25=b)
    (r24 : s.reg 24=p) (prime : 2*p<radix A n) (pack : Packets s n h k R F)
    (values : Values s b n R v) (blank : ∀ i<k, s.mem (a+i)=0) :
    ∃ t ≤ 33*k+3, ∃ z, Exec A X Y w (loopOver 22 gather) s t z ∧ Kept s z ∧
      Frame s z a k ∧ ∀ j<k, z.mem (a+j)=(dotMod v (F j)).val := by
  let inv (i : ℕ) (mem : ℕ → ℕ) := (∀ j, j<a ∨ a+i≤j → mem j=s.mem j) ∧
    ∀ j < i, mem (a+j)=(dotMod v (F j)).val
  have init : inv 0 s.mem := ⟨fun _ _ => rfl,fun _ hi => by omega⟩
  have body (i : ℕ) (hi : i<k) (u : Data) (tape : ℕ → Fin (radix A n))
      (su : Kept s u) (idx : u.reg 18=1+i) (iu : inv i u.mem) :
      ∃ t ≤ 30, ∃ z, Exec A X Y tape gather u t z ∧ Stable u z 15 ∧ inv (i+1) z.mem := by
    obtain ⟨mu,vu⟩ := iu
    unfold Apart at sepc
    have pu := pack.move (z:=u) (fun j _ _ => mu j (by omega))
    have vals : Values u b n R v := fun j hj => (mu _ (by omega)).trans (values j hj)
    obtain ⟨t,ht,z,ez,sz,post⟩ := gather_run A X Y tape (su.base base)
      (by omega) fit room sep idx ((su 19 (by decide)).trans r19)
      ((su 23 (by decide)).trans r23) ((su 25 (by decide)).trans r25)
      ((su 24 (by decide)).trans r24) prime pu vals hi ((mu _ (by omega)).trans (blank i hi))
    refine ⟨t,ht,z,ez,sz,fun j hj => (post.rest j (by omega)).trans (mu j (by omega)),?_⟩
    intro j hj
    by_cases eq : j=i
    · subst j;exact post.cell
    · exact (post.rest _ (by omega)).trans (vu _ (by omega))
  exact loopOver_run A X Y w 30 (by decide) base (by omega) r22 inv init body

set_option maxHeartbeats 800000 in
theorem layer_run {G : Vertex n → Fin q → ℤ} {d : ℕ}
    (layer : Layer s h R G) (vals : Values s b n R v)
    (base : Base n s) (prime : 2*p<radix A n)
    (code : h+32*n+1<radix A n) (room : d+8*n+1<radix A n)
    (sep : b+q+1≤d) (apart : Apart h (32*n+1) d (8*n))
    (r19 : s.reg 19=packetBase n h) (r20 : s.reg 20=h) (r21 : s.reg 21=d)
    (r22 : s.reg 22=s.mem (sizePtr n h)) (r23 : s.reg 23=d+4*n)
    (r24 : s.reg 24=p) (r25 : s.reg 25=b) (blank : ∀ i < 8*n, s.mem (d+i)=0) :
    ∃ t ≤ 228*n+6, ∃ z, Exec A X Y w (.seq (loopOver 22 gather) evalPath) s t z ∧
      Stable s z 18 ∧ Frame s z d (8*n) ∧
      ∀ x, z.mem (d+(Propose.enc n x).val)=(dotMod v (G x)).val := by
  obtain ⟨S,F,m,k,eq,zero,count,pr,pack⟩ := layer
  have lim := pr.bound
  have size := r22.trans count
  unfold Apart at apart
  obtain ⟨t,ht,u,eu,su,mu,src⟩ := gatherAll_run A X Y w base
    (by unfold packetBase;omega) (by omega) (by omega) (by omega)
    (by unfold packetBase Apart;omega) r19 size r23 r25 r24 prime pack vals
    (fun i hi => by rw [Nat.add_assoc];exact blank _ (by omega))
  have pru := pr.move (z:=u) (fun i hi hi' => mu i (by omega))
  have init : ∀ x ∈ roots S, u.mem (d+(Propose.enc n x).val)=(dotMod v (S.pot x)).val := by
    intro x hx
    have lt := (Propose.enc n x).isLt
    rw [mu _ (by omega),blank _ (by omega)]
    simp [dotMod,zero x hx]
  obtain ⟨r,hr,z,ez,sz,mz,res⟩ := eval_general A X Y (dropTape w t) pru
    (fun x => dotMod v (S.pot x)) (fun j => dotMod v (F (ticket s h j))) init
    (by
      intro i hi x y b op
      have same : ticket s h i=ticket u h i := (mu _ (by unfold addr;omega)).symm
      rw [same];exact op.evaluated v)
    src (by omega) (by omega) (by omega) (by unfold Apart;omega) (by unfold Apart;omega)
    prime (su.base base) ((su 20 (by decide)).trans r20) ((su 21 (by decide)).trans r21)
    ((su 22 (by decide)).trans size) ((su 23 (by decide)).trans r23) ((su 24 (by decide)).trans r24)
  exact ⟨t+r,by omega,z,.seq eu ez,fun i hi => (sz i hi).trans (su i (by omega)),
    fun i hi => (mz i (by omega)).trans (mu i (by omega)),fun x => by rw [←eq];exact res x (mem_univ _)⟩

end XYSort.RAM.Gap.OpMap
end

-- Solutions.UnionRegisters
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
variable {n p q a h k d : ℕ} {s z : Data}
def workspace (n : ℕ) := 100*n^5+32*n+1

def auxDest (n q : ℕ) := workspace n+q+1

def mainDest (n q : ℕ) := auxDest n q+8*n

def slots (n q : ℕ) := q+1+16*n

def Wide (n q cap : ℕ) :=
  200≤n ∧ 30*n≤n^2 ∧ 30*n^2≤n^3 ∧ 30*n^3≤n^4 ∧ 30*n^4≤n^5 ∧ 102*n^5<cap ∧ q≤6*n^2

theorem wide_of {B : ℕ} (hn : 200≤n) (hq : q≤6*n^2) (hb : n^6<B) : Wide n q B := by
  obtain ⟨a,b,c,d,e⟩ := Batch.spaces (by omega : 30≤n)
  have f : 102*n^5≤n^6 := by rw [show n^6=n*n^5 by ring];exact Nat.mul_le_mul_right _ (by omega)
  exact ⟨hn,a,b,c,d,f.trans_lt hb,hq⟩

structure Loc (n q p a d : ℕ) (s : Data) : Prop where
  base : Base n s
  h₀ : s.reg 50=100*n^5
  h₁ : s.reg 51=101*n^5
  b : s.reg 52=workspace n
  d₀ : s.reg 53=auxDest n q
  d₁ : s.reg 54=mainDest n q
  len : s.reg 55=4*n
  count : s.reg 56=slots n q
  half : s.reg 57=2*n
  prime : s.reg 60=p
  dim : s.reg 61=q
  vec : s.reg 62=a
  src : s.reg 63=d

theorem Loc.move {m : ℕ} (loc : Loc n q p a d s) (st : Stable s z m) (lim : m<50) :
    Loc n q p a d z := by
  have b := base_eq loc.base st
  obtain ⟨_,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12⟩ := loc
  constructor
  · exact b
  all_goals rw [st _ (by omega)];assumption

def codeAt (n : ℕ) (aux : Bool) := if aux then 100*n^5 else 101*n^5

def destAt (n q : ℕ) (aux : Bool) := if aux then auxDest n q else mainDest n q

variable (A : Program) (X Y : Fin n → ℝ) (w : ℕ → Fin (radix A n))
set_option maxHeartbeats 1100000 in
theorem regs_run (wide : Wide n q (radix A n)) (base : Base n s)
    (rp : s.reg 60=p) (rq : s.reg 61=q) (ra : s.reg 62=a) (rd : s.reg 63=d) :
    ∃ z, Exec A X Y w (straight regsOps) s 19 z ∧ z.mem=s.mem ∧ Stable s z 57 ∧ Loc n q p a d z := by
  obtain ⟨a₀,a₁,a₂,a₃,a₄,a₅,a₆⟩ := wide
  have f₁ : n^2<radix A n := by omega
  have f₂ : n^4<radix A n := by omega
  have f₃ : n^5<radix A n := by omega
  have f₄ : 100<radix A n := by omega
  have f₅ : 100*n^5<radix A n := by omega
  have f₆ : 100*n^5+n^5<radix A n := by omega
  have f₇ : 32<radix A n := by omega
  have f₈ : 32*n<radix A n := by omega
  have f₉ : 100*n^5+32*n<radix A n := by omega
  have f₁₀ : 100*n^5+32*n+1<radix A n := by omega
  have f₁₁ : 100*n^5+32*n+1+q<radix A n := by omega
  have f₁₂ : 100*n^5+32*n+1+q+1<radix A n := by omega
  have f₁₃ : 2*n<radix A n := by omega
  have f₁₄ : 4*n<radix A n := by omega
  have f₁₅ : 8*n<radix A n := by omega
  have f₁₆ : 100*n^5+32*n+1+q+1+8*n<radix A n := by omega
  have f₁₇ : 16*n<radix A n := by omega
  have f₁₈ : q+1<radix A n := by omega
  have f₁₉ : q+1+16*n<radix A n := by omega
  refine ⟨_,straight_exec A X Y _ w s,rfl,?_,⟨⟨base.1,base.2.1,base.2.2⟩,?_,?_,?_,?_,?_,
    ?_,?_,?_,rp,rq,ra,rd⟩⟩
  · intro j hj; simp only [regsOps,calculate,Prim.eval,Data.write,
      show j≠2 by omega,show j≠3 by omega,show j≠50 by omega,show j≠51 by omega,
      show j≠52 by omega,show j≠53 by omega,show j≠54 by omega,show j≠55 by omega,
      show j≠56 by omega,show j≠57 by omega,if_false]
  all_goals simp (config:={decide:=true}) only [regsOps,calculate,Prim.eval,Data.write,Op.eval,
    if_true,if_false,rq,base.1,base.2.1,workspace,mainDest,auxDest,slots,
    show n*n=n^2 by ring,show n^2*n^2=n^4 by ring,show n^4*n=n^5 by ring,
    show n+n=2*n by omega,show 2*n+2*n=4*n by omega,show 4*n+4*n=8*n by omega,show 8*n+8*n=16*n by omega,
    Nat.mod_eq_of_lt f₁,Nat.mod_eq_of_lt f₂,Nat.mod_eq_of_lt f₃,Nat.mod_eq_of_lt f₄,
    Nat.mod_eq_of_lt f₅,Nat.mod_eq_of_lt f₆,Nat.mod_eq_of_lt f₇,Nat.mod_eq_of_lt f₈,
    Nat.mod_eq_of_lt f₉,Nat.mod_eq_of_lt f₁₀,Nat.mod_eq_of_lt f₁₁,Nat.mod_eq_of_lt f₁₂,
    Nat.mod_eq_of_lt f₁₃,Nat.mod_eq_of_lt f₁₄,Nat.mod_eq_of_lt f₁₅,Nat.mod_eq_of_lt f₁₆,
    Nat.mod_eq_of_lt f₁₇,Nat.mod_eq_of_lt f₁₈,Nat.mod_eq_of_lt f₁₉]
  all_goals omega

theorem select_run (wide : Wide n q (radix A n)) (loc : Loc n q p a d s)
    (prime : 2*p<radix A n) (aux : Bool)
    (count : s.mem (sizePtr n (codeAt n aux))≤4*n) :
    ∃ z, Exec A X Y w (straight (selectOps aux)) s 10 z ∧ z.mem=s.mem ∧ Stable s z 25 ∧
      z.reg 19=packetBase n (codeAt n aux) ∧ z.reg 20=codeAt n aux ∧ z.reg 21=destAt n q aux ∧
      z.reg 22=s.mem (sizePtr n (codeAt n aux)) ∧ z.reg 23=destAt n q aux+4*n ∧
      z.reg 24=p ∧ z.reg 25=workspace n := by
  let x := codeAt n aux
  let y := destAt n q aux
  obtain ⟨a₀,a₁,a₂,a₃,a₄,a₅,a₆⟩ := wide
  have xr : s.reg (if aux then 50 else 51)=x := by cases aux;exact loc.h₁;exact loc.h₀
  have yr : s.reg (if aux then 53 else 54)=y := by cases aux;exact loc.d₁;exact loc.d₀
  have xl : x≤101*n^5 := by unfold x codeAt; split <;> omega
  have yl : y≤101*n^5 := by unfold y destAt mainDest auxDest workspace;split <;>omega
  have f₁ : x<radix A n := by omega
  have f₂ : y<radix A n := by omega
  have f₃ : y+4*n<radix A n := by omega
  have f₄ : p<radix A n := by omega
  have f₅ : workspace n<radix A n := by unfold workspace;omega
  have f₆ : 16<radix A n := by omega
  have f₇ : 16*n<radix A n := by omega
  have f₈ : x+16*n<radix A n := by omega
  have f₉ : x+16*n+16*n<radix A n := by omega
  have eq : x+16*n+16*n=sizePtr n x := by unfold sizePtr;omega
  rw [eq] at f₉
  have f₁₀ : s.mem (sizePtr n x)<radix A n := count.trans_lt (by omega)
  refine ⟨_,straight_exec A X Y _ w s,rfl,?_,?_⟩
  · intro j hj; simp only [selectOps,calculate,Prim.eval,Data.write,show j≠2 by omega,
      show j≠19 by omega,show j≠20 by omega,show j≠21 by omega,show j≠22 by omega,
      show j≠23 by omega,show j≠24 by omega,show j≠25 by omega,if_false]
  have xy : (if aux then 53 else 54) ≠ (20:ℕ) := by split <;> decide
  simp (config:={decide:=true}) only [selectOps,calculate,Prim.eval,Data.write,Op.eval,
    if_true,if_false,if_neg xy,xr,yr,loc.prime,loc.len,loc.b,loc.base.1,loc.base.2.2,add_zero,packetBase,
    Nat.mod_eq_of_lt f₁,Nat.mod_eq_of_lt f₂,Nat.mod_eq_of_lt f₃,Nat.mod_eq_of_lt f₄,
    Nat.mod_eq_of_lt f₅,Nat.mod_eq_of_lt f₆,Nat.mod_eq_of_lt f₇,Nat.mod_eq_of_lt f₈,
    Nat.mod_eq_of_lt f₉,eq,Nat.mod_eq_of_lt f₁₀,and_self,true_and,and_true]
  <;> simp only [x,y,and_self,and_true,true_and]

end XYSort.RAM.Gap.OpMap
end

-- Solutions.UnionWrite
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
variable {n p q a h k d r j : ℕ} {s z : Data} {cmd : Cmd}
variable (A : Program) (X Y : Fin n → ℝ) (w : ℕ → Fin (radix A n))
theorem writeAll (cost : ℕ) (diff : 18<r) (base : Base n s)
    (fit : k+1<radix A n) (stop : s.reg r=k) (f : ℕ → ℕ)
    (step : ∀ j<k, ∀ (u : Data) (tape : ℕ → Fin (radix A n)), Kept s u →
      u.reg 18=1+j → Frame s u a j →
      ∃ t ≤ cost, ∃ z, Exec A X Y tape cmd u t z ∧ Stable u z 15 ∧ Updated u z (a+j) (f j)) :
    ∃ t ≤ (cost+3)*k+3, ∃ z, Exec A X Y w (loopOver r cmd) s t z ∧
      Kept s z ∧ Frame s z a k ∧ ∀ j < k, z.mem (a+j)=f j := by
  let inv (i : ℕ) (mem : ℕ → ℕ) := (∀ j, j<a ∨ a+i≤j → mem j=s.mem j) ∧
    ∀ j < i, mem (a+j)=f j
  apply loopOver_run A X Y w cost diff base fit stop inv ⟨fun _ _ => rfl,fun _ hi => by omega⟩
  intro i hi u tape su idx hu
  obtain ⟨t,ht,z,ez,sz,upd⟩ := step i hi u tape su idx hu.1
  refine ⟨t,ht,z,ez,sz,fun j hj => (upd.rest j (by omega)).trans (hu.1 j (by omega)),?_⟩
  intro j hj
  by_cases eq : j=i
  · subst j;exact upd.cell
  · exact (upd.rest _ (by omega)).trans (hu.2 _ (by omega))

theorem clean_run (wide : Wide n q (radix A n)) (loc : Loc n q p a d s) :
    ∃ t ≤ 6*slots n q+3, ∃ z, Exec A X Y w clean s t z ∧
      Stable s z 18 ∧ Frame s z (workspace n) (slots n q) ∧
      ∀ j < slots n q, z.mem (workspace n+j)=0 := by
  obtain ⟨a₀,a₁,a₂,a₃,a₄,a₅,a₆⟩ := wide
  have action (j : ℕ) (hj : j<slots n q) (u : Data) (tape : ℕ → Fin (radix A n))
      (su : Kept s u) (idx : u.reg 18=1+j) (_ : Frame s u (workspace n) j) :
      ∃ t ≤ 3, ∃ z, Exec A X Y tape (straight zeroOp) u t z ∧ Stable u z 15 ∧
        Updated u z (workspace n+j) 0 := by
    unfold slots at hj
    have sub : (1+j+radix A n-1)%radix A n=j := by
      rw [show 1+j+radix A n-1=j+radix A n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    have fit : workspace n+j<radix A n := by unfold workspace;omega
    have u1 := (su 1 (by decide)).trans loc.base.2.1
    have u9 := (su 9 (by decide)).trans loc.base.2.2
    have u52 := (su 52 (by decide)).trans loc.b
    refine ⟨3,le_rfl,_,straight_exec A X Y _ tape u,?_,?_,?_⟩
    · intro i hi; simp only [zeroOp,calculate,Prim.eval,Data.write,Data.store,show i≠2 by omega,if_false]
    · simp [zeroOp,calculate,Prim.eval,Data.write,Data.store,Op.eval,idx,u52,u1,u9,sub,Nat.mod_eq_of_lt fit]
    · intro i hi
      simp [zeroOp,calculate,Prim.eval,Data.write,Data.store,Op.eval,idx,u52,u1,sub,Nat.mod_eq_of_lt fit,hi]
  obtain ⟨t,ht,z,ez,sz,post⟩ := writeAll A X Y w 3 (by decide) loc.base
    (by unfold slots;omega) loc.count (fun _ => 0) action
  exact ⟨t,ht,z,ez,fun i hi => sz i (by omega),post⟩

theorem transfer_step (base : Base n s) (back : Bool) (ra : s.reg 62=a) (rb : s.reg 52=h)
    (idx : s.reg 18=1+j) (fa : a+j<radix A n) (fb : h+1+j<radix A n)
    (read : s.mem ((if back then h+1 else a)+j)<radix A n) :
    ∃ z, Exec A X Y w (straight (copyOp back)) s 5 z ∧ Stable s z 15 ∧
      Updated s z ((if back then a else h+1)+j) (s.mem ((if back then h+1 else a)+j)) := by
  have sub : (1+j+radix A n-1)%radix A n=j := by
    rw [show 1+j+radix A n-1=j+radix A n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  have eq : h+(1+j)=h+1+j := by omega
  refine ⟨_,straight_exec A X Y _ w s,?_,?_,?_⟩
  · intro i hi
    simp only [copyOp,calculate,Prim.eval,Data.write,Data.store,show i≠2 by omega,
      show i≠3 by omega,show i≠4 by omega,if_false]
  · cases back <;> simp only [if_true,if_false,Bool.false_eq_true] at read <;>
      simp [copyOp,calculate,Prim.eval,Data.write,Data.store,Op.eval,idx,ra,rb,base.2.1,sub,eq,
        Nat.mod_eq_of_lt fa,Nat.mod_eq_of_lt fb,Nat.mod_eq_of_lt read]
  · intro i hi
    cases back <;> simp only [if_true,if_false,Bool.false_eq_true] at hi <;>
      simp [copyOp,calculate,Prim.eval,Data.write,Data.store,Op.eval,idx,ra,rb,base.2.1,sub,eq,
        Nat.mod_eq_of_lt fa,Nat.mod_eq_of_lt fb,hi]

end XYSort.RAM.Gap.OpMap
end

-- Solutions.UnionOutput
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
variable {n p q a h k d r j : ℕ} {s z : Data} {G : Vertex n → Fin q → ℤ}
theorem cover_idx (hj : j<2*n) : ∃ x : Signed.Input n, PJ.idx x=j := by
  by_cases lt : j<n
  · exact ⟨(false,⟨j,lt⟩),by simp [PJ.idx]⟩
  · exact ⟨(true,⟨j-n,by omega⟩),by simp [PJ.idx];omega⟩

theorem idx_bound (x : Signed.Input n) : PJ.idx x<2*n := by
  have := x.2.isLt
  unfold PJ.idx;split <;> omega

theorem pos_code (x : Signed.Input n) : (Propose.enc n (false,x)).val=PJ.idx x := by
  simp [Propose.enc_val,PJ.idx]

theorem neg_code (x : Signed.Input n) : (Propose.enc n (true,x)).val=PJ.idx x+2*n := rfl

variable [NeZero p] {v : Fin q → ZMod p}
def Pot (s : Data) (b : ℕ) (G : Vertex n → Fin q → ℤ) (v : Fin q → ZMod p) :=
  ∀ x, s.mem (b+(Propose.enc n x).val)=(dotMod v (G x)).val

omit [NeZero p] in
theorem dot_sub (v : Fin q → ZMod p) (f g : Fin q → ℤ) :
    dotMod v (f-g)=dotMod v f-dotMod v g := by simp [dotMod,sub_mul,sum_sub_distrib]

variable (A : Program) (X Y : Fin n → ℝ) (w : ℕ → Fin (radix A n))
theorem takeDiff_run (loc : Loc n q p a d s) (prime : 2*p<radix A n)
    (fit : mainDest n q+4*n<radix A n) (top : d+2*n<radix A n)
    (x : Signed.Input n) (idx : s.reg 18=1+PJ.idx x)
    (pot : Pot s (mainDest n q) G v) :
    ∃ z, Exec A X Y w (straight takeDiff) s 10 z ∧ Stable s z 15 ∧
      Updated s z (d+PJ.idx x) (dotMod v (output G x)).val := by
  let j := PJ.idx x
  let b := mainDest n q
  let u := dotMod v (G (false,x))
  let y := dotMod v (G (true,x))
  have gt := u.val_lt
  have lt := y.val_lt
  have hb := idx_bound x
  have read : s.mem (b+j)=u.val := by simpa [pos_code] using pot (false,x)
  have read' : s.mem (b+j+2*n)=y.val := by simpa [neg_code,Nat.add_assoc] using pot (true,x)
  have sub : (1+j+radix A n-1)%radix A n=j := by
    rw [show 1+j+radix A n-1=j+radix A n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by unfold j;omega)]
  have f₁ : b+j<radix A n := by unfold b j;omega
  have f₂ : b+j+2*n<radix A n := by unfold b j;omega
  have f₃ : u.val<radix A n := by omega
  have f₄ : y.val<radix A n := by omega
  have f₅ : u.val+p<radix A n := by omega
  have f₆ : (u.val+p+radix A n-y.val)%radix A n=u.val+p-y.val := by
    rw [show u.val+p+radix A n-y.val=u.val+p-y.val+radix A n by omega,
      Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  have f₇ := (u-y).val_lt.trans (by omega : p<radix A n)
  have f₈ : d+j<radix A n := by unfold j;omega
  change s.reg 18=1+j at idx
  have start : s.reg 54=b := loc.d₁
  refine ⟨_,straight_exec A X Y _ w s,?_,?_,?_⟩
  · intro i hi; simp only [takeDiff,calculate,Prim.eval,Data.write,Data.store,
      show i≠2 by omega,show i≠3 by omega,show i≠4 by omega,show i≠5 by omega,
      show i≠6 by omega,if_false]
  · rw [output,dot_sub]
    change _ = (u-y).val
    simp (config:={decide:=true}) only [takeDiff,calculate,Prim.eval,Data.write,Data.store,Op.eval,
      if_true,if_false,idx,start,loc.half,loc.src,loc.prime,loc.base.2.1,sub,read,read',
      Nat.mod_eq_of_lt f₁,Nat.mod_eq_of_lt f₂,Nat.mod_eq_of_lt f₃,Nat.mod_eq_of_lt f₄,
      Nat.mod_eq_of_lt f₅,f₆,forward_sub,Nat.mod_eq_of_lt f₇,Nat.mod_eq_of_lt f₈]
    exact if_pos rfl
  · intro i hi
    change i≠d+j at hi
    simp (config:={decide:=true}) only [takeDiff,calculate,Prim.eval,Data.write,Data.store,Op.eval,
      if_true,if_false,idx,loc.src,loc.base.2.1,sub,Nat.mod_eq_of_lt f₈,if_neg hi]

end XYSort.RAM.Gap.OpMap
end

-- Solutions.UnionTwoLayers
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
variable {n p q a h k d r j : ℕ} {s z : Data} {G B : Vertex n → Fin q → ℤ}
  {v : Fin q → ZMod p}
def Scratch (s z : Data) (n q : ℕ) := Frame s z (workspace n) (slots n q)

theorem Scratch.trans {u : Data} (h : Scratch s u n q) (g : Scratch u z n q) :
    Scratch s z n q := fun i hi => (g i hi).trans (h i hi)

theorem Scratch.code {cap : ℕ} (fr : Scratch s z n q) (wide : Wide n q cap)
    (aux : Bool) (i : ℕ) (lo : codeAt n aux ≤ i) (hi : i≤sizePtr n (codeAt n aux)) :
    z.mem i=s.mem i := by
  obtain ⟨a,b,c,d,e,f,g⟩ := wide
  apply fr
  unfold sizePtr codeAt at *
  unfold workspace slots
  cases aux <;> simp at * <;> omega

theorem Scratch.frame {aux : Bool} (fr : Frame s z (destAt n q aux) (8*n)) :
    Scratch s z n q := by
  intro i hi
  apply fr
  unfold slots at hi
  unfold destAt mainDest auxDest
  split <;> omega

theorem bank_values (zero : s.mem (workspace n)=0)
    (vec : PJ.Vector s (workspace n+1) v) (pot : Pot s (auxDest n q) B v) :
    Values s (workspace n) n (bank q B) v := by
  intro i hi
  by_cases small : i≤q
  · by_cases ze : i=0
    · subst i
      simp [dotMod,zero,bank_zero]
    · let j : Fin q := ⟨i-1,by omega⟩
      have je : i=j.val+1 := by unfold j;dsimp;omega
      rw [je,show workspace n+(j.val+1)=workspace n+1+j.val by omega,vec]
      simp [dotMod,bank_one]
  · let x : Vertex n := (Propose.enc n).symm ⟨i-(q+1),by omega⟩
    have ex : i=q+1+(Propose.enc n x).val := by simp [x];omega
    rw [ex,show workspace n+(q+1+(Propose.enc n x).val)=auxDest n q+(Propose.enc n x).val by
      unfold auxDest;omega,pot]
    simp [dotMod,bank_aux]

theorem Layer.bound {R : ℕ → Fin q → ℤ} (old : Layer s h R G) :
    s.mem (sizePtr n h)≤4*n := by
  obtain ⟨_,_,_,_,_,_,sz,pr,_⟩ := old
  exact sz.trans_le pr.bound

variable [NeZero p] (A : Program) (X Y : Fin n → ℝ) (w : ℕ → Fin (radix A n))
set_option maxHeartbeats 700000 in
theorem evaluate_run (aux : Bool) (wide : Wide n q (radix A n)) (loc : Loc n q p a d s)
    (prime : 2*p<radix A n) (layer : Layer s (codeAt n aux) (bank q B) G)
    (vals : Values s (workspace n) n (bank q B) v)
    (blank : ∀ i < 8*n, s.mem (destAt n q aux+i)=0) :
    ∃ t ≤ 228*n+16, ∃ z, Exec A X Y w (evaluate aux) s t z ∧ Stable s z 25 ∧
      Frame s z (destAt n q aux) (8*n) ∧ Pot z (destAt n q aux) G v := by
  obtain ⟨u,eu,mu,su,u19,u20,u21,u22,u23,u24,u25⟩ := select_run A X Y w wide loc prime aux layer.bound
  obtain ⟨a₀,a₁,a₂,a₃,a₄,a₅,a₆⟩ := wide
  have room : destAt n q aux+8*n+1<radix A n := by
    unfold destAt mainDest auxDest workspace;split <;> omega
  have sep : workspace n+q+1≤destAt n q aux := by
    unfold destAt mainDest auxDest;split <;> omega
  have code : codeAt n aux+32*n+1<radix A n := by unfold codeAt;split <;> omega
  have apart : Apart (codeAt n aux) (32*n+1) (destAt n q aux) (8*n) := by
    unfold Apart codeAt destAt mainDest auxDest workspace;split <;> omega
  obtain ⟨t,ht,z,ez,sz,mz,post⟩ := layer_run A X Y (dropTape w 10)
    (layer.move (z:=u) (fun _ _ _ => congrFun mu _)) (v:=v)
    (fun i hi => (congrFun mu _).trans (vals i hi)) (base_eq loc.base su)
    prime code room sep apart u19 u20 u21 (u22.trans (congrFun mu _).symm) u23 u24 u25
    (fun i hi => (congrFun mu _).trans (blank i hi))
  exact ⟨10+t,by omega,z,.seq eu ez,fun i hi => (sz i (by omega)).trans (su i hi),
    fun i hi => (mz i hi).trans (congrFun mu _),post⟩

end XYSort.RAM.Gap.OpMap
end

-- Solutions.UnionOracle
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
variable {n M K q h m k b : ℕ} {s z : Data} {tag : Fin M → Fin (matchingCount n)}
  {P Q : Fin M → IndexPair n} {G : Vertex n → Fin q → ℤ}
theorem protected_by_frame {u : Data} {a d cap : ℕ} (wide : Wide n q cap)
    (fr : Scratch s u n q) (out : Frame u z a d) : PJ.Protected n s z a d := by
  obtain ⟨a₀,a₁,a₂,a₃,a₄,a₅,a₆⟩ := wide
  intro i hi hj
  exact (out i hj).trans (fr i (by unfold workspace slots;omega))

end XYSort.RAM.Gap.OpMap
end

-- Solutions.PivotTab
section
namespace XYSort.RAM.PJ
open XYSort.Signed MS Pivot.Project
variable {n : ℕ} {s z : Data} {k : ℕ}
theorem base_keep (base : Base n s) (st : Stable s z k) : Base n z :=
  ⟨(st _ (by omega)).trans base.1,(st _ (by omega)).trans base.2.1,(st _ (by omega)).trans base.2.2⟩

theorem dec {m B : ℕ} (hm : 0<m) (fit : m<B) : (m+B-1)%B=m-1 := by
  rw [show m+B-1=m-1+B by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

theorem tabulate_run {m a len dst : ℕ} (U : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix U n)) (s : Data) (body : Cmd) (c : ℕ) (out : Fin m → ℕ)
    (hl : 21<len) (hd : 21<dst) (base : Base n s) (pos : 0<m) (fit : a+m<radix U n)
    (rl : s.reg len=m) (rd : s.reg dst=a)
    (gen : ∀ (i : Fin m) (w : Data) (τ : ℕ → Fin (radix U n)),
      w.reg 2=i.val → Stable s w 21 → Frame s w a i.val →
      ∃ v, Exec U X Y τ body w c v ∧ v.mem=w.mem ∧ Stable w v 21 ∧
        v.reg 2=i.val ∧ v.reg 3=w.reg 3 ∧ v.reg 4=out i) :
    ∃ z, Exec U X Y tape (tabulate len dst body) s (tabTime m c) z ∧ Stable s z 21 ∧
      Frame s z a m ∧ ∀ i : Fin m, z.mem (a+i.val)=out i := by
  let u := calculate U X Y tape s (tabInit len)
  have eu : Exec U X Y tape (straight (tabInit len)) s 2 u := straight_exec U X Y _ _ _
  have su : Stable s u 21 := by
    intro j hj
    simp only [u,tabInit,calculate,Prim.eval,Data.write,if_false,show j≠2 by omega,show j≠3 by omega]
  have u2 : u.reg 2=0 := by simp [u,tabInit,calculate,Prim.eval,Data.write]
  have u3 : u.reg 3=0+m-1 := by
    simp (config := {decide:=true}) only [u,tabInit,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,show len≠2 by omega,rl,base.2.1,dec pos (by omega : m<radix U n),zero_add]
  let I (i : ℕ) (w : Data) := Stable s w 21 ∧ Frame s w a i ∧
    ∀ j : Fin m, j.val < i → w.mem (a+j.val)=out j
  have init : I 0 u := ⟨su,fun _ _ => rfl,fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  have step (i : ℕ) (hi : i<m) (w : Data) (τ : ℕ → Fin (radix U n))
      (cur : w.reg 2=0+i) (stop : w.reg 3=0+m-1) (one : w.reg 1=1) (inv : I i w) :
      ∃ z, Exec U X Y τ (.seq body (straight (tabWrite dst))) w (c+2) z ∧
        z.reg 2=0+i ∧ z.reg 3=0+m-1 ∧ z.reg 1=1 ∧
        I (i+1) (z.write (radix U n) 2 (0+i+1)) := by
    obtain ⟨sw,fw,done⟩ := inv
    obtain ⟨v,ev,mv,sv,v2,v3,v4⟩ := gen ⟨i,hi⟩ w τ (cur.trans (Nat.zero_add _)) sw fw
    let z := calculate U X Y (dropTape τ c) v (tabWrite dst)
    have ez : Exec U X Y (dropTape τ c) (straight (tabWrite dst)) v 2 z := straight_exec U X Y _ _ _
    have stay (j : ℕ) (hj : j≠5) : z.reg j=v.reg j := by
      simp only [z,tabWrite,calculate,Prim.eval,Data.write,Data.store,if_neg hj]
    have vd := (sv dst (by omega)).trans ((sw dst (by omega)).trans rd)
    have mz (j : ℕ) : z.mem j=if j=a+i then out ⟨i,hi⟩ else w.mem j := by
      simp (config := {decide:=true}) only [z,tabWrite,calculate,Prim.eval,Data.write,Data.store,
        Op.eval,if_true,if_false,v2,v4,vd,mv,Nat.mod_eq_of_lt (show a+i<radix U n by omega)]
    refine ⟨z,.seq ev ez,(stay _ (by decide)).trans (v2.trans (Nat.zero_add i).symm),
      (stay _ (by decide)).trans (v3.trans stop),
      (stay _ (by decide)).trans ((sv _ (by decide)).trans one),?_,?_,?_⟩
    · intro j hj
      exact (show (z.write (radix U n) 2 (0+i+1)).reg j=z.reg j from if_neg (by omega)).trans
        ((stay j (by omega)).trans ((sv j hj).trans (sw j hj)))
    · intro j hj
      change z.mem j=_
      rw [mz,if_neg (by omega),fw _ (by omega)]
    · intro j hj
      change z.mem (a+j.val)=_
      rw [mz]
      split
      next eq => rw [show j=⟨i,hi⟩ from Fin.ext (by change j.val=i; omega)]
      next ne => exact done j (by omega)
  obtain ⟨z,ez,_,_,_,sz,fz,res⟩ := exec_range (base:=0) (m:=m) (cur:=2) (last:=3) (one:=1)
    U X Y (dropTape tape 2) u _ I (c+2) (by decide) (by decide) (by omega) (by omega)
    u2 u3 base.2.1 init step
  exact ⟨z,.seq eu ez,sz,fz,fun i => res i i.isLt⟩

end XYSort.RAM.PJ
end

-- Solutions.PivotLayout
section
namespace XYSort.RAM.PJ
open XYSort.Signed MS Pivot.Project
variable {n q M N p k i : ℕ} {s z w : Data}
theorem stable_trans (h : Stable s z k) (g : Stable z w i) {j : ℕ}
    (hk : k≤j) (hi : i≤j) : Stable s w j :=
  fun l hl => (g l (by omega)).trans (h l (by omega))

end XYSort.RAM.PJ
end

-- Solutions.CutLoop
section
namespace XYSort.RAM.Cut
open MS Finset
variable {n M N stop m : ℕ} {s z : Data}
theorem dec {i R : ℕ} (h : i<R) : (1+i+R-1)%R=i := by
  rw [show 1+i+R-1=i+R by omega,Nat.add_mod_right,Nat.mod_eq_of_lt h]

end XYSort.RAM.Cut
end

-- Solutions.ColPhysical
section
namespace XYSort.RAM.Cut.Columns
open Blocks MS Finset Filter
variable {M k : ℕ} {G : Type} {good : Finset (Fin M)}
    (n : ℕ) (A : Plan M G) (c : Fin M → G → ℤ)
    (R : RowPartition (A.kept n (Hpar n) good) (A.block (Hpar n)) k)
    (e : Order A n)
theorem physical_eq (i : Fin k) (j : Fin (R.m i)) (x : Fin (A.cols (Hpar n) digitRounds (R.id i)).card) :
    (physical n A c R e).F i j x =
    A.coeff (Hpar n) digitRounds c (R.row i j) ((e (R.id i)).symm x).val := by
  let a := A.index (Hpar n) digitRounds (R.id i)
  change A.coeff _ _ c _ (a.symm (a ((e (R.id i)).symm x))).val=_
  rw [Equiv.symm_apply_apply]

end XYSort.RAM.Cut.Columns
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

end XYSort.RAM.Gram
end

-- Solutions.GramBudget
section
namespace XYSort.RAM.Gram
open Blocks Finset InnerProductSpace
variable {M k q n : ℕ} {g : Fin M → Fin q → ℤ} {e : Fin k → Fin M}
    {good J : Finset (Fin M)} {α : Fin M → Fin M → ℚ}
theorem data (basis : PivotBasis (ratRows g) good J α) (hn : 0<n)
    (hg : ∀ t ∈ good, Forest.mass (g t) ≤ n^4) :
    LinearIndependent ℝ (euclid g (J.orderEmbOfFin rfl)) ∧
    (∀ i, ‖euclid g (J.orderEmbOfFin rfl) i‖ ≤ (n:ℝ)^5) ∧
    (∀ i ∈ good, ‖PivotBasis.euclid q (ratRows g i)‖ ≤ (n:ℝ)^5) := by
  obtain ⟨row,ind,_⟩ := basis.euclid_data hn (fun t ht => ⟨g t,fun _ => rfl,hg t ht⟩)
  exact ⟨ind.comp (J.orderIsoOfFin rfl) (J.orderIsoOfFin rfl).injective,
    fun i => row _ (basis.subset (J.orderEmbOfFin_mem rfl i)),row⟩

end XYSort.RAM.Gram
end

-- Solutions.SignedAdd
section
namespace XYSort.RAM.FP
open MS DV
private theorem safe_sub {r a b : ℕ} (h : b≤a) (hi : a<r) :
    (a+r-b)%r=a-b := by
  rw [show a+r-b=a-b+r by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

variable {n p a b e x y c : ℕ}
def sumBits (p x y c : ℕ) := (x+y+c)%2^p

def carry (p x y c : ℕ) := (x+y+c)/2^p

def CarryAt (p x y c j k : ℕ) :=
  k≤1 ∧ x/2^j + y/2^j + k = sumBits p x y c/2^j + 2^(p-j)*carry p x y c

theorem carry_next {j k : ℕ} (hj : j<p) (h : CarryAt p x y c j k) :
    let t := x/2^j%2+y/2^j%2+k
    t%2=sumBits p x y c/2^j%2 ∧ CarryAt p x y c (j+1) (t/2) := by
  obtain ⟨hk,h⟩ := h
  rw [show p-j=p-(j+1)+1 by omega,pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc] at h
  dsimp only [CarryAt]
  rw [pow_succ,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul]
  omega

theorem carry_last {k : ℕ} (hx : x<2^p) (hy : y<2^p) (h : CarryAt p x y c p k) :
    k=carry p x y c := by
  have hd : sumBits p x y c < 2^p := Nat.mod_lt _ (by positivity)
  simpa [Nat.div_eq_of_lt hx,Nat.div_eq_of_lt hy,Nat.div_eq_of_lt hd] using h.2

set_option maxHeartbeats 800000 in
theorem addition_correct (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data)
    (hp : 0<p) (big : 3<radix P n)
    (ha : a+p < radix P n) (hb : b+p < radix P n) (he : e+p < radix P n)
    (base : Base n s) (rp : s.reg 35=p) (rc : s.reg 37=c)
    (ra : s.reg 39=a) (rb : s.reg 45=b) (re : s.reg 46=e)
    (sep₁ : e≤a ∨ a+p≤e) (sep₂ : e≤b ∨ b+p≤e)
    (hx : x<2^p) (hy : y<2^p) (hc : c≤1) (vx : Bits s p a x) (vy : Bits s p b y) :
    ∃ z, Exec P X Y tape addition s (3+((10+3)*p+2)) z ∧ Stable s z 47 ∧
      Frame s z e p ∧ Bits z p e (sumBits p x y c) ∧ z.reg 37=carry p x y c ∧
      z.reg 35=p ∧ z.reg 36=s.reg 36 ∧ z.reg 46=e := by
  let I := fun (j : ℕ) (w : Data) =>
    (∀ l, l<2 ∨ 6<l ∧ l≠37 → w.reg l=s.reg l) ∧ w.reg 4=2 ∧
    Frame s w e j ∧ Bits w j e (sumBits p x y c) ∧ CarryAt p x y c j (w.reg 37)
  let z₀ := calculate P X Y tape s addInit
  have ez₀ : Exec P X Y tape (straight addInit) s 3 z₀ := straight_exec P X Y addInit tape s
  have sz₀ (l : ℕ) (h : l<2 ∨ 4<l) : z₀.reg l=s.reg l := by
    simp only [z₀,addInit,calculate,Prim.eval,Data.write,if_false,
      show l≠2 by omega,show l≠3 by omega,show l≠4 by omega]
  have z₀2 : z₀.reg 2=0 := by simp [z₀,addInit,calculate,Prim.eval,Data.write]
  have z₀3 : z₀.reg 3=0+p-1 := by
    simp (config := {decide := true}) only [z₀,addInit,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,rp,base.2.1,safe_sub hp (show p<radix P n by omega),zero_add]
  have start : I 0 z₀ := by
    refine ⟨fun l h => sz₀ l (by omega),Nat.mod_eq_of_lt (show 2<radix P n by omega),
      fun _ _ => rfl,fun _ h => absurd h (Nat.not_lt_zero _),?_⟩
    rw [sz₀ _ (by decide),rc]
    simpa [CarryAt,hc,sumBits,carry] using (Nat.mod_add_div (x+y+c) (2^p)).symm
  have step (j : ℕ) (hj : j<p) (w : Data) (τ : ℕ → Fin (radix P n))
      (cur : w.reg 2=0+j) (stop : w.reg 3=0+p-1) (unit : w.reg 1=1) (inv : I j w) :
      ∃ v, Exec P X Y τ (straight addOps) w 10 v ∧ v.reg 2=0+j ∧ v.reg 3=0+p-1 ∧
        v.reg 1=1 ∧ I (j+1) (v.write (radix P n) 2 (0+j+1)) := by
    obtain ⟨sw,w4,fw,bw,cw⟩ := inv
    let v := calculate P X Y τ w addOps
    have ev : Exec P X Y τ (straight addOps) w 10 v := straight_exec P X Y addOps τ w
    have sv (l : ℕ) (h : l≠5 ∧ l≠6 ∧ l≠37) : v.reg l=w.reg l := by
      simp only [v,addOps,calculate,Prim.eval,Data.write,Data.store,if_false,h.1,h.2.1,h.2.2]
    have w39 := (sw 39 (by decide)).trans ra
    have w45 := (sw 45 (by decide)).trans rb
    have w46 := (sw 46 (by decide)).trans re
    have w2 := cur.trans (zero_add j)
    have mx := (fw (a+j) (by omega)).trans (vx j hj)
    have my := (fw (b+j) (by omega)).trans (vy j hj)
    let t := x/2^j%2+y/2^j%2+w.reg 37
    have hc' := cw.1
    have t₂ : t≤3 := by unfold t; omega
    have vals : v.reg 37=t/2 ∧
        ∀ l, v.mem l=if l=e+j then t%2 else w.mem l := by
      unfold t at t₂ ⊢
      simp (config := {decide := true}) only [v,addOps,calculate,Prim.eval,Data.write,Data.store,
        Op.eval,if_true,if_false,w2,w4,w39,w45,w46,mx,my,
        Nat.mod_eq_of_lt (show a+j<radix P n by omega),
        Nat.mod_eq_of_lt (show b+j<radix P n by omega),
        Nat.mod_eq_of_lt (show e+j<radix P n by omega),
        Nat.mod_eq_of_lt (show x/2^j%2<radix P n by omega),
        Nat.mod_eq_of_lt (show y/2^j%2<radix P n by omega),
        Nat.mod_eq_of_lt (show x/2^j%2+y/2^j%2<radix P n by omega),
        Nat.mod_eq_of_lt (show x/2^j%2+y/2^j%2+w.reg 37<radix P n by omega),
        Nat.mod_eq_of_lt (show (x/2^j%2+y/2^j%2+w.reg 37)/2<radix P n by omega),
        Nat.mod_eq_of_lt (show (x/2^j%2+y/2^j%2+w.reg 37)%2<radix P n by omega),
        forall_const,and_self]
    have more := carry_next hj cw
    refine ⟨v,ev,(sv _ (by decide)).trans cur,(sv _ (by decide)).trans stop,
      (sv _ (by decide)).trans unit,?_,(sv _ (by decide)).trans w4,?_,?_,?_⟩
    · intro l hl
      exact (show (v.write (radix P n) 2 (0+j+1)).reg l=v.reg l from if_neg (by omega)).trans
        ((sv _ (by omega)).trans (sw _ hl))
    · intro l hl
      change v.mem l = _
      rw [vals.2,if_neg (by omega),fw _ (by omega)]
    · intro l hl
      change v.mem (e+l) = _
      rw [vals.2]
      split
      next eq => rw [show l=j by omega]; exact more.1
      next ne => exact bw _ (by omega)
    · change CarryAt p x y c (j+1) (v.reg 37)
      rw [vals.1]
      exact more.2
  obtain ⟨z,ez,_,_,_,sz,_,fz,bz,cz⟩ :=
    exec_range (base:=0) (m:=p) (cur:=2) (last:=3) (one:=1) P X Y (dropTape tape 3)
      z₀ (straight addOps) I 10 (by decide) (by decide) (by omega) (by omega)
      z₀2 z₀3 ((sz₀ 1 (by decide)).trans base.2.1) start step
  exact ⟨z,.seq ez₀ ez,fun i hi => sz i (by omega),fz,bz,carry_last hx hy cz,
    (sz _ (by decide)).trans rp,sz _ (by decide),(sz _ (by decide)).trans re⟩

end XYSort.RAM.FP
end

-- Solutions.SignedRound
section
namespace XYSort.RAM.FP
open DV MS Projection
variable {n p a b e c k : ℕ} {s : Data} {x y : ℤ}
theorem Code.bit {q : ℕ} (h : Code s q a x) (hk : k<q) :
    (s.mem (a+k):ℤ) = x / 2^k % 2 := by
  have m := (h.low (show k+1≤q from hk)) k (by omega)
  rw [m,res_shift]
  have b : res 1 (x/2^k)<2 := res_lt 1 _
  rw [Nat.mod_eq_of_lt b,cast_res,pow_one]

theorem Code.nat {q : ℕ} (h : Code s q a x) (hk : k<q) :
    s.mem (a+k)≤1 := by rw [h k hk]; omega

variable (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data)
theorem arith_correct (sub : Bool) (hp : 0<p) (big : 3<radix P n)
    (ha : a+p < radix P n) (hb : b+p < radix P n) (he : e+p < radix P n)
    (base : Base n s) (rp : s.reg 35=p)
    (ra : s.reg 39=a) (rb : s.reg 45=b) (re : s.reg 46=e)
    (sep₁ : e≤a ∨ a+p≤e) (sep₂ : e≤b ∨ b+p≤e)
    (vx : Code s p a x) (vy : Code s p b y) :
    ∃ t ≤ 15*p+6, ∃ z, Exec P X Y tape (arith sub) s t z ∧ Stable s z 47 ∧
      Frame s z e p ∧ Code z p e (if sub then x-y else x+y) := by
  let w := s.write (radix P n) 37 0
  have ew : Exec P X Y tape (.const 37 0) s 1 w := .prim _
  have sw : Stable s w 47 := by
    intro i hi; simp only [w,Data.write,if_neg (show i≠37 by omega)]
  have bw : Base n w := FM.base_keep base sw
  have cw : w.reg 37=0 := Nat.zero_mod _
  cases sub
  · obtain ⟨z,ez,sz,fz,vz,_⟩ := addition_correct P X Y (dropTape tape 1) w hp big ha hb he
      bw rp cw ra rb re sep₁ sep₂ (res_lt p x) (res_lt p y) (by decide) vx vy
    refine ⟨1+(3+((10+3)*p+2)),by omega,z,.seq ew ez,
      fun i hi => (sz i hi).trans (sw i hi),fz,?_⟩
    change Bits z p e (res p (x+y))
    have eq := res_sum p x y 0
    simp only [Nat.cast_zero,add_zero] at eq
    rw [eq]; exact vz
  · obtain ⟨z,ez,sz,fz,vz,_⟩ := subtract_correct P X Y (dropTape tape 1) w hp big ha hb he
      bw rp cw ra rb re sep₁ sep₂ (res_lt p x) (res_lt p y) (by decide) vx vy
    refine ⟨1+(3+((12+3)*p+2)),by omega,z,.seq ew ez,
      fun i hi => (sz i hi).trans (sw i hi),fz,?_⟩
    change Bits z p e (res p (x-y))
    have eq := res_diff p x y (show 0≤1 by decide)
    simp only [Nat.cast_zero,sub_zero] at eq
    rw [eq]; exact vz

end XYSort.RAM.FP
end

-- Solutions.SignedExtend
section
namespace XYSort.RAM.FP
open MS DV
variable {n e p k j : ℕ} {x : ℤ} {s z : Data}
theorem high_bits (f : Fits p x) (ge : p-1≤j) :
    x / (2:ℤ)^j = if x<0 then -1 else 0 := by
  have h := pow_le_pow_right₀ (show (1:ℤ)≤2 by decide) ge
  have pos : 0<(2:ℤ)^j := by positivity
  unfold Fits at f
  have up : x / 2^j < 1 := (Int.ediv_lt_iff_lt_mul pos).mpr (by rw [one_mul]; omega)
  have lo : -1 ≤ x / 2^j := (Int.le_ediv_iff_mul_le pos).mpr (by rw [neg_one_mul]; omega)
  have sg : x / 2^j < 0 ↔ x<0 := by rw [Int.ediv_lt_iff_lt_mul pos,zero_mul]
  split <;> omega

end XYSort.RAM.FP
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

-- Solutions.PivotGramBit
section
namespace XYSort.RAM.PJ.GP
open FP
variable {p Q b l : ℕ} {x : ℤ}
def bitDigit (Q l : ℕ) (x : ℤ) := res Q x / 2^l % 2

theorem bit_eq (x : ℤ) (h : l<Q) : bitDigit Q l x=res 1 (x/2^l) := by
  rw [bitDigit,← Nat.mod_mul_right_div_self,← pow_succ,res_prefix x h]
  exact res_shift x l 1

theorem leading (x : ℤ) (h : l<Q) (low : l<b) : bitDigit Q l (2^b*x)=0 := by
  have eq : res (l+1) (2^b*x)=0 := by
    have dv : (2:ℤ)^(l+1) ∣ 2^b*x := dvd_mul_of_dvd_left (pow_dvd_pow _ low) _
    rw [res,Int.emod_eq_zero_of_dvd dv]
    rfl
  rw [bitDigit,← Nat.mod_mul_right_div_self,← pow_succ,res_prefix _ h,eq,Nat.zero_div]

theorem upper (x : ℤ) (h : l<Q) (hi : b≤l) :
    bitDigit Q l (2^b*x) = res 1 (x/2^(l-b)) := by
  have eq : (2:ℤ)^l=2^b*2^(l-b) := by rw [←pow_add,Nat.add_sub_of_le hi]
  rw [bit_eq _ h,eq,Int.mul_ediv_mul_of_pos _ _ (by positivity)]

end XYSort.RAM.PJ.GP
end

-- Solutions.PivotGramSign
section
namespace XYSort.RAM.PJ.GP
open FP MS
variable {n p Q a c l r b : ℕ} {x : ℤ} {s z : Data}
def Steady (s z : Data) := ∀ j, j<4 ∨ j=9 ∨ 10<j → z.reg j=s.reg j

theorem Steady.trans {v : Data} (h : Steady s v) (g : Steady v z) : Steady s z :=
  fun j hj => (g j hj).trans (h j hj)

theorem Steady.st (h : Steady s z) : Stable s z 21 := fun j hj => h _ (by omega)

theorem sub_exact {m u N : ℕ} (h : u≤m) (lt : m<N) : (m+N-u)%N=m-u := by
  rw [show m+N-u=m-u+N by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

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

-- Solutions.GramCertified
section
namespace XYSort.GramBatch
open Matrix Schur RAM.FP
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {n d q k M : ℕ}
theorem gram_small {g : Fin M → Fin q → ℤ} {e : Fin k → Fin M}
    (hn : 2≤n) (hq : q ≤ 2*n) (hg : ∀ i j, (g (e i) j).natAbs ≤ n^4)
    (i j : Fin k) : (gramZ g e i j).natAbs ≤ n^50 := by
  simp only [gramZ,Matrix.of_apply]
  refine (Int.natAbs_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin q, n^4*n^4 := Finset.sum_le_sum fun u _ => by
      rw [Int.natAbs_mul];exact Nat.mul_le_mul (hg i u) (hg j u)
    _ = q*(n^4*n^4) := by simp
    _ ≤ n^2*(n^4*n^4) := Nat.mul_le_mul_right _ (by nlinarith)
    _ ≤ n^50 := by rw [← pow_add,← pow_add];exact Nat.pow_le_pow_right (by omega) (by decide)

end
end XYSort.GramBatch
end

-- Solutions.PColExact
section
namespace XYSort.RAM.PCols
open Finset Blocks Matrix PJ.GP GramBatch
variable {n M q m : ℕ} {good J : Finset (Fin M)}
    {g : Fin M → Fin q → ℤ} {α : Fin M → Fin M → ℚ}
def samples (g : Fin M → Fin q → ℤ) (rows : Fin m → Fin M) :
    Matrix (Fin m) (Fin q) ℤ := Matrix.of fun i => g (rows i)

theorem pivot_kernel (g : Fin M → Fin q → ℤ) (J : Finset (Fin M)) :
    pivot g J * kernel g J = den g J • (1 : Matrix (Fin J.card) (Fin J.card) ℤ) := by
  unfold kernel; rw [←Matrix.mul_assoc]
  exact Matrix.mul_adjugate (gramZ g (J.orderEmbOfFin rfl))

theorem product_eq (basis : PivotBasis (ratRows g) good J α)
    {rows : Fin m → Fin M} (mem : ∀ i, rows i ∈ good) (i : Fin m) (j : Fin J.card) :
    (((samples g rows * kernel g J) i j : ℤ) : ℝ) =
      (α (rows i) (J.orderEmbOfFin rfl j) : ℝ) * den g J := by
  let a := fun b => (α (rows i) (J.orderEmbOfFin rfl b) : ℝ)
  have expansion (t : Fin q) : ((samples g rows i t:ℤ) : ℝ) =
      ∑ b, a b * ((pivot g J b t:ℤ) : ℝ) := by
    have z := congrFun (basis.expansion _ (mem i)) t
    rw [←sum_coe_sort J,←(J.orderIsoOfFin rfl).toEquiv.sum_comp] at z
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,ratRows] at z
    have h := congrArg (Rat.cast (K:=ℝ)) z.symm
    simp only [Rat.cast_intCast,Rat.cast_sum,Rat.cast_mul] at h
    exact h
  rw [Matrix.mul_apply,Int.cast_sum]
  simp only [Int.cast_mul,expansion,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  have eq (b : Fin J.card) : (∑ x, (pivot g J b x:ℝ)*(kernel g J x j:ℝ)) =
      if b=j then (den g J:ℝ) else 0 := by
    have h := congrArg (fun B : Matrix (Fin J.card) (Fin J.card) ℤ => (B b j : ℝ))
      (pivot_kernel g J)
    simpa [Matrix.mul_apply,Matrix.smul_apply,Matrix.one_apply] using h
  simp only [←Finset.mul_sum,eq,mul_ite,mul_zero,Finset.sum_ite_eq',mem_univ,if_true]
  rfl

theorem den_bounds (basis : PivotBasis (ratRows g) good J α)
    (hn : 0<n) (mass : ∀ t ∈ good, Forest.mass (g t) ≤ n^4) :
    0<den g J ∧ (den g J:ℝ)<2^(q*(10*ell n)+1) := by
  obtain ⟨ind,b,_⟩ := Gram.data basis hn mass
  refine ⟨Gram.delta_pos ind _ le_rfl,(Gram.bits_range ind _ le_rfl).2.trans_le ?_⟩
  apply pow_le_pow_right₀ (by norm_num)
  exact Nat.add_le_add_right ((Gram.bits_bound ind b _ le_rfl).trans
    (Nat.mul_le_mul_right _ basis.size)) _

theorem den_size (basis : PivotBasis (ratRows g) good J α)
    (hn : 0<n) (mass : ∀ t ∈ good, Forest.mass (g t) ≤ n^4) :
    (den g J).natAbs<2^ratioHeight n q := by
  obtain ⟨pos,h⟩ := den_bounds basis hn mass
  have hp : 1≤ell n := Nat.clog_pos (by decide) (by omega)
  have lt : |(den g J:ℝ)|<2^ratioHeight n q := by
    rw [abs_of_pos (by exact_mod_cast pos)]
    apply h.trans_le
    apply pow_le_pow_right₀ (by norm_num)
    unfold ratioHeight
    nlinarith
  rw [←Int.cast_abs,←Int.natCast_natAbs,Int.cast_natCast] at lt
  exact_mod_cast lt

end XYSort.RAM.PCols
end

-- Solutions.LocalBits
section
namespace XYSort.RAM.Restore.Local
open MS FP
variable {n W w a d i : ℕ} {s z : Data} {x : ℤ}
theorem sign_bits (f : Fits w x) (pos : 0<w) (code : Code s w a x) (hi : i<W) :
    s.mem (a+min i (w-1))=res W x / 2^i % 2 := by
  let v : Data := ⟨fun _ => 0, fun t => res W x / 2^t % 2⟩
  have test : Code v W 0 x := by intro j hj; rw [zero_add]
  have val := test.bit hi
  rw [zero_add] at val
  have addr := code.bit (show min i (w-1)<w by omega)
  apply Int.ofNat_inj.mp
  rw [addr]
  by_cases h : i≤w-1
  · rw [min_eq_left h];exact val.symm
  rw [min_eq_right (by omega),high_bits f le_rfl]
  rw [high_bits f (by omega)] at val
  exact val.symm

variable (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n))
theorem clear_run (base : Base n s) (hw : 0<W) (fit : d+W<radix U n)
    (len : s.reg 80=W) (dst : s.reg 66=d) :
    ∃ z, Exec U X Y tape clear s (PJ.tabTime W 1) z ∧ Stable s z 21 ∧ Frame s z d W ∧
      Code z W d 0 := by
  obtain ⟨z,ez,sz,fz,writes⟩ := PJ.tabulate_run U X Y tape s (.const 4 0) 1
    (fun _ : Fin W => 0) (by decide) (by decide) base hw fit len dst (by
      intro i v tau idx _ _
      exact ⟨_,.prim _,rfl,fun j hj => if_neg (show j≠4 by omega),idx,rfl,Nat.zero_mod _⟩)
  refine ⟨z,ez,sz,fz,fun j hj => ?_⟩
  rw [show z.mem (d+j)=0 from writes ⟨j,hj⟩]
  simp [res]

set_option maxHeartbeats 1200000 in
theorem extend_run (base : Base n s) (hw : 0<W) (fit : d+W<radix U n)
    (pos : 0<w) (sep : a+w≤d) (len : s.reg 80=W) (dst : s.reg 65=d)
    (src : s.reg 39=a) (width : s.reg 35=w)
    (f : Fits w x) (code : Code s w a x) :
    ∃ z, Exec U X Y tape extend s (PJ.tabTime W 4) z ∧ Stable s z 21 ∧ Frame s z d W ∧
      Code z W d x := by
  suffices ∃ z, Exec U X Y tape extend s (PJ.tabTime W 4) z ∧ Stable s z 21 ∧
      Frame s z d W ∧ ∀ i : Fin W, z.mem (d+i.val)=res W x / 2^i.val % 2 by
    obtain ⟨z,ez,sz,fz,out⟩ := this
    exact ⟨z,ez,sz,fz,fun i hi => out ⟨i,hi⟩⟩
  apply PJ.tabulate_run U X Y tape s digit 4 (fun i : Fin W => res W x / 2^i.val % 2)
    (by decide) (by decide) base hw fit len dst
  intro i v tau idx sv fv
  have r39 := (sv _ (by decide)).trans src
  have r35 := (sv _ (by decide)).trans width
  have r1 := (sv _ (by decide)).trans base.2.1
  have eq := (fv _ (by omega : a+min i.val (w-1)<d ∨ d+i.val≤a+min i.val (w-1))).trans
    (sign_bits f pos code i.isLt)
  have small : res W x / 2^i.val%2<radix U n := by omega
  by_cases h : w≤ i.val
  · rw [min_eq_right (by omega),show a+(w-1)=a+w-1 by omega] at eq
    refine ⟨_,.ifTrue (by omega) (straight_exec U X Y highOps _ _),rfl,?_,idx,rfl,?_⟩
    · intro j hj; simp only [highOps,calculate,Prim.eval,Data.write,if_neg (show j≠4 by omega)]
    · simp (config:={decide:=true}) only [highOps,calculate,Prim.eval,Data.write,Op.eval,
        if_true,if_false,r39,r35,r1,Nat.mod_eq_of_lt (by omega : a+w<radix U n),
        PJ.dec (by omega : 0<a+w) (by omega : a+w<radix U n),eq,Nat.mod_eq_of_lt small]
  · rw [min_eq_left (by omega)] at eq
    refine ⟨_,.ifFalse (by omega) (straight_exec U X Y lowOps _ _),rfl,?_,idx,rfl,?_⟩
    · intro j hj; simp only [lowOps,calculate,Prim.eval,Data.write,if_neg (show j≠4 by omega)]
    · simp (config:={decide:=true}) only [lowOps,calculate,Prim.eval,Data.write,Op.eval,
        if_true,if_false,r39,idx,Nat.mod_eq_of_lt (by omega : a+i.val<radix U n),
        eq,Nat.mod_eq_of_lt small]

end XYSort.RAM.Restore.Local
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

-- Solutions.LocalValues
section
namespace XYSort.RAM.Restore.Local
open Blocks Finset Cut.Columns
open scoped Classical
noncomputable section
variable {M n l : ℕ} {G good : Finset (Fin M)} {A : Plan M G}
    (R : RowPartition (A.kept n (Hpar n) good) (A.block (Hpar n)) l)
    (e : Order A n)
    (x : ∀ i : Fin l, Fin (A.cols (Hpar n) digitRounds (R.id i)).card → ℤ)
def value (j : A.Coord) : ℤ :=
  Function.extend R.id (fun i j => if h : j ∈ A.cols (Hpar n) digitRounds (R.id i)
    then x i (e (R.id i) ⟨j,h⟩) else 0) (fun _ _ => 0) (A.coordBlock (Hpar n) j) j

def pivot (j : Fin A.P.card) := value R e x (.inl (A.P.orderIsoOfFin rfl j))

def gap (j : Fin G.card) :=
  ∑ r ∈ range digitRounds, value R e x (A.chosen (A.e.symm (G.orderIsoOfFin rfl j)) r)

structure Stored (s : Data) {M n l : ℕ} {G good : Finset (Fin M)} {A : Plan M G}
    (R : RowPartition (A.kept n (Hpar n) good) (A.block (Hpar n)) l)
    (_e : Order A n)
    (x : ∀ i : Fin l, Fin (A.cols (Hpar n) digitRounds (R.id i)).card → ℤ)
    (w : Fin l → ℕ) : Prop where
  ptr : ∀ i : Fin l, let t := s.mem (325*n^5+i.val)
    327*n^5 ≤ t ∧ t+(A.cols (Hpar n) digitRounds (R.id i)).card*w i ≤ 328*n^5 ∧
      ∀ j, FP.Code s (w i) (t+j.val*w i) (x i j)
  width : ∀ i, s.mem (326*n^5+i.val)=w i
  find : ∀ i, s.mem (328*n^5+R.id i)=i.val+1
  empty : ∀ b, b≤(A.cuts (Hpar n)).card → (¬∃ i,R.id i=b) → s.mem (328*n^5+b)=0
  fits : ∀ i j, FP.Fits (w i) (x i j)
  pos : ∀ i, 2≤w i

theorem value_of {j : A.Coord} (i : Fin l) (hj : j∈A.cols (Hpar n) digitRounds (R.id i)) :
    value R e x j=x i (e (R.id i) ⟨j,hj⟩) := by
  rw [value,A.coordBlock_eq hj,R.inj.extend_apply,dif_pos hj]

theorem value_zero {j : A.Coord} (hj : ¬∃ i,R.id i=A.coordBlock (Hpar n) j) :
    value R e x j=0 := by
  rw [value,Function.extend_apply' _ _ _ hj]

end
end XYSort.RAM.Restore.Local
end

-- Solutions.GramInitLoops
section
namespace XYSort.RAM.FP.GB
open MS
variable {n K l : ℕ} {s z : Data}
def logLen (m : ℕ) := 5+(5*m+2)

def tenthLen (n : ℕ) := 3+(7*rootCeil n 10+2)

variable (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n))
theorem logLoop_run (base : Base n s) (r2 : s.reg 2=l) (r3 : s.reg 3=K)
    (hl : 0<l) (hk : 2≤K) (hK : 2*K<radix U n)
    (fit : (2*K)^Nat.clog K l<radix U n) :
    ∃ z, Exec U X Y tape logLoop s (logLen (Nat.clog K l)) z ∧ Stable s z 7 ∧
      z.mem=s.mem ∧ z.reg 5=Nat.clog K l ∧ z.reg 6=K^Nat.clog K l ∧ z.reg 7=(2*K)^Nat.clog K l := by
  let I (i : ℕ) (z : Data) := Stable s z 7 ∧ z.mem=s.mem ∧ z.reg 2=l-1 ∧ z.reg 3=K ∧
    z.reg 4=2*K ∧ z.reg 5=i ∧ z.reg 6=K^i ∧ z.reg 7=(2*K)^i
  have top := Nat.le_pow_clog hk l
  have bound := (Nat.pow_le_pow_left (show K≤2*K by omega) (Nat.clog K l)).trans_lt fit
  have sub : (l+radix U n-1)%radix U n=l-1 := by
    rw [show l+radix U n-1=l-1+radix U n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  let a := calculate U X Y tape s logInit
  have init : I 0 a := by
    refine ⟨?_,rfl,?_⟩
    · intro j hj; simp only [a,logInit,calculate,Prim.eval,Data.write,if_false,show j≠2 by omega,
        show j≠4 by omega,show j≠5 by omega,show j≠6 by omega,show j≠7 by omega]
    simp (config:={decide:=true}) only [a,logInit,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,r2,r3,base.2.1,sub,show K+K=2*K by omega,Nat.mod_eq_of_lt hK,
      pow_zero,Nat.zero_mod,Nat.mod_eq_of_lt (by omega : 1<radix U n),and_true]
  have stop (z) (hz : I (Nat.clog K l) z) : ¬z.reg 6≤z.reg 2 := by
    obtain ⟨_,_,h2,_,_,_,h6,_⟩ := hz;omega
  have step (i : ℕ) (hi : i<Nat.clog K l) (z : Data) (iz : I i z) :
      z.reg 6≤z.reg 2 ∧ ∀ w, ∃ u, Exec U X Y w (straight logBody) z 3 u ∧ I (i+1) u := by
    obtain ⟨kz,mz,h2,h3,h4,h5,h6,h7⟩ := iz
    have small := Nat.pow_lt_of_lt_clog hi
    have v6 := (Nat.pow_le_pow_right (by omega : 0<K) hi).trans_lt bound
    have v7 := (Nat.pow_le_pow_right (by omega : 0<2*K) hi).trans_lt fit
    have v5 : i+1<radix U n := (Nat.lt_two_pow_self (n:=i+1)).trans_le
      ((Nat.pow_le_pow_left hk _).trans v6.le)
    rw [pow_succ] at v6 v7
    refine ⟨by omega,fun w => ⟨_,straight_exec U X Y logBody w z,?_,mz,h2,h3,h4,?_⟩⟩
    · intro j hj; simp only [logBody,calculate,Prim.eval,Data.write,if_false,
        show j≠5 by omega,show j≠6 by omega,show j≠7 by omega];exact kz _ hj
    simp (config:={decide:=true}) only [logBody,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,h3,h4,h5,h6,h7,(kz 1 (by decide)).trans base.2.1,
      Nat.mod_eq_of_lt v5,Nat.mod_eq_of_lt v6,Nat.mod_eq_of_lt v7,pow_succ,and_true]
  obtain ⟨z,ez,kz,mz,_,_,_,a5,a6,a7⟩ := Request.iterate U X Y (dropTape tape 5) a
    6 2 (straight logBody) 3 _ I init stop step
  exact ⟨z,.seq (straight_exec U X Y logInit tape s) ez,kz,mz,a5,a6,a7⟩

theorem tenth_run (base : Base n s) (hn : 16≤n) (fit : n^10<radix U n) :
    ∃ z, Exec U X Y tape tenth s (tenthLen n) z ∧ Stable s z 8 ∧
      z.mem=s.mem ∧ z.reg 5=rootCeil n 10 := by
  obtain ⟨pos,up,down,small⟩ := rootCeil_bounds hn (by decide : 8≤10)
  have sp := (Nat.le_self_pow (by decide : 10≠0) n).trans_lt fit
  have bound := (Nat.le_self_pow (by decide : 4≠0) _).trans small
  let I (i : ℕ) (z : Data) := Stable s z 8 ∧ z.mem=s.mem ∧ z.reg 5=i ∧ z.reg 6=i^10 ∧ z.reg 7=n-1
  have sub : (n+radix U n-1)%radix U n=n-1 := by
    rw [show n+radix U n-1=n-1+radix U n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  let a := calculate U X Y tape s tenthInit
  have init : I 0 a := by
    refine ⟨?_,rfl,Nat.zero_mod _,?_,?_⟩
    · intro j hj; simp only [a,tenthInit,calculate,Prim.eval,Data.write,if_false,
        show j≠5 by omega,show j≠6 by omega,show j≠7 by omega]
    · exact (Nat.zero_mod _).trans (by simp)
    · simp (config:={decide:=true}) only [a,tenthInit,calculate,Prim.eval,Data.write,Op.eval,
        if_true,if_false,base.1,base.2.1,sub]
  have stop (z) (hz : I (rootCeil n 10) z) : ¬z.reg 6≤z.reg 7 := by
    obtain ⟨_,_,_,h6,h7⟩ := hz;omega
  have step (i : ℕ) (hi : i<rootCeil n 10) (z : Data) (iz : I i z) :
      z.reg 6≤z.reg 7 ∧ ∀ w, ∃ u, Exec U X Y w (straight tenthBody) z 5 u ∧ I (i+1) u := by
    obtain ⟨kz,mz,h5,h6,h7⟩ := iz
    have lim := (Nat.pow_le_pow_left (show i≤rootCeil n 10-1 by omega) 10).trans_lt down
    have v (j : ℕ) (hj : j≤10) := (Nat.pow_le_pow_right (Nat.succ_pos i) hj).trans_lt
      ((Nat.pow_le_pow_left (hi.trans_le bound) 10).trans_lt fit)
    have v1 : i+1<radix U n := by omega
    refine ⟨by omega,fun w => ⟨_,straight_exec U X Y tenthBody w z,?_,mz,?_,?_,h7⟩⟩
    · intro j hj; simp only [tenthBody,calculate,Prim.eval,Data.write,if_false,show j≠5 by omega,
        show j≠6 by omega,show j≠8 by omega];exact kz _ hj
    all_goals simp (config:={decide:=true}) only [tenthBody,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,h5,(kz 1 (by decide)).trans base.2.1,Nat.mod_eq_of_lt v1,
      show (i+1)*(i+1)=(i+1)^2 by ring,show (i+1)^2*(i+1)^2=(i+1)^4 by ring,
      show (i+1)^4*(i+1)^4=(i+1)^8 by ring,show (i+1)^8*(i+1)^2=(i+1)^10 by ring,
      Nat.mod_eq_of_lt (v 2 (by decide)),Nat.mod_eq_of_lt (v 4 (by decide)),
      Nat.mod_eq_of_lt (v 8 (by decide)),Nat.mod_eq_of_lt (v 10 (by decide))]
  obtain ⟨z,ez,kz,mz,z5,_,_⟩ := Request.iterate U X Y (dropTape tape 3) a
    6 7 (straight tenthBody) 5 _ I init stop step
  exact ⟨z,.seq (straight_exec U X Y tenthInit tape s) ez,kz,mz,z5⟩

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

end XYSort.RAM.FP.GB
end

-- Solutions.PColRoom
section
namespace XYSort.RAM.PCols
open MS FP Fast FP.GB Cross Filter
variable {n K k q x p m N : ℕ} {S : Scheme}
theorem extent {w a b : ℕ} (i : Fin a) (j : Fin b) :
    i.val*(b*w)+j.val*w+w ≤ a*b*w := by
  rw [←mul_assoc,←add_mul,←Nat.succ_mul]
  apply Nat.mul_le_mul_right
  have h := Nat.mul_le_mul_right b (show i.val+1≤a from i.isLt)
  rw [Nat.succ_mul] at h
  omega

end XYSort.RAM.PCols
end

-- Solutions.PColProduct
section
namespace XYSort.RAM.PCols
open MS FP Fast PJ.GP Gap.OpMap Signed
variable {n K k q x m M : ℕ} {S : Scheme} {s z : Data}
theorem rect_move {a : ℕ} (A : Matrix (Fin x) (Fin q) ℤ) (z : Data)
    (old : Rect s m a (q*m) m A) (eq : ∀ j, a≤j → j<a+x*q*m → z.mem j=s.mem j) :
    Rect z m a (q*m) m A := by
  intro i j l hl
  have e := extent (w:=m) i j
  exact (eq _ (by omega) (by omega)).trans (old i j l hl)

end XYSort.RAM.PCols
end

-- Solutions.DualAPI
section
namespace XYSort.RAM.Gap.Dual
open Finset Cross Signed MS UF OpMap
variable {n M K q h m k g : ℕ} {s z : Data} {tag : Fin M → Fin (matchingCount n)}
  {P Q : Fin M → IndexPair n} {D : HeavyData n M K} {T : RoundTape n}
  {R : ℕ → Fin q → ℤ} {G : Vertex n → Fin q → ℤ}
theorem slot_left (σ : Fin q ≃ ↥(sources D T)) (e : Fin g → Fin M) (j : Fin q) :
    slot σ e (Fin.castAdd g j)=.inl (σ j).val := by simp [slot]

theorem slot_right (σ : Fin q ≃ ↥(sources D T)) (e : Fin g → Fin M) (j : Fin g) :
    slot σ e (Fin.natAdd q j)=.inr (e j) := by simp [slot]

theorem Double.move (old : Double s h R G)
    (mem : ∀ i, h ≤ i → i≤h+48*n → z.mem i=s.mem i) : Double z h R G := by
  obtain ⟨S,F,m,k,eq,zero,sz,pr,U,V,u,v,e⟩ := old
  have bound := pr.bound
  unfold sizePtr packetBase extra at *
  refine ⟨S,F,m,k,eq,zero,(mem (h+32*n) (by omega) (by omega)).trans sz,
    pr.move (fun j hj hj' => mem j hj (by omega)),U,V,u.move (fun _ _ _ => mem _ (by omega) (by omega)),
    v.move (fun _ _ _ => mem _ (by omega) (by omega)),?_⟩
  intro j hj
  have same : ticket z h j=ticket s h j := mem _ (by unfold addr;omega) (by unfold addr;omega)
  rw [same];exact e j hj

theorem Compiled.move (old : Compiled s tag P Q G) (hn : 200≤n)
    (mem : ∀ i, 100*n^5≤ i → i<102*n^5 → z.mem i=s.mem i) : Compiled z tag P Q G := by
  obtain ⟨a,b,c,d,_⟩ := Batch.spaces (by omega : 30≤n)
  obtain ⟨U,u,g⟩ := old
  exact ⟨U,u.move (fun _ _ h => mem _ (by omega) (by unfold sizePtr at h;omega)),
    g.move (fun _ _ _ => mem _ (by omega) (by omega))⟩

def cost (n q : ℕ) := 2000*(n+q+1)

def Forward (A : Program) (X Y : Fin n → ℝ) (tag : Fin M → Fin (matchingCount n))
    (P Q : Fin M → IndexPair n) (G : Vertex n → Fin q → ℤ) (c : Cmd) : Prop :=
  ∀ (p : ℕ) [NeZero p], 2*p<radix A n → ∀ (v : Fin q → ZMod p)
    (a d : ℕ) (w : ℕ → Fin (radix A n)) (s : Data), Base n s → Compiled s tag P Q G →
    102*n^5≤a → a+q<radix A n → 102*n^5≤d → d+2*n<radix A n →
    s.reg 60=p → s.reg 61=q → s.reg 62=a → s.reg 63=d → PJ.Vector s a v →
    ∃ t≤cost n q, ∃ z, Exec A X Y w c s t z ∧ Stable s z 57 ∧ Compiled z tag P Q G ∧
      PJ.Protected n s z d (2*n) ∧ PJ.Values z d (output G) v

end XYSort.RAM.Gap.Dual
end

-- Solutions.GapColData
section
namespace XYSort.RAM.GCols
open MS Finset Cut BlockDraw
variable {n M m h q p : ℕ} {s z : Data}
structure Space (n m q p R : ℕ) : Prop where
  hn : 5000≤n
  lim : q+m≤14*n
  sq : 5000*n≤n^2
  low : 5000*n^2≤n^4
  mid : 100*n^4≤n^5
  rad : 500*n^5<R
  mod : 2*p<R
  pos : 0<p

variable {L : Guide m} {R : ℕ}
theorem record_range (sp : Space n m q p R) (i : Fin m) (t : ℕ) (ht : t<digitRounds) :
    214*n^5≤Bins.record n i.val ∧ Bins.record n i.val+(2+t)<215*n^5 := by
  obtain ⟨_,_,_,_,_,_,_,_⟩ := sp
  unfold Bins.record Bins.stride digitRounds
  unfold digitRounds at ht
  constructor <;> omega

theorem Located.move (loc : Located n s L) (sp : Space n m q p R)
    (h : ∀ j, 214*n^5≤j → j<245*n^5 → z.mem j=s.mem j) : Located n z L := by
  have rg := record_range sp
  obtain ⟨_,_,_,_,_,_,_,_⟩ := sp
  refine ⟨fun i => (h _ (by omega) (by omega)).trans (loc.bins _),loc.bin,
    fun i => (h _ (by omega) (by have := loc.bin i;omega)).trans (loc.id _),loc.block,
    fun i => (h _ (by omega) (by omega)).trans (loc.record _),?_,?_,loc.col⟩
  · intro i t ht
    have := rg i t ht; rw [h _ (by omega) (by omega),loc.ptr _ _ ht]
  · intro i t ht
    have := rg (L.repr i t) t ht
    rw [h _ (by unfold Columns.repAddress;omega) (by unfold Columns.repAddress;omega),loc.num _ _ ht]

def hit (L : Guide m) (b x : ℕ) (i : Fin m) (t : ℕ) :=
  L.block i=b ∧ L.col i t=x

instance (L : Guide m) (b x : ℕ) (i : Fin m) (t : ℕ) : Decidable (hit L b x i t) :=
  inferInstanceAs (Decidable (_ ∧ _))

end XYSort.RAM.GCols
end

-- Solutions.DualGather
section
namespace XYSort.RAM.Gap.Dual
open Finset Cross Signed MS UF OpMap
variable {n p b t x y a h k q j : ℕ} {s z : Data} {cmd : Cmd}
  {R F : ℕ → Fin q → ℤ} [NeZero p] {v : Fin q → ZMod p}
variable (A : Program) (X Y : Fin n → ℝ) (w : ℕ → Fin (radix A n))
set_option maxHeartbeats 700000 in
theorem increase_run (U : ℕ → Fin q → ℤ) (base : Base n s) (code : h+4*k<radix A n)
    (fit : a+k<radix A n) (room : b+q+4*n<radix A n) (sep : b+q+4*n<a)
    (r18 : s.reg 18=1+j) (r19 : s.reg 19=h) (r23 : s.reg 23=a) (r25 : s.reg 25=b)
    (r24 : s.reg 24=p) (prime : 2*p<radix A n) (pack : Packets s n h k R F)
    (values : Values s b n R v) (hj : j<k) (blank : s.mem (a+j)=(dotMod v (U j)).val) :
    ∃ t ≤ 30, ∃ z, Exec A X Y w gather s t z ∧ Stable s z 15 ∧
      Updated s z (a+j) (dotMod v (U j+F j)).val := by
  have op := pack j hj
  obtain ⟨u,eu,mu,su,ptr⟩ := readPacket_run A X Y w base
    (by omega) (by omega) room r18 r19 r23 r25 op rfl rfl rfl rfl
  have bu := base_eq base su
  have u24 := (su 24 (by decide)).trans r24
  have init : u.mem (a+j)=(dotMod v (U j)).val := by rw [mu,blank]
  obtain ⟨t,ht,l,el,sl,ul⟩ := addWord_run A X Y (dropTape w 14)
    (by decide) (by decide) (by decide) prime op.2.2.1 bu ptr.out ptr.left ptr.u u24
    init ((congrFun mu _).trans (values _ op.1))
  have my := op.2.1
  have cell := (ul.rest (b+s.mem (addr h j+1)) (by omega)).trans
    ((congrFun mu _).trans (values _ my))
  obtain ⟨r,hr,z,ez,sz,uz⟩ := addWord_run A X Y (dropTape (dropTape w 14) t)
    (by decide : 7<15) (by decide : 7<12) (by decide : 14=1 ∨ 7<14)
    prime op.2.2.2.1 (base_eq bu sl)
    ((sl 15 (by decide)).trans ptr.out) ((sl 12 (by decide)).trans ptr.right)
    ((sl 14 (by decide)).trans ptr.v) ((sl 24 (by decide)).trans u24) ul.cell cell
  refine ⟨14+(t+r),by omega,z,.seq eu (.seq el ez),
    fun i hi => (sz i (by omega)).trans ((sl i (by omega)).trans (su i hi)),?_,?_⟩
  · rw [uz.cell,show dotMod v (U j+F j)=dotMod v (U j)+dotMod v (F j) by simp [dotMod,add_mul,sum_add_distrib],dot_packet v op,add_assoc]
  · intro i hi;exact (uz.rest i hi).trans ((ul.rest i hi).trans (congrFun mu _))

set_option maxHeartbeats 750000 in
theorem increaseAll_run (U : ℕ → Fin q → ℤ) (base : Base n s) (code : h+4*k+1<radix A n)
    (fit : a+k<radix A n) (room : b+q+4*n<radix A n)
    (sep : b+q+4*n<a) (sepc : Apart h (4*k) a k)
    (r19 : s.reg 19=h) (r22 : s.reg 22=k) (r23 : s.reg 23=a) (r25 : s.reg 25=b)
    (r24 : s.reg 24=p) (prime : 2*p<radix A n) (pack : Packets s n h k R F)
    (values : Values s b n R v) (blank : ∀ i<k, s.mem (a+i)=(dotMod v (U i)).val) :
    ∃ t ≤ 33*k+3, ∃ z, Exec A X Y w (loopOver 22 gather) s t z ∧ Kept s z ∧
      Frame s z a k ∧ ∀ j<k, z.mem (a+j)=(dotMod v (U j+F j)).val := by
  let inv (i : ℕ) (mem : ℕ → ℕ) := (∀ j, j<a ∨ a+i≤j → mem j=s.mem j) ∧
    ∀ j < i, mem (a+j)=(dotMod v (U j+F j)).val
  have init : inv 0 s.mem := ⟨fun _ _ => rfl,fun _ hi => by omega⟩
  have body (i : ℕ) (hi : i<k) (u : Data) (tape : ℕ → Fin (radix A n))
      (su : Kept s u) (idx : u.reg 18=1+i) (iu : inv i u.mem) :
      ∃ t ≤ 30, ∃ z, Exec A X Y tape gather u t z ∧ Stable u z 15 ∧ inv (i+1) z.mem := by
    obtain ⟨mu,vu⟩ := iu
    unfold Apart at sepc
    have pu := pack.move (z:=u) (fun j _ _ => mu j (by omega))
    have vals : Values u b n R v := fun j hj => (mu _ (by omega)).trans (values j hj)
    obtain ⟨t,ht,z,ez,sz,post⟩ := increase_run A X Y tape U (su.base base)
      (by omega) fit room sep idx ((su 19 (by decide)).trans r19)
      ((su 23 (by decide)).trans r23) ((su 25 (by decide)).trans r25)
      ((su 24 (by decide)).trans r24) prime pu vals hi ((mu _ (by omega)).trans (blank i hi))
    refine ⟨t,ht,z,ez,sz,fun j hj => (post.rest j (by omega)).trans (mu j (by omega)),?_⟩
    intro j hj
    by_cases eq : j=i
    · subst j;exact post.cell
    · exact (post.rest _ (by omega)).trans (vu _ (by omega))
  exact loopOver_run A X Y w 30 (by decide) base (by omega) r22 inv init body

set_option maxHeartbeats 2000000 in
theorem second_run {G : Vertex n → Fin q → ℤ} {d : ℕ}
    (f₁ : 16<radix A n) (layer : Double s h R G) (vals : Values s b n R v)
    (base : Base n s) (prime : 2*p<radix A n)
    (code : h+48*n+2<radix A n) (room : d+8*n+1<radix A n)
    (sep : b+q+1≤d) (apart : Apart h (48*n+1) d (8*n))
    (r19 : s.reg 19=packetBase n h) (r20 : s.reg 20=h) (r21 : s.reg 21=d)
    (r22 : s.reg 22=s.mem (sizePtr n h)) (r23 : s.reg 23=d+4*n)
    (r24 : s.reg 24=p) (r25 : s.reg 25=b) (blank : ∀ i < 8*n, s.mem (d+i)=0) :
    ∃ t ≤ 360*n+14, ∃ z, Exec A X Y w (.seq (loopOver 22 gather) (.seq (straight shiftExtra) (.seq (loopOver 22 gather) evalPath))) s t z ∧
      Stable s z 19 ∧ Frame s z d (8*n) ∧
      ∀ x, z.mem (d+(Propose.enc n x).val)=(dotMod v (G x)).val := by
  obtain ⟨S,F,m,k,eq,zero,count,pr,U,V,pack,more,split⟩ := layer
  have lim := pr.bound
  have size := r22.trans count
  unfold Apart at apart
  obtain ⟨t,ht,u,eu,su,mu,src⟩ := gatherAll_run A X Y w base
    (by unfold packetBase;omega) (by omega) (by omega) (by omega)
    (by unfold packetBase Apart;omega) r19 size r23 r25 r24 prime pack vals
    (fun i hi => by rw [Nat.add_assoc];exact blank _ (by omega))
  let u' := calculate A X Y (dropTape w t) u shiftExtra
  have su' : Stable s u' 19 := by
    intro i hi
    simp only [u',shiftExtra,calculate,Prim.eval,Data.write,show i≠19 by omega,show i≠2 by omega,if_false]
    exact su i (by omega)
  have u19 : u'.reg 19=extra n h := by
    simp [u',shiftExtra,calculate,Prim.eval,Data.write,Op.eval,su 19 (by decide),r19,
      su 0 (by decide),su 1 (by decide),base.1,base.2.1,extra,packetBase,
      Nat.mod_eq_of_lt f₁,Nat.mod_eq_of_lt (by omega : 16*n<radix A n),
      Nat.mod_eq_of_lt (by omega : h+16*n+16*n<radix A n),
      Nat.mod_eq_of_lt (by omega : h+16*n+16*n+1<radix A n)]
    omega
  obtain ⟨l,hl,y,ey,sy,my,val⟩ := increaseAll_run A X Y (dropTape (dropTape w t) 4) U (base_eq base su')
    (by unfold extra;omega) (by omega) (by omega) (by omega)
    (by unfold extra Apart;omega) u19 ((su' 22 (by decide)).trans size) ((su' 23 (by decide)).trans r23)
    ((su' 25 (by decide)).trans r25) ((su' 24 (by decide)).trans r24) prime
    (more.move (fun i h' h'' => mu _ (by unfold extra at h' h'';omega))) (v:=v)
    (fun i hi => (mu _ (by omega)).trans (vals i hi)) src
  have my' : Frame s y (d+4*n) k := fun i hi => (my i hi).trans (mu i hi)
  have sy' : Stable s y 19 := fun i hi => (sy i (by omega)).trans (su' i hi)
  have pru := pr.move (z:=y) (fun i hi hi' => my' i (by omega))
  have init : ∀ x ∈ roots S, y.mem (d+(Propose.enc n x).val)=(dotMod v (S.pot x)).val := by
    intro x hx
    have lt := (Propose.enc n x).isLt
    rw [my' _ (by omega),blank _ (by omega)]
    simp [dotMod,zero x hx]
  obtain ⟨r,hr,z,ez,sz,mz,res⟩ := eval_general A X Y (dropTape (dropTape (dropTape w t) 4) l) pru
    (fun x => dotMod v (S.pot x)) (fun j => dotMod v (F (ticket s h j))) init
    (by
      intro i hi x yy b op
      have same : ticket s h i=ticket y h i := (my' _ (by unfold addr;omega)).symm
      rw [same];exact op.evaluated v)
    (fun i hi => by rw [split i hi];exact val i hi) (by omega) (by omega) (by omega) (by unfold Apart;omega) (by unfold Apart;omega)
    prime (base_eq base sy') ((sy' 20 (by decide)).trans r20) ((sy' 21 (by decide)).trans r21)
    ((sy' 22 (by decide)).trans size) ((sy' 23 (by decide)).trans r23) ((sy' 24 (by decide)).trans r24)
  exact ⟨t+(4+(l+r)),by omega,z,.seq eu (.seq (straight_exec A X Y _ _ _) (.seq ey ez)),fun i hi => (sz i (by omega)).trans (sy' i hi),
    fun i hi => (mz i (by omega)).trans (my' i (by omega)),fun x => by rw [←eq];exact res x (mem_univ _)⟩

end XYSort.RAM.Gap.Dual
end

-- Solutions.DualForward
section
namespace XYSort.RAM.Gap.Dual
open Finset Cross Signed MS UF OpMap
variable {n p q a h k d r j : ℕ} {s z : Data} {G B : Vertex n → Fin q → ℤ}
  {v : Fin q → ZMod p}
theorem Double.bound {R : ℕ → Fin q → ℤ} (old : Double s h R G) :
    s.mem (sizePtr n h)≤4*n := by
  obtain ⟨_,_,_,_,_,_,sz,pr,_⟩ := old
  exact sz.trans_le pr.bound

section
variable [NeZero p] (A : Program) (X Y : Fin n → ℝ) (w : ℕ → Fin (radix A n))
set_option maxHeartbeats 700000 in
theorem lastPass_run (wide : Wide n q (radix A n)) (loc : Loc n q p a d s)
    (prime : 2*p<radix A n) (layer : Double s (codeAt n false) (bank q B) G)
    (vals : Values s (workspace n) n (bank q B) v)
    (blank : ∀ i < 8*n, s.mem (destAt n q false+i)=0) :
    ∃ t ≤ 360*n+24, ∃ z, Exec A X Y w lastPass s t z ∧ Stable s z 25 ∧
      Frame s z (destAt n q false) (8*n) ∧ Pot z (destAt n q false) G v := by
  obtain ⟨u,eu,mu,su,u19,u20,u21,u22,u23,u24,u25⟩ := select_run A X Y w wide loc prime false layer.bound
  obtain ⟨a₀,a₁,a₂,a₃,a₄,a₅,a₆⟩ := wide
  have room : destAt n q false+8*n+1<radix A n := by
    unfold destAt mainDest auxDest workspace;simp only [Bool.false_eq_true,if_false];omega
  have sep : workspace n+q+1≤destAt n q false := by
    unfold destAt mainDest auxDest;simp only [Bool.false_eq_true,if_false];omega
  have code : codeAt n false+48*n+2<radix A n := by unfold codeAt;simp only [Bool.false_eq_true,if_false];omega
  have apart : Apart (codeAt n false) (48*n+1) (destAt n q false) (8*n) := by
    unfold Apart codeAt destAt mainDest auxDest workspace;simp only [Bool.false_eq_true,if_false];omega
  obtain ⟨t,ht,z,ez,sz,mz,post⟩ := second_run A X Y (dropTape w 10) (by omega)
    (layer.move (z:=u) (fun _ _ _ => congrFun mu _)) (v:=v)
    (fun i hi => (congrFun mu _).trans (vals i hi)) (base_eq loc.base su)
    prime code room sep apart u19 u20 u21 (u22.trans (congrFun mu _).symm) u23 u24 u25
    (fun i hi => (congrFun mu _).trans (blank i hi))
  exact ⟨10+t,by omega,z,.seq eu ez,fun i hi => (sz i (by omega)).trans (su i hi),
    fun i hi => (mz i hi).trans (congrFun mu _),post⟩

set_option maxHeartbeats 700000 in
theorem runBoth_run (wide : Wide n q (radix A n)) (loc : Loc n q p a d s)
    (prime : 2*p<radix A n)
    (aux : Layer s (100*n^5) (bank q (fun _ : Vertex n => 0)) B)
    (main : Double s (101*n^5) (bank q B) G)
    (zero : s.mem (workspace n)=0) (vec : PJ.Vector s (workspace n+1) v)
    (blank : ∀ i < 16*n, s.mem (auxDest n q+i)=0) :
    ∃ t ≤ 588*n+40, ∃ z, Exec A X Y w runBoth s t z ∧ Stable s z 25 ∧
      Scratch s z n q ∧ Pot z (mainDest n q) G v := by
  have init : Pot s (auxDest n q) (fun _ : Vertex n => 0) v := by
    intro x
    have hx := (Propose.enc n x).isLt
    simp [blank _ (by omega : (Propose.enc n x).val<16*n),dotMod]
  obtain ⟨t,ht,u,eu,su,mu,vu⟩ := evaluate_run A X Y w true wide loc prime aux
    (bank_values zero vec init) (fun i hi => blank i (by omega))
  change Frame s u (auxDest n q) (8*n) at mu
  have fr := Scratch.frame (aux:=true) mu
  have uv : PJ.Vector u (workspace n+1) v := by
    intro i
    have := i.isLt
    rw [mu _ (by unfold auxDest;omega),vec]
  have values := bank_values ((mu _ (by unfold auxDest;omega)).trans zero) uv vu
  have pad : ∀ i < 8*n, u.mem (mainDest n q+i)=0 := by
    intro i hi
    rw [mu _ (by unfold mainDest;omega),mainDest,Nat.add_assoc,blank _ (by omega)]
  have wide' := wide
  obtain ⟨a₀,a₁,a₂,a₃,a₄,a₅,a₆⟩ := wide'
  obtain ⟨k,hk,z,ez,sz,mz,vz⟩ := lastPass_run A X Y (dropTape w t) wide
    (loc.move su (by decide)) prime (main.move (fun i hi _ => fr i (by unfold workspace slots;omega))) values pad
  exact ⟨t+k,by omega,z,.seq eu ez,fun i hi => (sz i hi).trans (su i hi),
    fr.trans (Scratch.frame (aux:=false) mz),vz⟩

theorem transfer_high (wide : Wide n q (radix A n)) (loc : Loc n q p a d s)
    (back : Bool) (lo : workspace n+1+q≤a) (fit : a+q<radix A n)
    (read : ∀ j < q, s.mem ((if back then workspace n+1 else a)+j)<radix A n) :
    let src := if back then workspace n+1 else a
    let dst := if back then a else workspace n+1
    ∃ t ≤ 8*q+3, ∃ z, Exec A X Y w (transfer back) s t z ∧ Stable s z 18 ∧
      Frame s z dst q ∧ ∀ j < q, z.mem (dst+j)=s.mem (src+j) := by
  obtain ⟨a₀,a₁,a₂,a₃,a₄,a₅,a₆⟩ := wide
  let src := if back then workspace n+1 else a
  let dst := if back then a else workspace n+1
  have top : workspace n+1+q<radix A n := by unfold workspace;omega
  have action (j : ℕ) (hj : j<q) (u : Data) (tape : ℕ → Fin (radix A n))
      (su : Kept s u) (idx : u.reg 18=1+j) (mu : Frame s u dst j) :
      ∃ t ≤ 5, ∃ z, Exec A X Y tape (straight (copyOp back)) u t z ∧ Stable u z 15 ∧
        Updated u z (dst+j) (s.mem (src+j)) := by
    have eq : u.mem (src+j)=s.mem (src+j) := mu _ (by unfold src dst;split <;> omega)
    obtain ⟨z,ez,sz,post⟩ := transfer_step A X Y tape (su.base loc.base) back
      ((su 62 (by decide)).trans loc.vec) ((su 52 (by decide)).trans loc.b) idx
      (by omega) (by omega) (eq.trans_lt (read j hj))
    rw [←eq]
    exact ⟨5,le_rfl,z,ez,sz,post⟩
  obtain ⟨t,ht,z,ez,sz,post⟩ := writeAll A X Y w 5 (by decide) loc.base
    (by omega) loc.dim (fun j => s.mem (src+j)) action
  exact ⟨t,ht,z,ez,fun i hi => sz i (by omega),post⟩

theorem finish_high (loc : Loc n q p a d s) (prime : 2*p<radix A n)
    (fit : mainDest n q+4*n<radix A n) (sep : mainDest n q+4*n≤d) (top : d+2*n<radix A n)
    (pot : Pot s (mainDest n q) G v) :
    ∃ t ≤ 26*n+3, ∃ z, Exec A X Y w finish s t z ∧ Stable s z 18 ∧ Frame s z d (2*n) ∧
      PJ.Values z d (output G) v := by
  let f (i : ℕ) := (s.mem (mainDest n q+i)+p-s.mem (mainDest n q+i+2*n))%p
  have eq (x : Signed.Input n) : f (PJ.idx x)=(dotMod v (output G x)).val := by
    have left := pot (false,x)
    have right := pot (true,x)
    rw [pos_code] at left;rw [neg_code,←Nat.add_assoc] at right
    rw [output,dot_sub,←forward_sub,←left,←right]
  have action (i : ℕ) (hi : i<2*n) (u : Data) (tape : ℕ → Fin (radix A n))
      (su : Kept s u) (idx : u.reg 18=1+i) (mu : Frame s u d i) :
      ∃ t ≤ 10, ∃ z, Exec A X Y tape (straight takeDiff) u t z ∧ Stable u z 15 ∧
        Updated u z (d+i) (f i) := by
    obtain ⟨x,rfl⟩ := cover_idx hi
    have vu : Pot u (mainDest n q) G v := fun y => (mu _ (by have := (Propose.enc n y).isLt;omega)).trans (pot y)
    have lu := loc.move (m:=18) (fun j hj => su j (by omega)) (by decide)
    obtain ⟨z,ez,sz,out⟩ := takeDiff_run A X Y tape lu prime fit (by omega) x idx vu
    rw [eq x]
    exact ⟨10,le_rfl,z,ez,sz,out⟩
  have lim : 2*n+1<radix A n := by unfold mainDest auxDest workspace at fit;omega
  obtain ⟨t,ht,z,ez,sz,mz,post⟩ := writeAll A X Y w 10 (by decide) loc.base lim loc.half f action
  exact ⟨t,by omega,z,ez,fun i hi => sz i (by omega),mz,fun x =>
    (post _ (idx_bound x)).trans (eq x)⟩

end
variable {M : ℕ} (A : Program) (X Y : Fin n → ℝ)
set_option maxHeartbeats 1800000 in
theorem forward_run (tag : Fin M → Fin (matchingCount n)) (P Q : Fin M → IndexPair n)
    (G : Vertex n → Fin q → ℤ) (hn : 200≤n) (hq : q≤6*n^2) (cap : n^6<radix A n) :
    Forward A X Y tag P Q G forwardCode := by
  intro p hp prime v a d w s base old src fit lo hi rp rq ra rd vector
  have wide := wide_of hn hq cap
  obtain ⟨a₀,a₁,a₂,a₃,a₄,a₅,a₆⟩ := wide
  have wide := wide_of hn hq cap
  have before : workspace n+slots n q≤a := by unfold workspace slots;omega
  obtain ⟨u,eu,mu,su,lu⟩ := regs_run A X Y w wide base rp rq ra rd
  obtain ⟨t,ht,x,ex,sx,mx,blank⟩ := clean_run A X Y (dropTape w 19) wide lu
  let tape := dropTape (dropTape w 19) t
  have read (j : Fin q) : x.mem (a+j.val)=(v j).val := by
    have := j.isLt
    rw [mx _ (by omega),mu]
    exact vector j
  obtain ⟨k,hk,y,ey,sy,my,values⟩ := transfer_high A X Y tape wide
    (lu.move sx (by decide)) false (by unfold slots at before;omega) fit (fun j hj =>
      (read ⟨j,hj⟩).trans_lt ((v _).val_lt.trans (by omega : p<radix A n)))
  change Frame x y (workspace n+1) q at my
  have vec : PJ.Vector y (workspace n+1) v :=
    fun j => (values _ j.isLt).trans (read j)
  have zero : y.mem (workspace n)=0 := by
    rw [my _ (by omega)]
    simpa using blank 0 (by unfold slots;omega)
  have pad : ∀ j < 16*n, y.mem (auxDest n q+j)=0 := by
    intro j hj
    rw [my _ (by unfold auxDest;omega),
      show auxDest n q+j=workspace n+(q+1+j) by unfold auxDest;omega,blank _ (by unfold slots;omega)]
  have fr : Scratch s y n q := by
    intro j hj
    rw [my _ (by unfold slots at hj;omega),mx j hj,mu]
  obtain ⟨B,aux,main⟩ := old
  have ly := (lu.move sx (by decide)).move sy (by decide)
  obtain ⟨r,hr,o,eo,so,mo,val⟩ := runBoth_run A X Y (dropTape tape k) wide ly prime
    (aux.move (fr.code wide true)) (main.move (fun i hi _ => fr i (by unfold workspace slots;omega))) zero vec pad
  obtain ⟨b,hb,z,ez,sz,mz,res⟩ := finish_high A X Y (dropTape (dropTape tape k) r)
    (ly.move so (by decide)) prime (by unfold mainDest auxDest workspace;omega)
    (by unfold mainDest auxDest workspace;omega) hi val
  refine ⟨19+(t+(k+(r+b))),?_,z,.seq eu (.seq ex (.seq ey (.seq eo ez))),?_,
    ?_,protected_by_frame wide (fr.trans mo) mz,res⟩
  · unfold cost
    unfold slots at ht
    omega
  · intro j hj; rw [sz j (by omega),so j (by omega),sy j (by omega),sx j (by omega),su j (by omega)]
  · have all := fr.trans mo
    exact ⟨B,aux.move (fun i h h' => (mz i (by unfold sizePtr at h';omega)).trans
      (all.code wide true i h h')),main.move (fun i h h' => (mz i (by omega)).trans
      (all i (by unfold workspace slots;omega)))⟩

end XYSort.RAM.Gap.Dual
end

-- Solutions.GapColLoop
section
namespace XYSort.RAM.GCols
open MS Finset Cut BlockDraw Gap
variable {n k j m q p M : ℕ} {s z : Data}
def Keep (I : ℕ → Prop) (s z : Data) :=
  ∀ j, j<2 ∨ j=9 ∨ 57<j ∧ I j → z.reg j=s.reg j

theorem Keep.base {I} (h : Keep I s z) (b : Base n s) : Base n z :=
  ⟨(h _ (.inl (by decide))).trans b.1,(h _ (.inl (by decide))).trans b.2.1,
    (h _ (.inr (.inl rfl))).trans b.2.2⟩

variable (A : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix A n))
set_option maxHeartbeats 900000 in
theorem loop_run {m : ℕ} (I : ℕ → Prop) (body : Cmd) (cost : Fin m → ℕ)
    (base : Base n s) (len : s.reg k=m) (jk : j≠k) (big : 57<j) (last : 57<k)
    (free : ¬I j) (fixed : I k) (space : 1+m<radix A n)
    (J : ℕ → (ℕ → ℕ) → Prop) (init : J 0 s.mem)
    (run : ∀ i : Fin m, ∀ (v : Data) (w : ℕ → Fin (radix A n)), Keep I s v →
      v.reg j=1+i.val → J i.val v.mem →
      ∃ t ≤ cost i, ∃ z, Exec A X Y w body v t z ∧ Keep I v z ∧ z.reg j=1+i.val ∧
        J (i.val+1) z.mem) :
    ∃ t≤(∑ i, cost i)+3*m+3, ∃ z, Exec A X Y tape (loop j k body) s t z ∧ Keep I s z ∧ J m z.mem := by
  let a := s.write (radix A n) j 1
  let Inv (i : ℕ) (v : Data) := Keep I s v ∧ J i v.mem
  let limit (i : ℕ) := if h : i<m then cost ⟨i,h⟩ else 0
  have start : Inv 0 a := ⟨fun u hu => if_neg (by rintro rfl;rcases hu with h|h|h; omega; omega; exact free h.2),init⟩
  have ind (i) (hi : i<m) (v : Data) (w : ℕ → Fin (radix A n)) (idx : v.reg j=1+i)
      (endp : v.reg k=1+m-1) (unit : v.reg 1=1) (iv : Inv i v) :
      ∃ t z, Exec A X Y w body v t z ∧ 0≤t ∧ t≤limit i ∧ z.reg j=1+i ∧ z.reg k=1+m-1 ∧
        z.reg 1=1 ∧ Inv (i+1) (z.write (radix A n) j (1+i+1)) := by
    obtain ⟨t,ht,z,ez,sz,iz,mz⟩ := run ⟨i,hi⟩ v w iv.1 idx iv.2
    refine ⟨t,z,ez,Nat.zero_le _,by rw [show limit i=cost ⟨i,hi⟩ from dif_pos hi];exact ht,iz,
      (sz _ (.inr (.inr ⟨last,fixed⟩))).trans endp,(sz _ (.inl (by decide))).trans unit,?_,mz⟩
    intro u hu
    simp only [Data.write,if_neg (show u≠j by rintro rfl;rcases hu with h|h|h; omega; omega; exact free h.2)]
    exact (sz _ hu).trans (iv.1 _ hu)
  obtain ⟨t,z,ez,_,ht,_,_,_,out⟩ := exec_range_bounds (cur:=j) (last:=k) (one:=1)
    (base:=1) (m:=m) A X Y (dropTape tape 1) a body Inv (fun _ => 0) limit jk (by omega)
    (by omega) space (by simp [a,Data.write,Nat.mod_eq_of_lt (by omega : 1<radix A n)])
    (by rw [start.1 _ (.inr (.inr ⟨last,fixed⟩)),len];omega)
    (start.1.base base).2.1 start ind
  have sum : ∑ i∈range m, limit i=∑ i, cost i := by
    rw [←Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl (fun i _ => dif_pos i.isLt)
  unfold rangeCost at ht
  rw [sum] at ht
  exact ⟨1+t,by omega,z,.seq (.prim (.const j 1)) ez,out⟩

end XYSort.RAM.GCols
end

-- Solutions.GapColRun
section
namespace XYSort.RAM.GCols
open MS Blocks Finset Cut Cut.Columns Gap Cross Signed
open scoped Classical
variable {n M k q p m : ℕ} {G : Type} {good : Finset (Fin M)}
theorem space (A : Program) (hn : 5000≤n) (hf : 70≤A.factor) (lim : q+m≤14*n) :
    Space n m q (n^10) (radix A n) := by
  have big := radix_power_lt A n (by omega : 11≤A.factor+1)
  have sp : 5000≤n^2 := hn.trans (Nat.le_self_pow (by decide) _)
  have le : n^5≤n^10 := Nat.pow_le_pow_right (by omega) (by decide)
  have high : 500*n^10 ≤ n^11 := by
    rw [pow_succ' n 10];exact Nat.mul_le_mul_right _ (by omega)
  refine ⟨hn,lim,?_,?_,?_,by omega,by omega,by positivity⟩
  · rw [sq];exact Nat.mul_le_mul_right _ hn
  · rw [show n^4=n^2*n^2 by ring];exact Nat.mul_le_mul_right _ sp
  · rw [pow_succ' n 4];exact Nat.mul_le_mul_right _ (by omega)

end XYSort.RAM.GCols
end

-- Solutions.LocalSite
section
namespace XYSort.RAM.PCols
open Blocks Finset Cut.Columns
variable {M n : ℕ} {G : Type} {A : Plan M G} {e : Order A n}
    {s z : Data} {rank : A.P → ℕ}
theorem Site.move (a : Site n s A e rank) (hn : 5000≤n) (hm : M≤n^2)
    (piv : ∀ j, 28*n^5≤j → j<30*n^5 → z.mem j=s.mem j)
    (mem : ∀ j, 214*n^5≤j → j<247*n^5 → z.mem j=s.mem j) :
    Site n z A e rank := by
  have room : 5000*n^2≤n^5 := by
    rw [show n^5=n^3*n^2 by ring]
    exact Nat.mul_le_mul_right _ (hn.trans (Nat.le_self_pow (by decide) _))
  have pos : 0<n^2 := by positivity
  have count : A.P.card≤M := by simpa using card_le_univ A.P
  have small := a.size
  refine ⟨⟨?_,?_,?_⟩,small,a.num,?_,?_,?_,?_,?_⟩
  · intro i;rw [piv _ (by unfold PJ.flags;omega) (by unfold PJ.flags;omega),a.piv.flag]
  · rw [piv _ (by unfold PJ.flags;omega) (by unfold PJ.flags;omega),a.piv.count]
  · intro i;rw [piv _ (by unfold PJ.listBase;omega) (by unfold PJ.listBase;omega),a.piv.list]
  · intro i;rw [mem _ (by omega) (by omega),a.bins]
  · intro j hj;rw [mem _ (by omega) (by omega),a.id j hj]
  · intro j;rw [mem _ (by omega) (by omega),a.pos]
  · intro j;have := a.num j;rw [mem _ (by omega) (by omega),a.ptr]
  · intro j;have := a.num j
    rw [mem _ (by unfold pivotAddress Bins.record;omega)
      (by unfold pivotAddress Bins.record Bins.stride digitRounds;omega),a.col]

end XYSort.RAM.PCols
end

-- Solutions.RatioSlide
section
namespace XYSort.RAM.Ratio
open FP MS PJ PJ.GP
variable {n p q k i a b : ℕ} {x : ℤ}
theorem read_clipped {s : Data} (hp : 0<p) (vx : Code s p a x) (f : Fits p x)
    (hi : i<q) (le : k≤ i) :
    s.mem (a+min (p-1) (i-k))=bitDigit q i (2^k*x) := by
  rw [upper x hi le]
  apply Int.ofNat_inj.mp
  rw [vx.bit (by omega),cast_res,pow_one]
  by_cases hc : p-1≤ i-k
  · rw [min_eq_left hc,high_bits f le_rfl,high_bits f hc]
  rw [min_eq_right (by omega)]

variable (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n)) (s : Data)
set_option maxHeartbeats 950000 in
theorem bit_run (hp : 0<p) (ha : a+p<radix U n) (lt : q<radix U n)
    (hi : i<q) (base : Base n s) (ri : s.reg 2=i) (rk : s.reg 36=k)
    (r37 : s.reg 37=p-1) (ra : s.reg 39=a) (vx : Code s p a x) (f : Fits p x) :
    ∃ z, Exec U X Y tape slideBit s 6 z ∧ z.mem=s.mem ∧ Steady s z ∧
      z.reg 4=bitDigit q i (2^k*x) := by
  by_cases le : k≤ i
  · let v := s.write (radix U n) 6 (s.reg 2+radix U n-s.reg 36)
    have ev : Exec U X Y (dropTape tape 1) (.bin 6 .sub 2 36) s 1 v := .prim _
    have v6 : v.reg 6=i-k := by
      change (s.reg 2+radix U n-s.reg 36)%radix U n=_
      rw [ri,rk,sub_exact le (by omega)]
    have v37 : v.reg 37=p-1 := r37
    have sv : Steady s v := by
      intro j hj;simp only [v,Data.write,if_neg (show j≠6 by omega)]
    let τ := dropTape (dropTape tape 1) 1
    have cl : ∃ w, Exec U X Y τ clip v 2 w ∧ w.mem=v.mem ∧ Steady v w ∧
        w.reg 6=min (p-1) (i-k) := by
      by_cases cmp : p-1≤ i-k
      · refine ⟨_,.ifTrue (by omega) (.prim (.bin 6 .add 37 9)),rfl,?_,?_⟩
        · intro j hj
          exact if_neg (show j≠6 by omega)
        · change (v.reg 37+v.reg 9)%radix U n=_
          rw [v37,sv _ (by decide),base.2.2,add_zero,Nat.mod_eq_of_lt (by omega),min_eq_left cmp]
      · exact ⟨v,.ifFalse (by omega) .skip,rfl,fun _ _ => rfl,by rw [v6,min_eq_right (by omega)]⟩
    obtain ⟨w,ew,mw,sw,w6⟩ := cl
    let z := calculate U X Y (dropTape τ 2) w fetchOps
    have ez : Exec U X Y (dropTape τ 2) (straight fetchOps) w 2 z := straight_exec U X Y _ _ _
    have sz : Steady w z := by
      intro j hj
      simp only [z,fetchOps,calculate,Prim.eval,Data.write,if_neg (show j≠4 by omega),
        if_neg (show j≠7 by omega)]
    refine ⟨z,.ifTrue (by omega) (.seq ev (.seq ew ez)),mw,(sv.trans sw).trans sz,?_⟩
    have e : w.mem (a+min (p-1) (i-k))=s.mem (a+min (p-1) (i-k)) := congrFun mw _
    have l := vx.nat (show min (p-1) (i-k)<p by omega)
    have big : 1<radix U n := by have := Nat.zero_lt_of_lt hi;omega
    simp (config:={decide:=true}) only [z,fetchOps,calculate,Prim.eval,Data.write,Op.eval,if_true,
      if_false,w6,((sv.trans sw) _ (by decide)).trans ra,
      Nat.mod_eq_of_lt (show a+min (p-1) (i-k)<radix U n by omega),e,Nat.mod_eq_of_lt (l.trans_lt big)]
    exact read_clipped hp vx f hi le
  · refine ⟨_,.ifFalse (by omega) (straight_exec U X Y zeros _ _),rfl,?_,?_⟩
    · intro j hj
      simp only [zeros,calculate,Prim.eval,Data.write,if_neg (show j≠4 by omega)]
    · exact (Nat.zero_mod _).trans (leading x hi (by omega)).symm

theorem slide_run (hp : 0<p) (hq : 0<q) (ha : a+p<radix U n) (hb : b+q<radix U n)
    (base : Base n s) (rq : s.reg 35=q) (rk : s.reg 36=k)
    (r37 : s.reg 37=p-1) (ra : s.reg 39=a) (rb : s.reg 46=b)
    (vx : Code s p a x) (f : Fits p x) (apart : Apart a p b q) :
    ∃ z, Exec U X Y tape slide s (tabTime q 6) z ∧ Stable s z 21 ∧
      Frame s z b q ∧ Code z q b (2^k*x) := by
  let out (i : Fin q) := bitDigit q i.val (2^k*x)
  suffices ∃ z, Exec U X Y tape slide s (tabTime q 6) z ∧ Stable s z 21 ∧
      Frame s z b q ∧ ∀ i, z.mem (b+i.val)=out i by
    obtain ⟨z,ez,sz,fz,oz⟩ := this
    exact ⟨z,ez,sz,fz,fun i hi => oz ⟨i,hi⟩⟩
  apply tabulate_run U X Y tape s _ _ out (by decide) (by decide) base hq hb rq rb
  intro i w τ cur sw fw
  obtain ⟨z,ez,mz,sz,out⟩ := bit_run U X Y τ w hp ha (by omega : q<radix U n) i.isLt
    (base_keep base sw) cur ((sw _ (by decide)).trans rk) ((sw _ (by decide)).trans r37)
    ((sw _ (by decide)).trans ra) (code_move vx fw (by unfold Apart at *;omega)) f
  exact ⟨z,ez,mz,sz.st,(sz _ (by decide)).trans cur,sz _ (by decide),out⟩

end XYSort.RAM.Ratio
end

-- Solutions.RatioCalls
section
namespace XYSort.RAM.Ratio
open FP MS PJ
variable {n p q k a b e i j l m r w N : ℕ} {x y : ℤ} {s z v : Data}
structure Pin (s : Data) (i x : ℕ) : Prop where
  hi : i=9 ∨ 63< i
  get : s.reg i=x

def copyTime (q : ℕ) := 5+tabTime q 6

variable (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n)) (s : Data)
set_option maxHeartbeats 950000 in
theorem copy_run (base : Base n s) (src : Pin s i a) (width : Pin s j p)
    (shift : Pin s l k) (dst : Pin s m b) (len : Pin s r q)
    (hp : 0<p) (hq : 0<q) (ha : a+p<radix U n) (hb : b+q<radix U n) (hk : k<radix U n)
    (vx : Code s p a x) (f : Fits p x) (apart : Apart a p b q) :
    ∃ z, Exec U X Y tape (copy i j l m r) s (copyTime q) z ∧ Stable s z 63 ∧
      Frame s z b q ∧ Code z q b (2^k*x) := by
  let v := calculate U X Y tape s (slideOps i j l m r)
  have ev : Exec U X Y tape (straight (slideOps i j l m r)) s 5 v := straight_exec U X Y _ _ _
  have sv : Stable s v 63 := by
    intro t ht
    simp only [v,slideOps,calculate,Prim.eval,Data.write,if_false,show t≠35 by omega,show t≠36 by omega,
      show t≠37 by omega,show t≠39 by omega,show t≠46 by omega]
  have regs : v.reg 35=q ∧ v.reg 36=k ∧ v.reg 37=p-1 ∧ v.reg 39=a ∧ v.reg 46=b := by
    have hi := src.hi
    have hj := width.hi
    have hl := shift.hi
    have hm := dst.hi
    simp (config:={decide:=true}) only [v,slideOps,calculate,Prim.eval,Data.write,Op.eval,if_true,if_false,
      len.get,shift.get,width.get,src.get,dst.get,base.2.1,base.2.2,add_zero,
      show l≠35 by omega,show j≠35 by omega,show j≠36 by omega,
      show i≠35 by omega,show i≠36 by omega,show i≠37 by omega,
      show m≠35 by omega,show m≠36 by omega,show m≠37 by omega,show m≠39 by omega,
      Nat.mod_eq_of_lt (show a<radix U n by omega),Nat.mod_eq_of_lt (show b<radix U n by omega),
      Nat.mod_eq_of_lt (show q<radix U n by omega),Nat.mod_eq_of_lt hk,dec hp (by omega : p<radix U n),and_self]
  obtain ⟨r35,r36,r37,r39,r46⟩ := regs
  obtain ⟨z,ez,sz,fz,out⟩ := slide_run U X Y (dropTape tape 5) v hp hq ha hb (base_keep base sv)
    r35 r36 r37 r39 r46 vx f apart
  exact ⟨z,.seq ev ez,stable_trans sv sz le_rfl (by decide),fz,out⟩

end XYSort.RAM.Ratio
end

-- Solutions.RatioMath
section
namespace XYSort.RAM.Ratio
open FP MS
variable {Q h B u : ℕ} {x D : ℤ}
theorem source_fit (hx : x.natAbs<2^h) (hw : h+2≤Q) : Fits Q x := by
  have lt : |x|<(2:ℤ)^h := by rw [← Int.natCast_natAbs]; exact_mod_cast hx
  have le : (2:ℤ)^h ≤ 2^(Q-1) := pow_le_pow_right₀ (by decide) (by omega)
  exact ⟨(abs_lt.mp (lt.trans_le le)).1.le,(abs_lt.mp (lt.trans_le le)).2⟩

end XYSort.RAM.Ratio
end

-- Solutions.PackedInput
section
namespace XYSort.RAM.Packed
open MS
def digit (n k : ℕ) (x : ℤ) : ℕ :=
  (x / (base n : ℤ)^k % (base n : ℤ)).toNat

def WordsAt {r : ℕ} (s : Data) (n a : ℕ) (x : Fin r → ℤ) : Prop :=
  ∀ i, ∀ k < width n, s.mem (a+i.val*width n+k)=digit n k (x i)

def Input {q g : ℕ} (s : Data) (n : ℕ) (u : Fin q → ℤ) (d : Fin g → ℤ) : Prop :=
  WordsAt s n (320*n^5) u ∧ WordsAt s n (321*n^5) d

theorem base_pos (n : ℕ) : 0<base n := Nat.two_pow_pos _

theorem digit_lt (n k : ℕ) (x : ℤ) : digit n k x<base n := by
  have pos : (0 : ℤ)<base n := by exact_mod_cast base_pos n
  have less := Int.emod_lt_of_pos (x/(base n : ℤ)^k) pos
  unfold digit;omega

end XYSort.RAM.Packed
end

-- Solutions.RestoreCounter
section
namespace XYSort.RAM.Restore
open FP MS Packed Finset
variable {n i t h b w a m : ℕ} {s z : Data} {x y : ℤ}
def Counts (s : Data) (n h b : ℕ) (x : ℤ) :=
  ∃ c : ℕ → ℤ, (∀ i<Packed.width n, s.mem (h+i)=(c i : ZMod (n^12)).val ∧ (c i).natAbs≤b) ∧
    ∑ i ∈ range (Packed.width n), (base n:ℤ)^i*c i=x

theorem Counts.move (c : Counts s n h b x) (f : ∀ k, h≤k → k<h+Packed.width n → z.mem k=s.mem k) :
    Counts z n h b x := by
  obtain ⟨v,hv,e⟩ := c
  exact ⟨v,fun i hi => by rw [f _ (by omega) (by omega)];exact hv i hi,e⟩

theorem Counts.blank (f : ∀ i<Packed.width n, s.mem (h+i)=0) : Counts s n h 0 0 := by
  refine ⟨fun _ => 0,fun i hi => ?_,by simp⟩
  simp [f i hi]

def signed (neg : Bool) (x : ℤ) := if neg then -x else x

theorem Counts.bump [NeZero (n^12)] (c : Counts s n h b x) (neg : Bool)
    (lo : i<Packed.width n) (le : t≤base n)
    (mem : ∀ k, z.mem k=if k=h+i then
      (((s.mem k : ℕ) : ZMod (n^12))+(signed neg t : ZMod (n^12))).val else s.mem k) :
    Counts z n h (b+base n) (x+(base n:ℤ)^i*signed neg t) := by
  obtain ⟨v,hv,e⟩ := c
  refine ⟨fun j => v j+if j=i then signed neg t else 0,fun j hj => ?_,?_⟩
  · have ⟨eq,size⟩ := hv j hj
    dsimp only
    rw [mem]
    by_cases l : j=i
    · subst j
      rw [if_pos rfl,if_pos rfl,eq,ZMod.natCast_zmod_val,Int.cast_add]
      exact ⟨rfl,(Int.natAbs_add_le _ _).trans (Nat.add_le_add size
        (by cases neg <;> simpa [signed] using le))⟩
    · rw [if_neg (by omega),if_neg l,add_zero,eq]
      exact ⟨rfl,by omega⟩
  · simp [mul_add,sum_add_distrib,e,mul_ite,lo]

def weight (n j t : ℕ) := t*2^(j%ell n)

theorem weight_lt (he : 0<ell n) (ht : t≤1) (j : ℕ) : weight n j t<base n := by
  have ex := Nat.mod_lt j he
  exact (Nat.mul_le_mul_right _ ht).trans_lt (by
    rw [one_mul];exact Nat.pow_lt_pow_right (by decide : 1<2) ex)

theorem value_weight (n j t : ℕ) (neg : Bool) :
    (base n:ℤ)^(j/ell n)*signed neg (weight n j t)=signed neg ((2:ℤ)^j*t) := by
  have eq : (base n:ℤ)^(j/ell n)*(weight n j t:ℤ)=(2:ℤ)^j*t := by
    simp only [base,weight,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,←pow_mul]
    rw [mul_comm (t:ℤ),←mul_assoc,←pow_add,Nat.div_add_mod]
  cases neg <;> simp [signed,eq]

theorem prefix_next (l : ℕ) (x : ℤ) :
    x%(2:ℤ)^(l+1)=x%2^l+2^l*(x/2^l%2) := by
  have e := Int.emod_add_mul_ediv x (2^l)
  have g := Int.emod_add_mul_ediv (x/2^l) 2
  have f := Int.emod_add_mul_ediv x (2^(l+1))
  rw [pow_succ,←Int.ediv_ediv_of_nonneg (by positivity)] at f
  rw [pow_succ]
  linear_combination f-e-(2:ℤ)^l*g

theorem prefix_last (f : Fits w x) :
    x=x%2^(w-1)-2^(w-1)*(x/2^(w-1)%2) := by
  have e := Int.emod_add_mul_ediv x (2^(w-1))
  rw [high_bits f le_rfl] at e ⊢
  by_cases l : x<0 <;> simp [l] at e ⊢ <;> omega

end XYSort.RAM.Restore
end

-- Solutions.RestoreStep
section
namespace XYSort.RAM.Restore
open FP MS Packed Finset
variable {n i t h b w a m r N : ℕ} {s z : Data} {x y : ℤ}
structure Space (n N : ℕ) : Prop where
  hn : 0<n
  ell : 0<XYSort.ell n
  digits : Packed.base n≤n^12
  fit : Packed.width n*XYSort.ell n<N
  cap : 2*n^12<N

def Guard (s z : Data) := ∀ j, j<4 ∨ 6<j → z.reg j=s.reg j

theorem mod_neg {p u g : ℕ} (hu : u<p) (hg : g<p) (cap : 2*p<N) :
    (((u+p)%N+N-g)%N%p)%N=((u:ZMod p)+(signed true g : ZMod p)).val := by
  rw [Nat.mod_eq_of_lt (show u+p<N by omega),PJ.GP.sub_exact (by omega) (by omega),
    Nat.mod_eq_of_lt (show (u+p-g)%p<N by have := Nat.mod_lt (u+p-g) (by omega : 0<p);omega),
    ←ZMod.val_natCast]
  simp [Nat.cast_sub (by omega : g≤u+p),signed,sub_eq_add_neg]

theorem mod_pos {p u g : ℕ} (hu : u<p) (hg : g<p) (cap : 2*p<N) :
    (((u+0)%N+g)%N%p)%N=((u:ZMod p)+(signed false g : ZMod p)).val := by
  rw [add_zero,Nat.mod_eq_of_lt (show u<N by omega),Nat.mod_eq_of_lt (show u+g<N by omega),
    Nat.mod_eq_of_lt (show (u+g)%p<N by have := Nat.mod_lt (u+g) (by omega : 0<p);omega),
    ←ZMod.val_natCast]
  simp [signed]

variable (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n)) (s : Data)
set_option maxHeartbeats 1400000 in
theorem scatterOne (neg : Bool) (sp : Space n (radix U n))
    (fa : a+w<radix U n) (fh : h+Packed.width n<radix U n)
    (lo : r+w≤Packed.width n*ell n) (hi : i<w)
    (base0 : Base n s) (ra : s.reg 22=a) (rr : s.reg 23=r)
    (rh : s.reg 70=h) (rp : s.reg 74=n^12) (re : s.reg 168=ell n)
    (ri : s.reg 2=i) (c : Counts s n h b x) (vx : Code s w a y) :
    ∃ z, Exec U X Y tape (straight (scatterOps neg)) s 12 z ∧ Guard s z ∧
      Frame s z h (Packed.width n) ∧
      Counts z n h (b+Packed.base n) (x+signed neg (2^(r+i)*(y/2^i%2))) := by
  let j := (r+i)/ell n
  let t := s.mem (a+i)
  let g := weight n (r+i) t
  let u := s.mem (h+j)
  have np : NeZero (n^12) := ⟨by have := sp.hn;positivity⟩
  have jt : j<Packed.width n := (Nat.div_lt_iff_lt_mul sp.ell).mpr (by omega)
  have lt : t≤1 := vx.nat hi
  have vg : g<Packed.base n := weight_lt sp.ell lt _
  have gt := vg.trans_le sp.digits
  have vu : u<n^12 := by
    obtain ⟨f,hf,_⟩ := c
    unfold u;rw [(hf _ jt).1];exact ZMod.val_lt _
  let z := calculate U X Y tape s (scatterOps neg)
  have ez : Exec U X Y tape (straight (scatterOps neg)) s 12 z := straight_exec U X Y _ _ _
  have sz : Guard s z := by
    intro k hk
    simp only [z,scatterOps,calculate,Prim.eval,Data.write,Data.store,if_false,show k≠4 by omega,
      show k≠5 by omega,show k≠6 by omega]
  have cap := sp.cap
  have fit := sp.fit
  have mem (k : ℕ) : z.mem k=if k=h+j then
      ((u : ZMod (n^12))+(signed neg g : ZMod (n^12))).val else s.mem k := by
    have rem : (r+i)%ell n<radix U n := (Nat.mod_le _ _).trans_lt (by omega)
    have tt : s.mem (a+i)=t := rfl
    have uu : s.mem (h+j)=u := rfl
    have jj : (r+i)/ell n=j := rfl
    have gg : t <<< ((r+i)%ell n)=g := Nat.shiftLeft_eq _ _
    cases neg <;>
      simp (config:={decide:=true}) only [z,scatterOps,calculate,Prim.eval,Data.write,Data.store,
        Op.eval,if_false,if_true,ri,ra,rr,rh,rp,re,base0.2.2,tt,jj,gg,uu,
        Nat.mod_eq_of_lt (show a+i<radix U n by omega),Nat.mod_eq_of_lt (show t<radix U n by omega),
        Nat.mod_eq_of_lt (show r+i<radix U n by omega),Nat.mod_eq_of_lt rem,
        Nat.mod_eq_of_lt (show j<radix U n by omega),Nat.mod_eq_of_lt (show h+j<radix U n by omega),
        Nat.mod_eq_of_lt (show g<radix U n by omega),Nat.mod_eq_of_lt (show u<radix U n by omega)]
    · rw [mod_pos vu gt cap]
    · rw [mod_neg vu gt cap]
  refine ⟨z,ez,sz,fun k hk => by have hj := Nat.zero_le j; rw [mem,if_neg (by omega)],?_⟩
  have out := c.bump (z:=z) neg jt vg.le (by
    intro k
    rw [mem]
    split
    next eq => rw [eq]
    rfl)
  change Counts z n h _ (x+(Packed.base n:ℤ)^((r+i)/ell n)*signed neg (weight n (r+i) t)) at out
  rw [value_weight,show (t:ℤ)=y/2^i%2 from vx.bit hi] at out
  exact out

end XYSort.RAM.Restore
end

-- Solutions.RestoreScatter
section
namespace XYSort.RAM.Restore
open FP MS Packed Finset PJ
variable {n i t h b w a m r N : ℕ} {s z : Data} {x y : ℤ}
def scatterTime (w : ℕ) := 3+((15*(w-1)+2)+12)

variable (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n)) (s : Data)
set_option maxHeartbeats 1500000 in
theorem scatter_run (sp : Space n (radix U n))
    (fa : a+w<radix U n) (fh : h+Packed.width n<radix U n)
    (sep : h+Packed.width n≤a) (lo : r+w≤Packed.width n*ell n) (hw : 2≤w)
    (base0 : Base n s) (ra : s.reg 22=a) (rr : s.reg 23=r) (rw : s.reg 165=w)
    (rh : s.reg 70=h) (rp : s.reg 74=n^12) (re : s.reg 168=ell n)
    (c : Counts s n h b x) (vx : Code s w a y) (fit : Fits w y) :
    ∃ z, Exec U X Y tape scatter s (scatterTime w) z ∧ Stable s z 6 ∧
      Frame s z h (Packed.width n) ∧
      Counts z n h (b+w*Packed.base n) (x+2^r*y) := by
  let v := calculate U X Y tape s scatterInit
  have ev : Exec U X Y tape (straight scatterInit) s 3 v := straight_exec U X Y _ _ _
  have sv : Stable s v 6 := by
    intro j hj
    simp only [v,scatterInit,calculate,Prim.eval,Data.write,if_false,show j≠2 by omega,show j≠3 by omega]
  have v2 : v.reg 2=0 := Nat.zero_mod _
  have v3 : v.reg 3=0+(w-1)-1 := by
    simp (config:={decide:=true}) only [v,scatterInit,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,rw,base0.2.1,zero_add,dec (by omega : 0<w) (by omega : w<radix U n),
      dec (by omega : 0<w-1) (by omega : w-1<radix U n)]
  let I (i : ℕ) (u : Data) := Stable s u 6 ∧ Frame s u h (Packed.width n) ∧
    Counts u n h (b+i*Packed.base n) (x+2^r*(y%2^i))
  have init : I 0 v := by
    refine ⟨sv,fun _ _ => rfl,?_⟩
    simp only [zero_mul,add_zero,pow_zero,Int.emod_one,mul_zero]
    exact c
  have one (neg : Bool) (i : ℕ) (hi : i<w) (u : Data) (τ : ℕ → Fin (radix U n))
      (cur : u.reg 2=0+i) (inv : I i u) :
      ∃ z, Exec U X Y τ (straight (scatterOps neg)) u 12 z ∧ Guard u z ∧ Stable s z 6 ∧
        Frame s z h (Packed.width n) ∧ Counts z n h (b+i*Packed.base n+Packed.base n)
          (x+2^r*(y%2^i)+signed neg (2^(r+i)*(y/2^i%2))) := by
    obtain ⟨su,fu,cu⟩ := inv
    obtain ⟨z,ez,sz,fz,out⟩ := scatterOne U X Y τ u neg sp fa fh lo hi (base_keep base0 su)
      ((su _ (by decide)).trans ra) ((su _ (by decide)).trans rr) ((su _ (by decide)).trans rh)
      ((su _ (by decide)).trans rp) ((su _ (by decide)).trans re) (cur.trans (Nat.zero_add _)) cu
      (code_move vx fu (.inr sep))
    exact ⟨z,ez,sz,fun j hj => (sz _ (by omega)).trans (su _ hj),
      fun k hk => (fz _ hk).trans (fu _ hk),out⟩
  have step (i : ℕ) (hi : i<w-1) (u : Data) (τ : ℕ → Fin (radix U n))
      (cur : u.reg 2=0+i) (stop : u.reg 3=0+(w-1)-1) (unit : u.reg 1=1) (inv : I i u) :
      ∃ z, Exec U X Y τ (straight (scatterOps false)) u 12 z ∧
        z.reg 2=0+i ∧ z.reg 3=0+(w-1)-1 ∧ z.reg 1=1 ∧
        I (i+1) (z.write (radix U n) 2 (0+i+1)) := by
    obtain ⟨z,ez,kz,sz,fz,cz⟩ := one false i (by omega) u τ cur inv
    refine ⟨z,ez,(kz _ (by decide)).trans cur,(kz _ (by decide)).trans stop,(kz _ (by decide)).trans unit,
      ?_,fz,?_⟩
    · intro j hj
      exact (show (z.write (radix U n) 2 (0+i+1)).reg j=z.reg j from if_neg (by omega)).trans (sz _ hj)
    · change Counts z _ _ _ _
      rw [Nat.succ_mul,←Nat.add_assoc,prefix_next,show x+2^r*(y%2^i+2^i*(y/2^i%2))=
        x+2^r*(y%2^i)+2^(r+i)*(y/2^i%2) by rw [pow_add];ring]
      exact cz
  obtain ⟨u,eu,cur,_,_,iu⟩ := exec_range (base:=0) (m:=w-1) (cur:=2) (last:=3) (one:=1)
    U X Y (dropTape tape 3) v _ I 12 (by decide) (by decide) (by omega) (by omega)
    v2 v3 base0.2.1 init step
  obtain ⟨z,ez,_,sz,fz,cz⟩ := one true (w-1) (by omega) u
    (dropTape (dropTape tape 3) (15*(w-1)+2)) cur iu
  refine ⟨z,.seq ev (.seq eu ez),sz,fz,?_⟩
  have eq : w*Packed.base n=(w-1)*Packed.base n+Packed.base n := by
    rw [←Nat.succ_mul,show (w-1).succ=w by omega]
  have val : x+2^r*(y%2^(w-1))+signed true (2^(r+(w-1))*(y/2^(w-1)%2))=x+2^r*y := by
    conv_rhs => rw [prefix_last fit]
    rw [pow_add]
    simp only [signed,if_true]
    ring
  rw [val,Nat.add_assoc,←eq] at cz
  exact cz

end XYSort.RAM.Restore
end

-- Solutions.PackedDigits
section
namespace XYSort.RAM.Packed
open Finset MS
variable {n r k : ℕ} {x f : Fin r → ℤ}
def modulus (n : ℕ) := n^12

def bias (n : ℕ) := n^8

def padding (n : ℕ) := bias n * (base n-1)

def value (x f : Fin r → ℤ) := ∑ i, f i*x i

def digits (n k : ℕ) (x : Fin r → ℤ) (i : Fin r) : ZMod (modulus n) := digit n k (x i)

def partialSum (n k : ℕ) (x f : Fin r → ℤ) := ∑ i, f i*(x i/(base n : ℤ)^k)

def incoming (n k : ℕ) (x f : Fin r → ℤ) :=
  value x f/(base n : ℤ)^k-partialSum n k x f

def carryWord (n k : ℕ) (x f : Fin r → ℤ) :=
  (incoming n k x f + bias n).toNat

def column (n k : ℕ) (x f : Fin r → ℤ) := ∑ i, f i*(digit n k (x i) : ℤ)

theorem digit_cast (n k : ℕ) (x : ℤ) :
    (digit n k x : ℤ)=x/(base n : ℤ)^k%(base n : ℤ) := by
  have pos := base_pos n
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))

theorem column_mod : UF.dotMod (digits n k x) f = (column n k x f : ZMod (modulus n)) := by
  simp [UF.dotMod,digits,column]

theorem base_low (n : ℕ) : 2*n≤base n := Nat.le_pow_clog (by decide) _

theorem col_bound (hn : 120000000≤n) (hr : r≤16*n) (hf : ∀ i, (f i).natAbs≤n^4) :
    (column n k x f).natAbs ≤ bias n := by
  have hb : base n<4*n := (WT.width hn).2.1
  apply (Int.natAbs_sum_le _ _).trans
  have each (i : Fin r) (_ : i ∈ univ) :
      (f i*(digit n k (x i) : ℤ)).natAbs≤n^4*(4*n) := by
    rw [Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.mul_le_mul (hf _) ((digit_lt _ _ _).trans hb).le
  have h := sum_le_sum each
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h
  apply h.trans
  calc
    _ ≤ 16*n*(n^4*(4*n)) := Nat.mul_le_mul_right _ hr
    _ = 64*n^6 := by ring
    _ ≤ n^2*n^6 := Nat.mul_le_mul_right _ (by nlinarith)
    _ = bias n := by unfold bias;ring

theorem split_column (n k : ℕ) (x f : Fin r → ℤ) :
    partialSum n k x f=column n k x f+base n*partialSum n (k+1) x f := by
  have pos := base_pos n
  unfold partialSum column
  rw [mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [digit_cast,pow_succ,← Int.ediv_ediv_of_nonneg (by positivity)]
  rw [mul_left_comm (base n : ℤ),←mul_add,Int.emod_add_mul_ediv]

theorem incoming_step (n k : ℕ) (x f : Fin r → ℤ) :
    incoming n (k+1) x f=(incoming n k x f+column n k x f)/base n ∧
      digit n k (value x f)=((incoming n k x f+column n k x f)%base n).toNat := by
  have pos := base_pos n
  have split : value x f / (base n : ℤ)^k =
      incoming n k x f+column n k x f+base n*partialSum n (k+1) x f := by
    unfold incoming
    rw [split_column n k]
    abel
  constructor
  · rw [incoming,pow_succ,←Int.ediv_ediv_of_nonneg (by positivity),split,
      Int.add_mul_ediv_left _ _ (by positivity),add_sub_cancel_right]
  · rw [digit,split,Int.add_mul_emod_self_left]

theorem incoming_zero (n : ℕ) (x f : Fin r → ℤ) : incoming n 0 x f=0 := by
  simp [incoming,partialSum,value]

theorem incoming_bound (hn : 120000000≤n) (hr : r≤16*n) (hf : ∀ i, (f i).natAbs≤n^4) :
    (incoming n k x f).natAbs ≤ bias n := by
  have low := base_low n
  have pos : (0:ℤ)<base n := by omega
  have twice : 2*(bias n : ℤ) ≤ base n * (bias n : ℤ) :=
    mul_le_mul_of_nonneg_right (by omega) (by positivity)
  induction k with
  | zero => simp [incoming_zero]
  | succ k ih =>
    have mag := col_bound (x:=x) (k:=k) hn hr hf
    rw [(incoming_step n k x f).1]
    let y := incoming n k x f+column n k x f
    have e : -(bias n : ℤ)≤y/(base n:ℤ) := by
      rw [Int.le_ediv_iff_mul_le pos,neg_mul,mul_comm]
      unfold y;omega
    have e' : y/(base n:ℤ)<(bias n:ℤ)+1 := by
      rw [Int.ediv_lt_iff_lt_mul pos,add_mul,one_mul,mul_comm]
      unfold y;omega
    change (y / (base n : ℤ)).natAbs≤_
    omega

theorem carry_zero (n : ℕ) (x f : Fin r → ℤ) : carryWord n 0 x f=bias n := by
  simp [carryWord,incoming_zero]

theorem carry_le (hn : 120000000≤n) (hr : r≤16*n) (hf : ∀ i, (f i).natAbs≤n^4) :
    carryWord n k x f≤2*bias n := by
  have := incoming_bound (k:=k) (x:=x) hn hr hf
  unfold carryWord;omega

theorem cap (hn : 120000000≤n) : 2*bias n+base n*bias n < modulus n := by
  have sep : base n<4*n := (WT.width hn).2.1
  rw [←Nat.add_mul,bias,modulus,show n^12=n^4*n^8 by ring]
  have : 2+base n < n^4 := by
    have := Nat.pow_le_pow_right (by omega : 0<n) (by decide : 2≤4)
    nlinarith
  exact Nat.mul_lt_mul_of_pos_right this (by positivity)

def combined (n value carry : ℕ) := (value+carry+padding n)%modulus n

set_option maxHeartbeats 1000000 in
theorem carry_step [NeZero (modulus n)] (hn : 120000000≤n) (hr : r≤16*n)
    (hf : ∀ i, (f i).natAbs≤n^4) :
    let z := combined n (UF.dotMod (digits n k x) f).val (carryWord n k x f)
    z%base n=digit n k (value x f) ∧ z/base n=carryWord n (k+1) x f := by
  let y : ℤ := incoming n k x f+column n k x f
  let z : ℤ := y+base n*(bias n:ℤ)
  have inb := incoming_bound (x:=x) (k:=k) hn hr hf
  have mag := col_bound (x:=x) (k:=k) hn hr hf
  have low := base_low n
  have pos : (0:ℤ)<base n := by omega
  have twice : 2*(bias n:ℤ) ≤ base n*(bias n:ℤ) :=
    mul_le_mul_of_nonneg_right (by omega) (by positivity)
  have upper : 2*(bias n:ℤ)+base n*(bias n:ℤ)<modulus n := by exact_mod_cast cap hn
  have nonneg : 0≤z := by unfold z y;omega
  have small : z.toNat<modulus n := by unfold z y;omega
  have eq : combined n (UF.dotMod (digits n k x) f).val (carryWord n k x f)=z.toNat := by
    have val : z=column n k x f+(carryWord n k x f:ℤ)+padding n := by
      unfold carryWord padding z y
      rw [Int.toNat_of_nonneg (by omega),Nat.cast_mul,Nat.cast_sub (by omega)]
      push_cast
      ring
    have cast : (z.toNat : ZMod (modulus n)) = UF.dotMod (digits n k x) f+
        (carryWord n k x f:ℕ)+(padding n:ℕ) := by
      rw [column_mod,←Int.cast_natCast,Int.toNat_of_nonneg nonneg,val]
      push_cast;rfl
    have proof := congrArg ZMod.val cast
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt small,←ZMod.natCast_zmod_val
      (UF.dotMod (digits n k x) f),←Nat.cast_add,←Nat.cast_add,ZMod.val_natCast] at proof
    exact proof.symm
  dsimp only
  rw [eq,(incoming_step n k x f).2,carryWord,(incoming_step n k x f).1]
  constructor
  · rw [←Int.toNat_natCast (z.toNat%base n),Int.natCast_mod,Int.toNat_of_nonneg nonneg]
    unfold z
    rw [Int.add_mul_emod_self_left]
  · rw [←Int.toNat_natCast (z.toNat/base n),Int.natCast_ediv,Int.toNat_of_nonneg nonneg]
    unfold z
    rw [Int.add_mul_ediv_left _ _ (by positivity)]

end XYSort.RAM.Packed
end

-- Solutions.PackedCounters
section
namespace XYSort.RAM.Packed
open Finset MS
variable {n h d k : ℕ} {s z : Data} {c : ℕ → ℤ} {x : ℤ}
def Counters (s : Data) (n h : ℕ) (x : ℤ) :=
  ∃ c : ℕ → ℤ, (∀ i < width n, s.mem (h+i)=(c i : ZMod (n^12)).val ∧ (c i).natAbs≤n^6) ∧
    ∑ i ∈ range (width n), (base n:ℤ)^i*c i=x

def tail (n k : ℕ) (c : ℕ → ℤ) :=
  ∑ i ∈ range (width n-k), (base n:ℤ)^i*c (i+k)

theorem tail_eq (hk : k<width n) : tail n k c = c k+base n*tail n (k+1) c := by
  unfold tail
  rw [show width n-k=width n-(k+1)+1 by omega,sum_range_succ',mul_sum]
  simp only [pow_zero,one_mul,zero_add]
  rw [add_comm]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [pow_succ',mul_assoc,show i+1+k=i+(k+1) by omega]

def CarryAt (n k w : ℕ) (x : ℤ) (c : ℕ → ℤ) :=
  ∃ a : ℤ, a.natAbs≤bias n ∧ x/(base n:ℤ)^k=a+tail n k c ∧ w=(a+bias n).toNat

theorem carryAt_zero (eq : ∑ i ∈ range (width n), (base n:ℤ)^i*c i=x) :
    CarryAt n 0 (bias n) x c := by
  refine ⟨0,by simp,?_,by simp⟩
  simp [tail,eq]

theorem CarryAt.le {w : ℕ} (ok : CarryAt n k w x c) : w≤2*bias n := by
  obtain ⟨a,h,_,rfl⟩ := ok
  omega

set_option maxHeartbeats 1000000 in
theorem CarryAt.step {w : ℕ} [NeZero (n^12)] (ok : CarryAt n k w x c)
    (hn : 120000000≤n) (hk : k<width n) (small : (c k).natAbs≤n^6) :
    let z := combined n (c k : ZMod (n^12)).val w
    z%base n=digit n k x ∧ CarryAt n (k+1) (z/base n) x c := by
  obtain ⟨a,ab,eq,rfl⟩ := ok
  have mag : (c k).natAbs≤bias n :=
    small.trans (Nat.pow_le_pow_right (by omega : 0<n) (by decide : 6≤8))
  have low := base_low n
  have pos : (0:ℤ)<base n := by omega
  have twice : 2*(bias n:ℤ) ≤ base n*(bias n:ℤ) :=
    mul_le_mul_of_nonneg_right (by omega) (by positivity)
  have upper : 2*(bias n:ℤ)+base n*(bias n:ℤ)<modulus n := by exact_mod_cast cap hn
  let y : ℤ := a+c k+base n*(bias n:ℤ)
  have nonneg : 0≤y := by unfold y;omega
  have lim : y.toNat<n^12 := by unfold modulus at upper;unfold y;omega
  have val : y=c k+((a+bias n).toNat:ℤ)+padding n := by
    unfold y padding
    rw [Int.toNat_of_nonneg (by omega),Nat.cast_mul,Nat.cast_sub (by omega)]
    push_cast;ring
  have cast : (y.toNat : ZMod (n^12)) = (c k:ZMod (n^12))+
      ((a+bias n).toNat:ℕ)+(padding n:ℕ) := by
    rw [←Int.cast_natCast,Int.toNat_of_nonneg nonneg,val];push_cast;rfl
  have proof := congrArg ZMod.val cast
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt lim,←ZMod.natCast_zmod_val
    (c k : ZMod (n^12)),←Nat.cast_add,←Nat.cast_add,ZMod.val_natCast] at proof
  rw [tail_eq hk,←add_assoc] at eq
  dsimp only [combined,modulus]
  rw [←proof]
  constructor
  · rw [digit,eq,Int.add_mul_emod_self_left,←Int.toNat_natCast (y.toNat%base n),Int.natCast_mod,
      Int.toNat_of_nonneg nonneg]
    unfold y
    rw [Int.add_mul_emod_self_left]
  refine ⟨(a+c k)/base n,?_,?_,?_⟩
  · have e : -(bias n : ℤ)≤(a+c k)/(base n:ℤ) := by
      rw [Int.le_ediv_iff_mul_le pos,neg_mul,mul_comm];omega
    have e' : (a+c k)/(base n:ℤ)<(bias n:ℤ)+1 := by
      rw [Int.ediv_lt_iff_lt_mul pos,add_mul,one_mul,mul_comm];omega
    omega
  · rw [pow_succ,←Int.ediv_ediv_of_nonneg (by positivity),eq,Int.add_mul_ediv_left _ _ (by positivity)]
  · rw [←Int.toNat_natCast (y.toNat/base n),Int.natCast_ediv,Int.toNat_of_nonneg nonneg]
    unfold y
    rw [Int.add_mul_ediv_left _ _ (by positivity)]

theorem sum_le (hn : 120000000≤n) {v w : ℕ} (h : v<modulus n) (hw : w≤2*bias n) :
    v+w+padding n<2*modulus n := by
  have hpad : padding n≤base n*bias n := by
    rw [padding,Nat.mul_comm]
    exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have := cap hn
  omega

end XYSort.RAM.Packed
end

-- Solutions.PackedNormalize
section
namespace XYSort.RAM.Packed
open Finset MS Gap.OpMap
variable {n h d k : ℕ} {s z : Data} {c : ℕ → ℤ} {x : ℤ}
variable (A : Program) (X Y : Fin n → ℝ) (w : ℕ → Fin (radix A n))
theorem biasOps_run (hn : 120000000≤n) (space : 2*n^12<radix A n) (bs : Base n s)
    (r73 : s.reg 73=base n) :
    ∃ z, Exec A X Y w (straight biasOps) s 6 z ∧ Stable s z 67 ∧ z.mem=s.mem ∧
      z.reg 65=bias n ∧ z.reg 66=padding n ∧ z.reg 67=1 := by
  have v := cap hn
  have a := Nat.pow_le_pow_right (by omega : 0<n) (by decide : 2≤8)
  have b := Nat.pow_le_pow_right (by omega : 0<n) (by decide : 4≤8)
  have c := Nat.pow_le_pow_right (by omega : 0<n) (by decide : 1≤8)
  rw [pow_one] at c
  have big : 4*n≤n^2 := by nlinarith
  have low := base_low n
  have up : base n<4*n := (WT.width hn).2.1
  unfold modulus bias at v
  have sub : (base n + radix A n-1)%radix A n=base n-1 := by
    rw [show base n + radix A n-1=base n-1+radix A n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  have bound : n^8*(base n-1)<radix A n := by
    rw [Nat.mul_comm]
    exact (Nat.mul_le_mul_right _ (Nat.sub_le (base n) 1)).trans_lt (by omega)
  refine ⟨_,straight_exec A X Y _ w s,?_,rfl,?_⟩
  · intro j hj;simp only [biasOps,calculate,Prim.eval,Data.write,
      show j≠2 by omega,show j≠65 by omega,show j≠66 by omega,show j≠67 by omega,if_false]
  simp (config:={decide:=true}) only [biasOps,calculate,Prim.eval,Data.write,Op.eval,if_true,if_false,
    bs.1,bs.2.1,r73,sub,bias,padding,show n*n=n^2 by ring,show n^2*n^2=n^4 by ring,
    show n^4*n^4=n^8 by ring,Nat.mod_eq_of_lt (by omega : n^2<radix A n),
    Nat.mod_eq_of_lt (by omega : n^4<radix A n),Nat.mod_eq_of_lt (by omega : n^8<radix A n),
    Nat.mod_eq_of_lt bound,Nat.mod_eq_of_lt (by omega : 1<radix A n),and_self]

set_option maxHeartbeats 1400000 in
theorem carryOps_run [NeZero (n^12)] (hn : 120000000≤n) (space : 2*n^12<radix A n) (bs : Base n s)
    (src : h+width n+1<radix A n) (dst : d+width n+1<radix A n) (hk : k<width n)
    (r70 : s.reg 70=h) (r71 : s.reg 71=d) (r73 : s.reg 73=base n) (r74 : s.reg 74=n^12)
    (r66 : s.reg 66=padding n) (r67 : s.reg 67=1+k) (ok : CarryAt n k (s.reg 65) x c)
    (data : s.mem (h+k)=(c k:ZMod (n^12)).val ∧ (c k).natAbs≤n^6) :
    ∃ z, Exec A X Y w (straight carryOps) s 10 z ∧ Stable s z 65 ∧
      Updated s z (d+k) (digit n k x) ∧ CarryAt n (k+1) (z.reg 65) x c := by
  have sub : (1+k+radix A n-1)%radix A n=k := by
    rw [show 1+k+radix A n-1=k+radix A n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  have v0 : h+k<radix A n := by omega
  have v1 : d+k<radix A n := by omega
  let u := (c k:ZMod (n^12)).val
  have hu : u<n^12 := ZMod.val_lt _
  have v2 : u<radix A n := by omega
  have used := sum_le hn hu ok.le
  unfold modulus at used
  have v3 : u+s.reg 65<radix A n := by omega
  have v4 : u+s.reg 65+padding n<radix A n := by omega
  let y := combined n u (s.reg 65)
  have v5 : y<radix A n := (Nat.mod_lt _ (NeZero.pos (n^12))).trans (by omega)
  have v6 : y/base n<radix A n := (Nat.div_le_self _ _).trans_lt v5
  have v7 : y%base n<radix A n := (Nat.mod_le _ _).trans_lt v5
  have r := ok.step hn hk data.2
  have read : s.mem (h+k)=u := data.1
  unfold y combined modulus at v5 v6 v7
  refine ⟨_,straight_exec A X Y _ w s,?_,⟨?_,?_⟩,?_⟩
  · intro j hj;simp only [carryOps,calculate,Prim.eval,Data.write,Data.store,
      show j≠2 by omega,show j≠3 by omega,show j≠65 by omega,if_false]
  · simp (config:={decide:=true}) only [carryOps,calculate,Prim.eval,Data.write,Data.store,Op.eval,if_true,
      if_false,bs.2.1,r67,r66,r70,r71,r73,r74,sub,Nat.mod_eq_of_lt v0,Nat.mod_eq_of_lt v1,
      read,Nat.mod_eq_of_lt v2,Nat.mod_eq_of_lt v3,Nat.mod_eq_of_lt v4,Nat.mod_eq_of_lt v5,Nat.mod_eq_of_lt v7]
    exact r.1
  · intro j hj
    simp [carryOps,calculate,Prim.eval,Data.write,Data.store,Op.eval,bs.2.1,r67,r71,sub,
      Nat.mod_eq_of_lt v1,hj]
  · simp (config:={decide:=true}) only [carryOps,calculate,Prim.eval,Data.write,Data.store,Op.eval,if_true,
      if_false,bs.2.1,r67,r66,r70,r71,r73,r74,sub,Nat.mod_eq_of_lt v0,Nat.mod_eq_of_lt v1,
      read,Nat.mod_eq_of_lt v2,Nat.mod_eq_of_lt v3,Nat.mod_eq_of_lt v4,Nat.mod_eq_of_lt v5,Nat.mod_eq_of_lt v6]
    exact r.2

set_option maxHeartbeats 2000000 in
theorem normalize_run (hn : 120000000≤n) (space : 2*n^12<radix A n) (bs : Base n s)
    (src : h+width n+1<radix A n) (dst : d+width n+1<radix A n)
    (apart : h+width n≤d ∨ d≤h)
    (r70 : s.reg 70=h) (r71 : s.reg 71=d) (r72 : s.reg 72=width n)
    (r73 : s.reg 73=base n) (r74 : s.reg 74=n^12)
    (data : Counters s n h x) :
    ∃ t ≤ 30*(width n+1), ∃ z, Exec A X Y w normalize s t z ∧ Stable s z 69 ∧
      Frame s z d (width n) ∧ ∀ j<width n, z.mem (d+j)=digit n j x := by
  let : NeZero (n^12) := ⟨by positivity⟩
  obtain ⟨c,vals,sum⟩ := data
  obtain ⟨u,eu,su,mu,u65,u66,u67⟩ := biasOps_run A X Y w hn space bs r73
  let inv (i : ℕ) (v : Data) := Stable s v 67 ∧ Frame s v d i ∧
    (∀ j < i, v.mem (d+j)=digit n j x) ∧ v.reg 66=padding n ∧ CarryAt n i (v.reg 65) x c
  have init : inv 0 u := ⟨su,fun _ _ => congrFun mu _,fun _ hi => by omega,u66,u65.symm ▸ carryAt_zero sum⟩
  have body (i : ℕ) (hi : i<width n) (v : Data) (tape : ℕ → Fin (radix A n))
      (idx : v.reg 67=1+i) (last : v.reg 72=1+width n-1) (one : v.reg 1=1) (iu : inv i v) :
      ∃ t z, Exec A X Y tape (straight carryOps) v t z ∧ 0 ≤ t ∧ t ≤ 10 ∧ z.reg 67=1+i ∧
        z.reg 72=1+width n-1 ∧ z.reg 1=1 ∧ inv (i+1) (z.write (radix A n) 67 (1+i+1)) := by
    obtain ⟨sv,mv,prev,r66,ok⟩ := iu
    obtain ⟨z,ez,sz,post,next⟩ := carryOps_run A X Y tape hn space (UF.base_eq bs sv)
      src dst hi ((sv 70 (by decide)).trans r70) ((sv 71 (by decide)).trans r71)
      ((sv 73 (by decide)).trans r73) ((sv 74 (by decide)).trans r74) r66 idx ok
      ⟨(mv _ (by omega)).trans (vals i hi).1,(vals i hi).2⟩
    refine ⟨10,z,ez,by decide,le_rfl,(sz 67 (by decide)).trans idx,
      (sz 72 (by decide)).trans last,(sz 1 (by decide)).trans one,?_,?_,?_,
      (sz 66 (by decide)).trans r66,next⟩
    · intro j hj;simp only [Data.write,if_neg (show j≠67 by omega)]
      exact (sz j (by omega)).trans (sv j hj)
    · intro j hj;exact (post.rest j (by omega)).trans (mv j (by omega))
    · intro j hj
      by_cases eq : j=i
      · subst j;exact post.cell
      exact (post.rest _ (by omega)).trans (prev _ (by omega))
  obtain ⟨t,z,ez,_,cost,_,_,_,st,mz,result,_⟩ :=
    exec_range_bounds (cur:=67) (last:=72) (one:=1) (base:=1) (m:=width n) A X Y
      (dropTape w 6) u (straight carryOps) inv (fun _ => 0) (fun _ => 10)
      (by decide) (by decide) (by omega) (by omega) u67 (by rw [su _ (by decide),r72];omega)
      ((su 1 (by decide)).trans bs.2.1) init body
  rw [rangeCost_const] at cost
  exact ⟨6+t,by omega,z,.seq eu ez,fun i hi => st i (by omega),mz,result⟩

end XYSort.RAM.Packed
end

-- Solutions.RestoreLayout
section
namespace XYSort.RAM.Restore
open FP MS Packed Finset
variable {n q k g N : ℕ} {s z : Data}
namespace Config
structure Args (C : Config) (n q k g : ℕ) (s : Data) : Prop where
  r160 : s.reg 160=q
  r161 : s.reg 161=k
  r162 : s.reg 162=g
  r163 : s.reg 163=C.Q
  r164 : s.reg 164=300*n^5+k*C.Q
  r165 : s.reg 165=C.W
  r166 : s.reg 166=C.d
  r167 : s.reg 167=C.wide
  r168 : s.reg 168=ell n
  r169 : s.reg 169=n^12
  r170 : s.reg 170=Packed.base n
  r171 : s.reg 171=Packed.width n

structure DataOK (C : Config) (n : ℕ) (s : Data) (T : Matrix (Fin q) (Fin k) ℤ) (D : ℤ)
    (v : Fin k → ℤ) (y : Fin g → ℤ) (f : Fin k → ℕ) (h : Fin g → ℕ) : Prop where
  mat : Rect s C.Q (312*n^5) (k*C.Q) C.Q T
  det : Code s C.Q (300*n^5+k*C.Q) D
  vec : ∀ i : Fin k, Code s C.W (330*n^5+i.val*C.W) (v i)
  gap : ∀ i : Fin g, Code s C.W (331*n^5+i.val*C.W) (y i)
  vs : ∀ i, s.mem (332*n^5+i.val)=f i
  gs : ∀ i, s.mem (333*n^5+i.val)=h i
  matFit : ∀ i j, Fits C.Q (T i j)
  detFit : Fits C.Q D
  prodFit : ∀ i j, Fits C.W (T i j*v j)
  gapFit : ∀ i, Fits C.W (D*y i)
  vsFit : ∀ j, f j+C.W≤Packed.width n*ell n
  gsFit : ∀ i, h i+C.W≤Packed.width n*ell n

end Config
def values (T : Matrix (Fin q) (Fin k) ℤ) (v : Fin k → ℤ) (f : Fin k → ℕ) (i : Fin q) :=
  ∑ j, T i j * (2^f j*v j)

def gaps (D : ℤ) (y : Fin g → ℤ) (h : Fin g → ℕ) (i : Fin g) := D*(2^h i*y i)

def Work (n : ℕ) (s z : Data) := ∀ i, i<340*n^5 ∨ 345*n^5≤ i → z.mem i=s.mem i

variable {C : Config}
theorem Config.Room.sp (h : C.Room n q k g N) : Space n N := by
  have hi := h.hn
  have el : 0<ell n := Nat.clog_pos (by decide) (by omega)
  exact ⟨by omega,el,h.le,h.bits.trans_lt (by have := h.mem;omega),h.word⟩

theorem Config.Room.bounds (h : C.Room n q k g N) :
    Packed.width n≤n^5 ∧ C.d≤C.W ∧ C.Q≤n^5 ∧ C.W≤n^5 := by
  have := h.dCap
  have := h.tiny
  exact ⟨(Nat.le_mul_of_pos_right _ h.sp.ell).trans h.bits,
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left h.hk _),by omega,by omega⟩

theorem Config.Args.move (a : C.Args n q k g s) (st : Stable s z 159) : C.Args n q k g z := by
  cases a
  constructor <;> rw [st _ (by decide)] <;> assumption

end XYSort.RAM.Restore
end

-- Solutions.RestoreKernel
section
namespace XYSort.RAM.Restore
open FP Blocks GramBatch Finset PCols
variable {n M q k u : ℕ} {good J : Finset (Fin M)} {g : Fin M → Fin q → ℤ}
  {α : Fin M → Fin M → ℚ}
theorem kernel_size (basis : PivotBasis (ratRows g) good J α)
    (hn : 2≤n) (hq : q≤2*n) (mass : ∀ t∈good,Forest.mass (g t)≤n^4)
    (i : Fin q) (j : Fin J.card) : (kernel g J i j).natAbs<2^ratioHeight n q := by
  let ord := J.orderEmbOfFin rfl
  have card : Fintype.card (Fin J.card)≤q := (Fintype.card_fin _).le.trans basis.size
  have size : q≤n^50 := hq.trans ((show 2*n≤n^2 by rw [sq];exact Nat.mul_le_mul_right _ hn).trans
    (Nat.pow_le_pow_right (by omega) (by decide)))
  have small (i : Fin J.card) (j : Fin q) : (g (ord i) j).natAbs ≤ n^4 :=
    (single_le_sum (f:=fun p => (g (ord i) p).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ j)).trans
      (mass _ (basis.subset (J.orderEmbOfFin_mem rfl i)))
  have adj := (pivot_height hn card size (gramZ g ord) (gram_small hn hq small)).2
  have pow : 2*n≤2^ell n := Nat.le_pow_clog (by decide) _
  have pow4 : n^4≤2^(4*ell n) := by
    rw [Nat.mul_comm,pow_mul]
    exact Nat.pow_le_pow_left (by omega) _
  have he : 1≤ell n := Nat.clog_pos (by decide) (by omega)
  unfold kernel
  rw [Matrix.mul_apply]
  apply (Int.natAbs_sum_le _ _).trans_lt
  calc
    _ ≤ ∑ _ : Fin J.card, n^4*2^(100*q*ell n) := Finset.sum_le_sum fun t _ => by
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul (small t i) (adj t j)
    _ = J.card*(n^4*2^(100*q*ell n)) := by simp
    _ ≤ 2^ell n*(2^(4*ell n)*2^(100*q*ell n)) :=
      Nat.mul_le_mul (basis.size.trans (hq.trans pow)) (Nat.mul_le_mul_right _ pow4)
    _ < _ := by
      rw [←pow_add,←pow_add]
      apply Nat.pow_lt_pow_right (by decide)
      unfold ratioHeight
      rw [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.mul_assoc 200,Nat.mul_assoc 100]
      omega

theorem kernel_eval (basis : PivotBasis (ratRows g) good J α)
    (v : Fin J.card → ℤ) (f : Fin J.card → ℕ) (t : Fin M) (ht : t ∈ good) :
    Forest.eval (fun i => (values (kernel g J) v f i:ℝ)) (g t) =
      (den g J:ℝ) * ∑ j : Fin J.card, (α t (J.orderEmbOfFin rfl j):ℝ) * ((2^f j*v j:ℤ):ℝ) := by
  have eq (j : Fin J.card) : (∑ i, (g t i:ℝ)*(kernel g J i j:ℝ)) =
      (α t (J.orderEmbOfFin rfl j):ℝ) * den g J := by
    have h := product_eq (rows:=fun _ : Fin 1 => t) basis (fun _ => ht) 0 j
    simpa only [Matrix.mul_apply,Int.cast_sum,Int.cast_mul,PCols.samples,Matrix.of_apply] using h
  unfold Forest.eval values
  simp only [Int.cast_sum,Int.cast_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  simp only [←mul_assoc,←sum_mul,eq]
  ring

theorem values_size {B : ℕ} (basis : PivotBasis (ratRows g) good J α)
    (hn : 2≤n) (hq : q≤2*n) (mass : ∀ t∈good,Forest.mass (g t)≤n^4)
    (v : Fin J.card → ℤ) (f : Fin J.card → ℕ)
    (bound : ∀ j, (2^f j*v j).natAbs≤2^B) (i : Fin q) :
    (values (kernel g J) v f i).natAbs≤2^(B+201*(q+1)*ell n) := by
  have pow : 2*n≤2^ell n := Nat.le_pow_clog (by decide) _
  apply (Int.natAbs_sum_le _ _).trans
  calc
    _ ≤ ∑ _ : Fin J.card, 2^ratioHeight n q*2^B := Finset.sum_le_sum fun t _ => by
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul (kernel_size basis hn hq mass i t).le (bound t)
    _ = J.card*(2^ratioHeight n q*2^B) := by simp
    _ ≤ 2^ell n*(2^ratioHeight n q*2^B) := Nat.mul_le_mul_right _ (basis.size.trans (hq.trans pow))
    _ ≤ _ := by
      rw [←pow_add,←pow_add]
      apply Nat.pow_le_pow_right (by decide)
      unfold ratioHeight
      simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.mul_assoc]
      omega

end XYSort.RAM.Restore
end

-- Solutions.LocalValuesExtra
section
namespace XYSort.RAM.Restore.Local
open Blocks Finset Cut.Columns
open scoped Classical
noncomputable section
variable {M n l : ℕ} {G good : Finset (Fin M)} {A : Plan M G}
    (R : RowPartition (A.kept n (Hpar n) good) (A.block (Hpar n)) l) (w : Fin l → ℕ)
def widthAt (b : ℕ) := 12 + ∑ i with R.id i=b, w i

def atBin (a : ℕ) := binShift (ell n) A.N (A.cuts (Hpar n)) (widthAt R w) A.W a

def pivotShift (j : Fin A.P.card) := atBin R w (A.bin (A.P.orderEmbOfFin rfl j))

def gapShift (j : Fin G.card) := atBin R w (gapBin (A.e.symm (G.orderIsoOfFin rfl j)))

theorem widthAt_hit (i : Fin l) : widthAt R w (R.id i) = 12 + w i := by
  have eq : univ.filter (fun j => R.id j=R.id i)={i} := by
    ext j; simp [R.inj.eq_iff]
  rw [widthAt,eq,sum_singleton]

theorem widthAt_miss (b : ℕ) (absent : ¬∃ i, R.id i=b) : widthAt R w b=12 := by
  have eq : univ.filter (fun j => R.id j=b)=∅ := eq_empty_iff_forall_notMem.mpr fun i hi =>
    absent ⟨i,(mem_filter.mp hi).2⟩
  rw [widthAt,eq,sum_empty,add_zero]

theorem width_sum :
    (∑ b ∈ range ((A.cuts (Hpar n)).card+1), widthAt R w b) =
      (∑ i, w i) + 12*((A.cuts (Hpar n)).card+1) := by
  have hid : ∀ i ∈ univ, R.id i ∈ range ((A.cuts (Hpar n)).card+1) := by
    intro i _
    rw [←R.label i ⟨0,R.pos i⟩,mem_range]
    exact Nat.lt_succ_of_le (blockNo_le _ _)
  unfold widthAt
  rw [sum_add_distrib,sum_fiberwise_of_maps_to hid w,sum_const,card_range,smul_eq_mul,mul_comm,add_comm]

end
end XYSort.RAM.Restore.Local
end

-- Solutions.RestoreLocalBound
section
namespace XYSort.RAM.Restore.Local
open Blocks Finset Cut.Columns
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
variable {M n l q : ℕ} {G good : Finset (Fin M)} {A : Plan M G}
    {R : RowPartition (A.kept n (Hpar n) good) (A.block (Hpar n)) l}
    {e : Order A n}
    {x : ∀ i : Fin l, Fin (A.cols (Hpar n) digitRounds (R.id i)).card → ℤ}
    {w : Fin l → ℕ} {g : Fin M → Fin q → ℤ} {c : Fin M → G → ℤ}
def gapsRaw (R : RowPartition (A.kept n (Hpar n) good) (A.block (Hpar n)) l)
    (e : Order A n) (x : ∀ i : Fin l, Fin (A.cols (Hpar n) digitRounds (R.id i)).card → ℤ)
    (j : Listed A.m) := ∑ r ∈ range digitRounds, value R e x (A.chosen j r)

theorem value_size (hx : ∀ i j, FP.Fits (w i) (x i j)) (e : Order A n) (j : A.Coord) :
    (value R e x j).natAbs ≤ 2^(widthAt R w (A.coordBlock (Hpar n) j)-12) := by
  by_cases hv : ∃ i, R.id i=A.coordBlock (Hpar n) j
  · obtain ⟨i,hi⟩ := hv
    unfold value
    rw [←hi,R.inj.extend_apply,widthAt_hit]
    split
    · next h =>
      have ⟨lo,up⟩ := hx i (e (R.id i) ⟨j,h⟩)
      have sm : (2:ℤ)^(w i-1)≤2^(12+w i-12) := pow_le_pow_right₀ (by decide) (by omega)
      have b : |x i (e (R.id i) ⟨j,h⟩)|≤(2:ℤ)^(12+w i-12) := abs_le.mpr ⟨(neg_le_neg sm).trans lo,up.le.trans sm⟩
      rw [←Int.natCast_natAbs] at b
      exact_mod_cast b
    · exact Nat.zero_le _
  rw [value_zero R e x hv]
  exact Nat.zero_le _

theorem pivot_size (hx : ∀ i j, FP.Fits (w i) (x i j)) (e : Order A n) (j : A.P) :
    (value R e x (.inl j)).natAbs ≤ 2^widthAt R w (A.block (Hpar n) j) :=
  (value_size hx e _).trans (Nat.pow_le_pow_right (by decide)
    (Nat.sub_le (widthAt R w (A.block (Hpar n) j)) 12))

private theorem sum_pow {a d : ℕ} (ha : a≤4096) (lo : 12≤d) (f : ℕ → ℤ)
    (bd : ∀ r, (f r).natAbs≤2^(d-12)) : (∑ r ∈ range a, f r).natAbs≤2^d := by
  apply (Int.natAbs_sum_le _ _).trans
  calc
    _ ≤ ∑ _ ∈ range a, 2^(d-12) := sum_le_sum fun i _ => bd i
    _ = a * 2^(d-12) := by simp
    _ ≤ 2^12 * 2^(d-12) := Nat.mul_le_mul_right _ ha
    _ = _ := by rw [←pow_add,Nat.add_sub_of_le lo]

theorem gap_size (hx : ∀ i j, FP.Fits (w i) (x i j)) (e : Order A n) (j : Listed A.m) :
    (gapsRaw R e x j).natAbs ≤ 2^widthAt R w (blockNo (A.cuts (Hpar n)) (gapBin j)) := by
  exact sum_pow (by decide : digitRounds≤4096) (Nat.le_add_right _ _)
    (fun r => value R e x (A.chosen j r)) (fun t => value_size hx e (A.chosen j t))

theorem eval_value (c : Fin M → G → ℤ)
    (R : RowPartition (A.kept n (Hpar n) good) (A.block (Hpar n)) l)
    (e : Order A n) (x : ∀ i : Fin l, Fin (A.cols (Hpar n) digitRounds (R.id i)).card → ℤ)
    (i : Fin l) (j : Fin (R.m i)) :
    (∑ p, ((physical n A c R e).F i j p : ℝ) * (x i p : ℝ)) =
      A.form (Hpar n) digitRounds c (R.row i j) (fun u => (value R e x (.inl u) : ℝ))
        (fun a t y => (value R e x (A.repCol a t y) : ℝ)) := by
  let v : A.Coord → ℝ := fun j => (value R e x j:ℝ)
  let F := fun p : Fin (A.cols (Hpar n) digitRounds (R.id i)).card =>
    (A.coeff (Hpar n) digitRounds c (R.row i j) ((e (R.id i)).symm p).val:ℝ) * (x i p:ℝ)
  have first : (∑ p, ((physical n A c R e).F i j p : ℝ) * (x i p : ℝ)) = ∑ p,F p := by
    apply sum_congr rfl
    intro p _
    exact congrArg (fun r : ℚ => (r : ℝ)*(x i p:ℝ)) (physical_eq n A c R e i j p)
  refine first.trans (((e (R.id i)).sum_comp F).symm.trans ?_)
  rw [←A.coeff_sum c (R.label i j) v,←sum_coe_sort (A.cols (Hpar n) digitRounds (R.id i))]
  apply sum_congr rfl
  intro u _
  unfold F v
  rw [Equiv.symm_apply_apply,value_of R e x i u.property]

def cap (n q m B : ℕ) := B + 12*(q+m+1) + 2*(q*(5*ell n+3)) +
    (q+m+1)*(100*ell n)

theorem atBin_size (val : Valid A n (Hpar n) (digitDepth n) digitRounds good Subtype.val g c)
    (R : RowPartition (A.kept n (Hpar n) good) (A.block (Hpar n)) l) (w : Fin l → ℕ) (j : ℕ) :
    atBin R w j + widthAt R w (blockNo (A.cuts (Hpar n)) j) ≤ cap n q G.card (∑ i,w i) := by
  have cnt := Nat.add_le_add_right ((A.cuts_card (Hpar n)).trans val.bins) 1
  rw [Fintype.card_coe] at cnt
  apply (block_shift_bound (ell n) A.N (A.cuts (Hpar n)) (widthAt R w) A.W j).trans
  rw [width_sum]
  exact Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ cnt) _)
    (Nat.mul_le_mul_left _ val.weights)) (Nat.mul_le_mul_right _ cnt)

theorem cap_size {m B : ℕ} (hn : 2≤n) (hq : q≤2*n) (hm : m≤12*n)
    (h : B≤111000000*n*ell n) :
    cap n q m B + 201*(q+1)*ell n ≤ 115000000*n*ell n := by
  have he : 1≤ell n := Nat.clog_pos (by decide) (by omega)
  have hq' := Nat.mul_le_mul_right (ell n) hq
  have hm' := Nat.mul_le_mul_right (ell n) hm
  have en := Nat.le_mul_of_pos_left (ell n) (by omega : 0<n)
  have ne := Nat.le_mul_of_pos_right n he
  unfold cap
  simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one,Nat.mul_assoc,
    show q*(5*ell n)=5*(q*ell n) by ring,show q*(100*ell n)=100*(q*ell n) by ring,
    show m*(100*ell n)=100*(m*ell n) by ring] at *
  omega

end
end XYSort.RAM.Restore.Local
end

-- Solutions.RestoreMargin
section
namespace XYSort.RAM.Restore.Local
open Blocks Finset Cut.Columns PCols
open scoped Classical
noncomputable section
variable {M n l q : ℕ} {G good : Finset (Fin M)} {A : Plan M G}
    {R : RowPartition (A.kept n (Hpar n) good) (A.block (Hpar n)) l}
    {e : Order A n}
    {x : ∀ i : Fin l, Fin (A.cols (Hpar n) digitRounds (R.id i)).card → ℤ}
    {w : Fin l → ℕ} {g : Fin M → Fin q → ℤ} {c : Fin M → G → ℤ}
local notation "Val" => Valid A n (Hpar n) (digitDepth n) digitRounds good Subtype.val g c
local notation "U₀" => values (kernel g A.P) (pivot R e x) (pivotShift R w)
local notation "D₀" => gaps (den g A.P) (gap R e x) (gapShift R w)
local notation "H₀" => physical n A c R e
private theorem cast_bound {v : ℤ} {a : ℕ} (h : v.natAbs≤2^a) : |(v:ℝ)|≤2^a := by
  rw [←Int.cast_abs,←Int.natCast_natAbs,Int.cast_natCast]
  exact_mod_cast h

theorem positive (val : Val) (hn : 2≤n) (hcount : q+Fintype.card G<n^50)
    (hg : ∀ t ∈ good, Forest.mass (g t)≤n^4)
    (hc : ∀ t ∈ good, Forest.mass (c t)≤n^4)
    (hs : ∀ t ∈ good, ∀ i : G, c t i≠0 → i.val≤t)
    (hx : ∀ i j, FP.Fits (w i) (x i j))
    (i : Fin l) (j : Fin (R.m i)) (ok : j ∉ (H₀).errors x i) :
    0 < Forest.eval (fun p => (U₀ p:ℝ)) (g (R.row i j)) +
      Forest.eval (fun p => (D₀ p:ℝ)) (fun p => c (R.row i j) (G.orderIsoOfFin rfl p)) := by
  let t := R.row i j
  let v := fun a : A.P => value R e x (.inl a)
  let D := gapsRaw R e x
  let f := atBin R w
  let p := fun a : A.P => A.bin a
  let r := widthAt R w
  have ht : t∈good := (mem_sdiff.mp (R.mem i j)).1
  have margin : 1≤∑ a, ((H₀).F i j a:ℝ)*(x i a:ℝ) :=
    le_of_not_gt (fun lt => ok (mem_filter.mpr ⟨mem_univ j,lt⟩))
  have size : Fintype.card A.P + Fintype.card (Listed A.m) < n^50 := by
    rw [Fintype.card_coe,Fintype.card_congr A.e]
    exact (Nat.add_le_add_right val.basis.size _).trans_lt hcount
  have caus (a : A.P) (ne : (A.α t a : ℝ)≠0) : a.val ≤ t := by
    by_contra! gt
    exact ne (by rw [val.basis.causal _ _ (.inr gt),Rat.cast_zero])
  have he : n ≤ 2^ell n := (show n ≤ 2*n by omega).trans (Nat.le_pow_clog (by decide) _)
  have sh := shifted_row (C:=A.cuts (Hpar n)) (W:=A.W) (r:=r) (by omega : 0<n)
    he (val.rowBin t ht) size p gapBin (fun a => (A.α t a:ℝ)) (c t ∘ A.e)
    (fun a => (v a:ℝ)) (fun a => (D a:ℝ))
    (fun a ha => val.mono (caus a ha))
    (fun a ha => val.coeff t ht a (mem_filter.mpr ⟨a.property,caus a ha⟩))
    ((mass_reindex A.e (c t)).le.trans (hc t ht))
    (fun a ha => (val.gapBin_eq a).le.trans (val.mono (hs t ht (A.e a) ha)))
    (fun a _ => cast_bound (pivot_size hx e a)) (fun a _ => cast_bound (gap_size hx e a))
    (by
      have eq := margin.trans_eq (eval_value c R e x i j)
      have matchD : (fun a => (D a:ℝ)) =
          represented A.rep digitRounds (fun a t y => (value R e x (A.repCol a t y):ℝ)) := by
        funext a
        simp only [represented,D,gapsRaw,Plan.chosen,Int.cast_sum]
      rw [matchD]
      exact eq)
  have hu : Forest.eval (fun a => (U₀ a:ℝ)) (g t) =
      (den g A.P:ℝ)*∑ a : A.P, (A.α t a:ℝ) * (2^f (p a)*(v a:ℝ)) := by
    rw [kernel_eval val.basis _ _ _ ht,←(A.P.orderIsoOfFin rfl).toEquiv.sum_comp]
    simp only [Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
    rfl
  have hd : Forest.eval (fun a => (D₀ a:ℝ)) (fun a => c t (G.orderIsoOfFin rfl a)) =
      (den g A.P:ℝ) * ∑ a, (c t (A.e a):ℝ)*(2^f (gapBin a)*(D a:ℝ)) := by
    let dg := fun a : G => (den g A.P:ℝ)*(2^f (gapBin (A.e.symm a))*(D (A.e.symm a):ℝ))
    have e1 : Forest.eval (fun a => (D₀ a:ℝ)) (fun a => c t (G.orderIsoOfFin rfl a)) =
        Forest.eval dg (c t) := by
      unfold Forest.eval
      rw [←(G.orderIsoOfFin rfl).toEquiv.sum_comp]
      simp only [gaps,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
      rfl
    rw [e1,←eval_reindex A.e,Forest.eval,mul_sum]
    apply sum_congr rfl
    intro a _
    simp only [dg,Function.comp_apply,Equiv.symm_apply_apply,mul_left_comm]
  rw [hu,hd,←mul_add]
  exact mul_pos (Int.cast_pos.mpr (den_bounds val.basis (by omega) hg).1) sh

end
end XYSort.RAM.Restore.Local
end

-- Solutions.RestoreSemantic
section
namespace XYSort.RAM.Restore.Local
open Blocks Finset Cut.Columns PCols Signed
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {M n l q : ℕ} {G good : Finset (Fin M)} {A : Plan M G}
    {R : RowPartition (A.kept n (Hpar n) good) (A.block (Hpar n)) l}
    {e : Order A n}
    {x : ∀ i : Fin l, Fin (A.cols (Hpar n) digitRounds (R.id i)).card → ℤ}
    {w : Fin l → ℕ} {g : Fin M → Fin q → ℤ} {c : Fin M → G → ℤ}
local notation "Val" => Valid A n (Hpar n) (digitDepth n) digitRounds good Subtype.val g c
local notation "U₀" => values (kernel g A.P) (pivot R e x) (pivotShift R w)
local notation "D₀" => gaps (den g A.P) (gap R e x) (gapShift R w)
local notation "H₀" => physical n A c R e
theorem times_shift {b d m : ℕ} {z : ℤ} (lo : b+d≤m) (hi : z.natAbs≤2^d) :
    (2^b*z).natAbs≤2^m := by
  rw [Int.natAbs_mul,Int.natAbs_pow]
  exact (Nat.mul_le_mul_left (2^b) hi).trans
    ((pow_add (2:ℕ) _ _).symm.le.trans (Nat.pow_le_pow_right (by decide) lo))

theorem semantic (val : Val) (hn : 2≤n) (hq : q≤2*n) (hm : G.card≤12*n)
    (hcount : q+Fintype.card G<n^50)
    (hg : ∀ t ∈ good, Forest.mass (g t)≤n^4)
    (hc : ∀ t ∈ good, Forest.mass (c t)≤n^4)
    (hs : ∀ t ∈ good, ∀ i : G, c t i≠0 → i.val≤t)
    (hl : M-good.card≤2*groupLoss n (matchingCount n))
    (hx : ∀ i j, FP.Fits (w i) (x i j))
    (budget : ∑ i,w i≤111000000*n*ell n)
    (le : (∑ i, ((H₀).errors x i).card)≤M/Hpar n) :
    (∀ i, (U₀ i).natAbs≤2^(115000000*n*ell n)) ∧
    (∀ i, (D₀ i).natAbs≤2^(115000000*n*ell n)) ∧
    (univ.filter fun t => ¬(0<Forest.eval (fun i => (U₀ i:ℝ)) (g t) +
      Forest.eval (fun i => (D₀ i:ℝ)) (fun i => c t (G.orderIsoOfFin rfl i)))).card ≤ lossLimit n M := by
  have full := cap_size hn hq hm budget
  refine ⟨?_,?_,?_⟩
  · intro i
    apply le_trans _ (Nat.pow_le_pow_right (by decide : 0<2) full)
    apply values_size val.basis hn hq hg
    intro j
    exact times_shift (atBin_size val R w _) (pivot_size hx e (A.P.orderIsoOfFin rfl j))
  · intro i
    have bound := times_shift (atBin_size val R w (gapBin (A.e.symm (G.orderIsoOfFin rfl i))))
      (gap_size hx e (A.e.symm (G.orderIsoOfFin rfl i)))
    unfold gaps
    rw [Int.natAbs_mul]
    apply (Nat.mul_le_mul (den_size val.basis (by omega) hg).le bound).trans
    rw [←pow_add]
    apply Nat.pow_le_pow_right (by decide)
    unfold ratioHeight
    rw [Nat.mul_assoc] at full
    rw [Nat.mul_assoc]
    omega
  · let S := A.kept n (Hpar n) good
    let wrong := fun t => ¬(0<Forest.eval (fun i => (U₀ i:ℝ)) (g t) +
      Forest.eval (fun i => (D₀ i:ℝ)) (fun i => c t (G.orderIsoOfFin rfl i)))
    have cover : univ.filter wrong ⊆ (univ \ good) ∪ A.lost n (Hpar n) good ∪ S.filter wrong := by
      intro t ht
      by_cases f : t ∈ good
      · by_cases cut : t ∈ A.lost n (Hpar n) good
        · exact mem_union_left _ (mem_union_right _ cut)
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨f,cut⟩,(mem_filter.mp ht).2⟩)
      · exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨mem_univ _,f⟩))
    have few : good.card ≤ M := by simpa using card_le_univ good
    apply (cover_loss _ _ _ cover).trans
    refine Nat.add_le_add (Nat.add_le_add hl
      (val.loss.trans (Nat.div_le_div_right (Nat.mul_le_mul_right _ few)))) (le_trans ?_ le)
    rw [R.count wrong]
    apply sum_le_sum
    intro i _
    apply card_le_card
    intro j hj
    by_contra no
    exact (mem_filter.mp hj).2 (positive (e:=e) val hn hcount hg hc hs hx i j no)

end
end XYSort.RAM.Restore.Local
end

-- Solutions.RestoreSetup
section
namespace XYSort.RAM.Restore
open FP MS PJ
variable {n K Q q k g : ℕ} {s z : Data}
theorem cfg_depth (hk : 2≤K) (hn : 16≤n) :
    (cfg K n Q).d=Nat.clog K ((rootCeil n 10)^6) := by
  have lo := (rootCeil_bounds hn (by decide : 8≤10)).2.1
  have p : 1<rootCeil n 10 := by
    by_contra! h
    have := lo.trans (Nat.pow_le_pow_left h _)
    simp at this
    omega
  exact max_eq_right (Nat.clog_pos hk (p.trans_le (Nat.le_self_pow (by decide : 6≠0) _)))

variable (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n)) (s : Data)
theorem measure_run (room : (cfg K n Q).Room n q k g (radix U n)) (base : Base n s)
    (hw : (cfg K n Q).W ≤ n) :
    ∃ t ≤ 50*n, ∃ z, Exec U X Y tape (measure K) s t z ∧ Stable s z 8 ∧
      z.mem=s.mem ∧ z.reg 5=(cfg K n Q).d ∧ z.reg 6=(cfg K n Q).W ∧ z.reg 7=(cfg K n Q).wide := by
  have hn := room.hn
  have hk : 2≤K := room.hk
  have word := room.word
  have fit : n^10<radix U n := (Nat.pow_le_pow_right (by omega : 0<n) (by decide : 10≤12)).trans_lt (by omega)
  obtain ⟨a,ea,sa,ma,r5⟩ := GB.tenth_run U X Y tape base (by omega) fit
  have ⟨pos,_,_,small⟩ := rootCeil_bounds (by omega : 16≤n) (by decide : 8≤10)
  have lim : rootCeil n 10≤n := (Nat.le_self_pow (by decide : 4≠0) _).trans small
  have kfit : 2*K<radix U n := by
    have kw : K≤(cfg K n Q).W := Nat.le_self_pow room.hd.ne' _
    have num := room.num
    have mem := room.mem
    omega
  have bound (j : ℕ) (hj : j≤10) := ((Nat.pow_le_pow_left lim j).trans
    (Nat.pow_le_pow_right (by omega : 0<n) hj)).trans_lt fit
  let τ := dropTape tape (GB.tenthLen n)
  let b := calculate U X Y τ a (measureOps K)
  have eb : Exec U X Y τ (straight (measureOps K)) a 4 b := straight_exec U X Y _ _ _
  have sb : Stable s b 8 := by
    intro j hj
    simp only [b,measureOps,calculate,Prim.eval,Data.write,if_false,show j≠2 by omega,show j≠3 by omega]
    exact sa _ hj
  have b2 : b.reg 2=(rootCeil n 10)^6 := by
    simp (config:={decide:=true}) only [b,measureOps,calculate,Prim.eval,Data.write,Op.eval,if_false,
      if_true,r5,show (rootCeil n 10)*(rootCeil n 10)=(rootCeil n 10)^2 by ring,
      show (rootCeil n 10)^2*rootCeil n 10=(rootCeil n 10)^3 by ring,
      show (rootCeil n 10)^3*(rootCeil n 10)^3=(rootCeil n 10)^6 by ring,
      Nat.mod_eq_of_lt (bound 2 (by decide)),Nat.mod_eq_of_lt (bound 3 (by decide)),
      Nat.mod_eq_of_lt (bound 6 (by decide))]
  have b3 : b.reg 3=K := Nat.mod_eq_of_lt (by omega : K<radix U n)
  have eq := cfg_depth (Q:=Q) hk (by omega : 16≤n)
  have wide : (2*K)^Nat.clog K ((rootCeil n 10)^6)<radix U n := by
    rw [←eq]
    change (cfg K n Q).wide<_
    have := room.tiny
    have := room.mem
    omega
  obtain ⟨z,ez,sz,mz,z5,z6,z7⟩ := GB.logLoop_run U X Y (dropTape τ 4)
    (base_keep base sb) b2 b3 (Nat.pow_pos pos) hk kfit wide
  rw [←eq] at ez z5 z6 z7
  refine ⟨GB.tenthLen n+(4+GB.logLen (cfg K n Q).d),?_,z,.seq ea (.seq eb ez),
    fun j hj => (sz j (by omega)).trans (sb j hj),mz.trans ma,z5,z6,z7⟩
  have := room.bounds.2.1
  unfold GB.tenthLen GB.logLen
  omega

set_option maxHeartbeats 2000000 in
theorem setup_run (room : (cfg K n Q).Room n q k g (radix U n)) (base : Base n s)
    (hw : (cfg K n Q).W≤n)
    (rq : s.reg 160=q) (rk : s.reg 161=k) (rg : s.reg 162=g) (rQ : s.reg 163=Q)
    (re : s.reg 168=ell n) :
    ∃ t ≤ 100*n, ∃ z, Exec U X Y tape (setup K) s t z ∧ Stable s z 171 ∧
      z.mem=s.mem ∧ (cfg K n Q).Args n q k g z ∧
      z.reg 80=(cfg K n Q).W ∧ z.reg 81=k ∧ z.reg 82=g := by
  obtain ⟨t,ht,a,ea,sa,ma,r5,r6,r7⟩ := measure_run U X Y tape s room base hw
  have hn := room.hn
  have mem := room.mem
  have bits := room.bounds
  have tiny := room.tiny
  have dc : k*Q+Q≤n^5 := room.dCap
  have sh := room.shape
  have num := room.num
  have word := room.word
  have le := room.le
  have bound (j : ℕ) (hj : j≤12) := (Nat.pow_le_pow_right (by omega : 0<n) hj).trans_lt
    (show n^12<radix U n by omega)
  let z := calculate U X Y (dropTape tape t) a setupOps
  have ez : Exec U X Y (dropTape tape t) (straight setupOps) a 18 z := straight_exec U X Y _ _ _
  have w : 120000000*n<radix U n := bits.1.trans_lt (by omega)
  have left : 1 <<< (ell n)=Packed.base n := by rw [Nat.shiftLeft_eq,one_mul]; rfl
  refine ⟨t+18,by omega,z,.seq ea ez,?_,ma,?_,?_,?_,?_⟩
  · intro j hj
    simp only [z,setupOps,calculate,Prim.eval,Data.write,if_false,show j≠2 by omega,show j≠3 by omega,
      show j≠4 by omega,show j≠80 by omega,show j≠81 by omega,show j≠82 by omega,show j≠164 by omega,
      show j≠165 by omega,show j≠166 by omega,show j≠167 by omega,show j≠169 by omega,show j≠170 by omega,
      show j≠171 by omega]
    exact sa _ (by omega)
  · constructor
    all_goals
      simp (config:={decide:=true}) only [z,setupOps,calculate,Prim.eval,Data.write,Op.eval,if_true,
        if_false,r5,r6,r7,sa 160 (by decide),sa 161 (by decide),sa 162 (by decide),sa 163 (by decide),
        sa 168 (by decide),sa 0 (by decide),sa 1 (by decide),sa 9 (by decide),rq,rk,rg,rQ,re,
        base.1,base.2.1,base.2.2,add_zero,left,show n*n=n^2 by ring,show n^2*n=n^3 by ring,
        show n^2*n^3=n^5 by ring,show n^3*n^3=n^6 by ring,show n^6*n^6=n^12 by ring,
        Nat.mod_eq_of_lt (bound 2 (by decide)),Nat.mod_eq_of_lt (bound 3 (by decide)),
        Nat.mod_eq_of_lt (bound 5 (by decide)),Nat.mod_eq_of_lt (bound 6 (by decide)),
        Nat.mod_eq_of_lt (bound 12 (by decide)),Nat.mod_eq_of_lt (show 300<radix U n by omega),
        Nat.mod_eq_of_lt (show 300*n^5<radix U n by omega),Nat.mod_eq_of_lt (show k*Q<radix U n by omega),
        Nat.mod_eq_of_lt (show 120000000<radix U n by omega),Nat.mod_eq_of_lt w]
      try first | rfl | apply Nat.mod_eq_of_lt;omega
  all_goals
    simp (config:={decide:=true}) only [z,setupOps,calculate,Prim.eval,Data.write,Op.eval,if_true,
      if_false,r6,sa 161 (by decide),sa 162 (by decide),sa 9 (by decide),rk,rg,base.2.2,add_zero]
    apply Nat.mod_eq_of_lt;omega

end XYSort.RAM.Restore
end

-- Solutions.RestoreFits
section
namespace XYSort.RAM.Restore.Local
open FP Blocks Finset Cut.Columns PCols Cross
open scoped Classical
noncomputable section
variable {M n l q k g' N : ℕ} {G good : Finset (Fin M)} {A : Plan M G}
    {R : RowPartition (A.kept n (Hpar n) good) (A.block (Hpar n)) l}
    {e : Order A n} {s : Data} {C : Config}
    {x : ∀ i : Fin l, Fin (A.cols (Hpar n) digitRounds (R.id i)).card → ℤ}
    {w : Fin l → ℕ} {g : Fin M → Fin q → ℤ} {c : Fin M → G → ℤ}
local notation "Val" => Valid A n (Hpar n) (digitDepth n) digitRounds good Subtype.val g c
private theorem times_fit {a b W : ℕ} {x y : ℤ} (small : x.natAbs<2^a) (lo : y.natAbs≤2^b)
    (lim : a+b+2≤W) : Fits W (x*y) := by
  apply Ratio.source_fit (h:=a+b) _ lim
  rw [Int.natAbs_mul,pow_add]
  exact (Nat.mul_le_mul_left _ lo).trans_lt (Nat.mul_lt_mul_of_pos_right small (by positivity))

set_option maxHeartbeats 1300000 in
theorem input (room : C.Room n q A.P.card G.card N) (ww : C.W≤n)
    (val : Val) (hg : ∀ t ∈ good, Forest.mass (g t)≤n^4)
    (hx : ∀ i j, FP.Fits (w i) (x i j))
    (budget : ∑ i,w i≤111000000*n*ell n)
    (prec : ∀ m : ℕ, (m:ℝ)≤(n:ℝ)^(53/100:ℝ) → ratioHeight n q+m+20≤C.W)
    (height : ratioHeight n q+2≤C.Q)
    (bits : ∀ i, (w i : ℝ)≤(n:ℝ)^(53/100:ℝ))
    (mat : Rect s C.Q (312*n^5) (A.P.card*C.Q) C.Q (kernel g A.P))
    (det : Code s C.Q (300*n^5+A.P.card*C.Q) (den g A.P))
    (vec : ∀ j, Code s C.W (330*n^5+j.val*C.W) (pivot R e x j))
    (gaps : ∀ j, Code s C.W (331*n^5+j.val*C.W) (gap R e x j))
    (vs : ∀ j, s.mem (332*n^5+j.val)=pivotShift R w j)
    (gs : ∀ j, s.mem (333*n^5+j.val)=gapShift R w j) :
    C.DataOK n s (kernel g A.P) (den g A.P) (pivot R e x) (gap R e x) (pivotShift R w) (gapShift R w) := by
  have hn := room.hn
  have hq := room.shape.2.1
  have hm := room.shape.2.2
  have hK := kernel_size val.basis (by omega : 2≤n) hq hg
  have hD := den_size val.basis (by omega : 0<n) hg
  have hi (b : ℕ) : ratioHeight n q+widthAt R w b+2≤C.W := by
    by_cases h : ∃ i,R.id i=b
    · obtain ⟨i,rfl⟩ := h
      rw [widthAt_hit]
      have := prec _ (bits i)
      omega
    rw [widthAt_miss R w _ h]
    have := prec 0 (by simp; positivity)
    omega
  have hshift (b : ℕ) : atBin R w b + C.W≤Packed.width n*ell n := by
    have := atBin_size val R w b
    have := cap_size (by omega : 2≤n) hq hm budget
    have he : 0<ell n := Nat.clog_pos (by decide) (by omega)
    have ne := Nat.le_mul_of_pos_right n he
    unfold Packed.width
    rw [Nat.mul_assoc]
    rw [Nat.mul_assoc 115000000] at this
    omega
  exact ⟨mat,det,vec,gaps,vs,gs,
    fun i j => Ratio.source_fit (hK i j) height,Ratio.source_fit hD height,
    fun i j => times_fit (hK i j) (pivot_size hx e (A.P.orderIsoOfFin rfl j)) (hi _),
    fun j => times_fit hD (gap_size hx e (A.e.symm (G.orderIsoOfFin rfl j))) (hi _),
    fun j => hshift _,fun j => hshift _⟩

end
end XYSort.RAM.Restore.Local
end

-- Solutions.RestoreProduct
section
namespace XYSort.RAM.Restore
open MS FP PJ
variable {n q k g a b i N : ℕ} {C : Config} {s z : Data} {x y : ℤ}
structure Scratch (n : ℕ) (s : Data) : Prop where
  r110 : s.reg 110=340*n^5
  r111 : s.reg 111=341*n^5
  r112 : s.reg 112=342*n^5
  r113 : s.reg 113=343*n^5
  r114 : s.reg 114=344*n^5

theorem Scratch.move (h : Scratch n s) (st : Stable s z 109) : Scratch n z := by
  cases h
  constructor <;> rw [st _ (by decide)] <;> assumption

theorem higher (st : Stable s z a) (h : a≤b) : Stable s z b := fun j hj => st j (by omega)

def Config.mulTime (C : Config) := (100*C.K*C.K+1000)*(C.d+1)*C.wide

def Config.unit (C : Config) := C.mulTime+100*(C.W+1)

theorem prod_code {p : ℕ}
    (val : ∀ j<2*p, s.mem (a+j)=res p x*res p y/2^j%2) : Code s p a (x*y) := by
  have eq : res p (x*y) = res p x*res p y%2^p := by
    rw [←res_cast,Nat.cast_mul]
    exact res_eq ((res_mod p x).mul (res_mod p y)).symm
  intro j hj
  have ht : 2^j*2 ∣ 2^p := by rw [←pow_succ]; exact pow_dvd_pow _ hj
  rw [val _ (by omega),eq,←Nat.mod_mul_right_div_self,←Nat.mod_mul_right_div_self,
    Nat.mod_mod_of_dvd _ ht]

variable (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n)) (s : Data)
set_option maxHeartbeats 2000000 in
theorem scalar_run (room : C.Room n q k g (radix U n)) (base : Base n s)
    (args : C.Args n q k g s) (sc : Scratch n s)
    (ra : s.reg 64=a) (rb : s.reg 65=b) (fa : a+C.Q≤340*n^5) (fb : b+C.W≤340*n^5)
    (vx : Code s C.Q a x) (vy : Code s C.W b y) (fit : Fits C.Q x) :
    ∃ t ≤ Ratio.copyTime C.W+(6+C.mulTime), ∃ z, Exec U X Y tape (scalar C.K) s t z ∧
      Stable s z 63 ∧ (∀ i, i<341*n^5 ∨ 345*n^5≤ i → z.mem i=s.mem i) ∧
      Code z C.W (341*n^5) (x*y) := by
  have ⟨_,dd,_,_⟩ := room.bounds
  have mem := room.mem
  have hw := room.hw
  have tiny := room.tiny
  obtain ⟨u,eu,su,fu,vu⟩ := Ratio.copy_run (i:=64) (j:=163) (l:=9) (m:=112) (r:=165)
    U X Y tape s base ⟨by decide,ra⟩ ⟨by decide,args.r163⟩ ⟨by decide,base.2.2⟩
    ⟨by decide,sc.r112⟩ ⟨by decide,args.r165⟩ room.hp (by omega) (by omega) (by omega)
    (by omega) vx fit (.inl (by omega))
  rw [pow_zero,one_mul] at vu
  let τ := dropTape tape (Ratio.copyTime C.W)
  let v := calculate U X Y τ u mulArgs
  have ev : Exec U X Y τ (straight mulArgs) u 6 v := straight_exec U X Y _ _ _
  have sv : Stable u v 47 := by
    intro j hj
    simp only [v,mulArgs,calculate,Prim.eval,Data.write,if_false,show j≠30 by omega,
      show j≠35 by omega,show j≠36 by omega,show j≠39 by omega,show j≠45 by omega,show j≠46 by omega]
  have regs : v.reg 30=343*n^5 ∧ v.reg 35=C.d ∧ v.reg 36=344*n^5 ∧
      v.reg 39=342*n^5 ∧ v.reg 45=b ∧ v.reg 46=341*n^5 := by
    simp (config:={decide:=true}) only [v,mulArgs,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,su 113 (by decide),su 166 (by decide),su 114 (by decide),su 112 (by decide),
      su 65 (by decide),su 111 (by decide),su 9 (by decide),base.2.2,sc.r113,sc.r114,
      sc.r112,sc.r111,args.r166,rb,Nat.add_zero]
    repeat' first | constructor | apply Nat.mod_eq_of_lt; omega
  obtain ⟨v30,v35,v36,v39,v45,v46⟩ := regs
  have sep : FM.DisjointMul C.K C.d (343*n^5) (344*n^5) (342*n^5) b (341*n^5) := by
    unfold FM.DisjointMul
    change Apart _ (3*C.wide) _ _ ∧ Apart _ (3*C.wide) _ C.W ∧ Apart _ (3*C.wide) _ C.W ∧
      Apart _ (3*C.wide) _ (2*C.W) ∧ Apart _ _ _ C.W ∧ Apart _ _ _ C.W
    refine ⟨.inl ?_,.inr ?_,.inr ?_,.inr ?_,.inr ?_,.inr ?_⟩ <;> omega
  obtain ⟨t,ht,z,ez,sz,fz,vz⟩ := FM.multiply_correct C.K U X Y (dropTape τ 6) v room.hk
    room.hd room.size room.room (by change 343*n^5+3*C.wide<_;omega) (by omega)
    (by change 342*n^5+C.W<_;omega) (by change b+C.W<_;omega) (by change 341*n^5+2*C.W<_;omega)
    (base_keep (base_keep base su) sv) v30 v35 v36 v39 v45 v46 sep (res_lt C.W x) (res_lt C.W y)
    vu (code_move vy fu (.inl (by change b+C.W≤342*n^5;omega)))
  refine ⟨Ratio.copyTime C.W+(6+t),Nat.add_le_add_left (Nat.add_le_add_left ht _) _,z,
    .seq eu (.seq ev ez),fun j hj => (sz j (by omega)).trans ((sv j (by omega)).trans (su j hj)),
    ?_,prod_code vz⟩
  intro i hi
  change ∀ j, (j<343*n^5 ∨ 343*n^5+3*C.wide≤j) → _ →
    (j<341*n^5 ∨ 341*n^5+2*C.W≤j) → z.mem j=u.mem j at fz
  exact (fz i (by omega) (by omega) (by omega)).trans (fu i (by omega))

end XYSort.RAM.Restore
end

-- Solutions.RestoreTerm
section
namespace XYSort.RAM.Restore
open MS FP PJ
variable {n q k g a b l r j i m : ℕ} {C : Config} {s z : Data} {x y u : ℤ}
structure Elem (C : Config) (n : ℕ) (s : Data) (a b l : ℕ) (x y : ℤ) (r : ℕ) : Prop where
  fa : a+C.Q≤340*n^5
  fb : b+C.W≤340*n^5
  fl : l<340*n^5
  vx : Code s C.Q a x
  vy : Code s C.W b y
  rr : s.mem l=r
  fit : Fits C.Q x
  ok : Fits C.W (x*y)
  lo : r+C.W≤Packed.width n*ell n

theorem Elem.move (e : Elem C n s a b l x y r) (keep : ∀ i, i<340*n^5 → z.mem i=s.mem i) :
    Elem C n z a b l x y r := by
  obtain ⟨fa,fb,fl,vx,vy,rr,fit,ok,lo⟩ := e
  exact ⟨fa,fb,fl,fun i hi => (keep _ (by omega)).trans (vx i hi),
    fun i hi => (keep _ (by omega)).trans (vy i hi),(keep _ fl).trans rr,fit,ok,lo⟩

variable (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n)) (s : Data)
set_option maxHeartbeats 2500000 in
theorem term_run (room : C.Room n q k g (radix U n)) (base : Base n s)
    (args : C.Args n q k g s) (sc : Scratch n s)
    (ra : s.reg 75=a) (rb : s.reg 76=b) (rl : s.reg 77=l) (rj : s.reg 78=1+j)
    (rh : s.reg 70=340*n^5) (rp : s.reg 74=n^12)
    (e : Elem C n s (a+j*C.Q) (b+j*C.W) (l+j) x y r) (c : Counts s n (340*n^5) m u) :
    ∃ t ≤ C.unit-3, ∃ z, Exec U X Y tape (term C.K) s t z ∧ Stable s z 69 ∧ Work n s z ∧
      Counts z n (340*n^5) (m+C.W*Packed.base n) (u+2^r*(x*y)) := by
  have ⟨w,_,_,ww⟩ := room.bounds
  have mem := room.mem
  have bits := room.bits
  obtain ⟨fa,fb,fl,vx,vy,rr,fit,ok,lo⟩ := e
  let v := calculate U X Y tape s getArgs
  have ev : Exec U X Y tape (straight getArgs) s 7 v := straight_exec U X Y _ _ _
  have sv : Stable s v 69 := by
    intro i hi
    simp only [v,getArgs,calculate,Prim.eval,Data.write,if_false,show i≠64 by omega,
      show i≠65 by omega,show i≠66 by omega,show i≠67 by omega]
  have regs : v.reg 64=a+j*C.Q ∧ v.reg 65=b+j*C.W ∧ v.reg 66=r := by
    simp (config:={decide:=true}) only [v,getArgs,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,rj,base.2.1,ra,rb,rl,args.r163,args.r165,
      dec (by omega : 0<1+j) (by omega : 1+j<radix U n),show 1+j-1=j by omega,
      Nat.mod_eq_of_lt (show j*C.Q<radix U n by omega),Nat.mod_eq_of_lt (show j*C.W<radix U n by omega),
      Nat.mod_eq_of_lt (show l+j<radix U n by omega),rr]
    repeat' first | constructor | apply Nat.mod_eq_of_lt; omega
  obtain ⟨t,ht,d,ed,sd,fd,vd⟩ := scalar_run U X Y (dropTape tape 7) v room
    (base_keep base sv) (args.move (higher sv (by decide))) (sc.move (higher sv (by decide)))
    regs.1 regs.2.1 fa fb vx vy fit
  let τ := dropTape (dropTape tape 7) t
  let w₁ := calculate U X Y τ d addArgs
  have ew : Exec U X Y τ (straight addArgs) d 2 w₁ := straight_exec U X Y _ _ _
  have sw : Stable d w₁ 23 := by
    intro i hi
    simp only [w₁,addArgs,calculate,Prim.eval,Data.write,if_false,show i≠22 by omega,show i≠23 by omega]
  have sd' : Stable s d 69 := fun j hj => (sd j (by omega)).trans (sv j hj)
  have sw' : Stable s w₁ 69 := fun j hj => (sw j (by omega)).trans (sd' j hj)
  have regs' : w₁.reg 22=341*n^5 ∧ w₁.reg 23=r := by
    simp (config:={decide:=true}) only [w₁,addArgs,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,sd 66 (by decide),regs.2.2,sd' 111 (by decide),sc.r111,
      sd' 9 (by decide),base.2.2,Nat.add_zero]
    repeat' first | constructor | apply Nat.mod_eq_of_lt; omega
  obtain ⟨z,ez,sz,fz,vz⟩ := scatter_run U X Y (dropTape τ 2) w₁ room.sp
    (by show 341*n^5+C.W<_;omega) (by show 340*n^5+Packed.width n<_;omega)
    (by omega) lo room.hw (base_keep base sw') regs'.1 regs'.2
    ((sw' _ (by decide)).trans args.r165) ((sw' _ (by decide)).trans rh)
    ((sw' _ (by decide)).trans rp) ((sw' _ (by decide)).trans args.r168)
    (c.move (fun i _ hi => fd i (.inl (by omega)))) vd ok
  refine ⟨7+(t+(2+scatterTime C.W)),?_,z,.seq ev (.seq ed (.seq ew ez)),
    fun j hj => (sz j (by omega)).trans (sw' j hj),?_,vz⟩
  · unfold Ratio.copyTime tabTime at ht
    unfold Config.unit scatterTime
    omega
  · intro i hi
    exact (fz i (by omega)).trans (fd i (by omega))

end XYSort.RAM.Restore
end

-- Solutions.RestoreSum
section
namespace XYSort.RAM.Restore
open MS FP PJ Finset
variable {n q k g a b l d m i : ℕ} {C : Config} {s z : Data}
def summand {m : ℕ} (x y : Fin m → ℤ) (r : Fin m → ℕ) (j : Fin m) :=
  x j * (2^r j*y j)

def runningSum {m : ℕ} (f : Fin m → ℤ) (i : ℕ) := ∑ j ∈ univ.filter (fun j : Fin m => j.val< i), f j

theorem prefix_succ {x y : Fin m → ℤ} {r : Fin m → ℕ} (hi : i<m) :
    runningSum (summand x y r) (i+1) =
      runningSum (summand x y r) i + 2^r ⟨i,hi⟩*(x ⟨i,hi⟩*y ⟨i,hi⟩) := by
  have eq : univ.filter (fun j : Fin m => j.val< i+1)=
      insert ⟨i,hi⟩ (univ.filter (fun j : Fin m => j.val< i)) := by
    ext j
    simp only [mem_filter,mem_insert,mem_univ,true_and,Fin.ext_iff]
    omega
  unfold runningSum
  rw [eq,sum_insert (by simp)]
  unfold summand
  ring

def Line (C : Config) (n : ℕ) (s : Data) (a b l : ℕ) (x y : Fin m → ℤ) (r : Fin m → ℕ) :=
  ∀ j : Fin m, Elem C n s (a+j.val*C.Q) (b+j.val*C.W) (l+j.val) (x j) (y j) (r j)

def Stay (s z : Data) := ∀ j, (j<2 ∨ j=9 ∨ 69<j) → j≠78 → z.reg j=s.reg j

theorem Stay.high (h : Stay s z) : Stable s z 78 := fun j hj => h j (by omega) (by omega)

variable (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n)) (s : Data)
set_option maxHeartbeats 2500000 in
theorem sumLoop_run {x y : Fin m → ℤ} {r : Fin m → ℕ}
    (room : C.Room n q k g (radix U n)) (base : Base n s)
    (args : C.Args n q k g s) (sc : Scratch n s) (hm : m≤2*n)
    (ra : s.reg 75=a) (rb : s.reg 76=b) (rl : s.reg 77=l) (rj : s.reg 78=1)
    (rh : s.reg 70=340*n^5) (rp : s.reg 74=n^12) (re : s.reg 81=m)
    (line : Line C n s a b l x y r) (c : Counts s n (340*n^5) 0 0) :
    ∃ t ≤ m*C.unit+2, ∃ z, Exec U X Y tape (sumLoop C.K) s t z ∧ Stay s z ∧ Work n s z ∧
      Packed.Counters z n (340*n^5) (∑ j, summand x y r j) := by
  let I (i : ℕ) (u : Data) := Stay s u ∧ Work n s u ∧
    Counts u n (340*n^5) (i*(C.W*Packed.base n)) (runningSum (summand x y r) i)
  have init : I 0 s := by
    refine ⟨fun _ _ _ => rfl,fun _ _ => rfl,?_⟩
    simpa [runningSum] using c
  have body (i : ℕ) (hi : i<m) (u : Data) (τ : ℕ → Fin (radix U n)) (cur : u.reg 78=1+i)
      (stop : u.reg 81=1+m-1) (unit : u.reg 1=1) (inv : I i u) :
      ∃ t z, Exec U X Y τ (term C.K) u t z ∧ 0≤t ∧ t≤C.unit-3 ∧
        z.reg 78=1+i ∧ z.reg 81=1+m-1 ∧ z.reg 1=1 ∧ I (i+1) (z.write (radix U n) 78 (1+i+1)) := by
    obtain ⟨su,fu,cu⟩ := inv
    obtain ⟨t,ht,z,ez,sz,fz,cz⟩ := term_run U X Y τ u room (base_keep base su.high)
      (args.move (higher su.high (by decide))) (sc.move (higher su.high (by decide)))
      ((su _ (by decide) (by decide)).trans ra) ((su _ (by decide) (by decide)).trans rb)
      ((su _ (by decide) (by decide)).trans rl) cur ((su _ (by decide) (by decide)).trans rh)
      ((su _ (by decide) (by decide)).trans rp)
      ((line ⟨i,hi⟩).move (fun j hj => fu _ (.inl hj))) cu
    refine ⟨t,z,ez,Nat.zero_le _,ht,(sz _ (by decide)).trans cur,(sz _ (by decide)).trans stop,
      (sz _ (by decide)).trans unit,?_,fun j hj => (fz _ hj).trans (fu _ hj),?_⟩
    · intro j hj ne
      exact (show (z.write (radix U n) 78 (1+i+1)).reg j=z.reg j from if_neg ne).trans
        ((sz _ hj).trans (su _ hj ne))
    · rw [Nat.succ_mul i,prefix_succ hi]
      exact cz
  have mem := room.mem
  have num := room.num
  have hn := room.hn
  obtain ⟨t,z,ez,_,ht,_,_,_,sz,fz,cz⟩ := exec_range_bounds
    (base:=1) (m:=m) (cur:=78) (last:=81) (one:=1) U X Y tape s _ I
    (fun _ => 0) (fun _ => C.unit-3) (by decide) (by decide) (by omega) (by omega)
    rj (by omega) base.2.1 init body
  rw [rangeCost_const,Nat.sub_add_cancel (by unfold Config.unit;omega : 3≤C.unit),mul_comm] at ht
  refine ⟨t,ht,z,ez,sz,fz,?_⟩
  have eq : runningSum (summand x y r) m=∑ j, summand x y r j := by
    simp [runningSum]
  rw [eq] at cz
  obtain ⟨v,hv,sum⟩ := cz
  have bd : m*(C.W*Packed.base n)≤n^6 := by
    rw [←mul_assoc]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hm)).trans room.bins
  exact ⟨v,fun j hj => ⟨(hv j hj).1,(hv j hj).2.trans bd⟩,sum⟩

end XYSort.RAM.Restore
end

-- Solutions.RestoreRow
section
namespace XYSort.RAM.Restore
open MS FP PJ
variable {n q k g a b l d m i : ℕ} {C : Config} {s z : Data}
structure Layout where
  ma : ℕ
  mr : ℕ
  va : ℕ
  vr : ℕ
  sa : ℕ
  sr : ℕ
  dst : ℕ

def Layout.mat (L : Layout) (i : ℕ) := L.ma+i*L.mr

def Layout.vec (L : Layout) (i : ℕ) := L.va+i*L.vr

def Layout.sh (L : Layout) (i : ℕ) := L.sa+i*L.sr

def Layout.out (L : Layout) (n i : ℕ) := L.dst+i*Packed.width n

structure Params (s : Data) (L : Layout) (m : ℕ) : Prop where
  re : s.reg 81=m
  r82 : s.reg 82=L.ma
  r83 : s.reg 83=L.mr
  r84 : s.reg 84=L.va
  r85 : s.reg 85=L.vr
  r86 : s.reg 86=L.sa
  r87 : s.reg 87=L.sr
  r88 : s.reg 88=L.dst

structure RowData (C : Config) (L : Layout) (n i : ℕ) (s : Data)
    (x y : Fin m → ℤ) (r : Fin m → ℕ) : Prop where
  mi : L.mat i≤340*n^5
  vi : L.vec i≤340*n^5
  si : L.sh i≤340*n^5
  oi : L.out n i+Packed.width n≤339*n^5
  ln : Line C n s (L.mat i) (L.vec i) (L.sh i) x y r

def Config.rowCost (C : Config) (n m : ℕ) := 100*(Packed.width n+1)+m*C.unit

variable {L : Layout} (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n)) (s : Data)
set_option maxHeartbeats 2500000 in
theorem row_run {x y : Fin m → ℤ} {r : Fin m → ℕ}
    (room : C.Room n q k g (radix U n)) (base : Base n s)
    (args : C.Args n q k g s) (sc : Scratch n s) (hm : m≤2*n) (hi : i<12*n)
    (pa : Params s L m) (ri : s.reg 89=1+i) (data : RowData C L n i s x y r) :
    ∃ t ≤ C.rowCost n m-3, ∃ z, Exec U X Y tape (row C.K) s t z ∧ Stable s z 78 ∧
      (∀ j, (j<340*n^5 ∨ 345*n^5≤j) → (j<L.out n i ∨ L.out n i+Packed.width n≤j) → z.mem j=s.mem j) ∧
      ∀ j<Packed.width n, z.mem (L.out n i+j)=Packed.digit n j (∑ t, summand x y r t) := by
  have ⟨w,_,_,_⟩ := room.bounds
  have mem := room.mem
  have word := room.word
  have bl := room.le
  have num := room.num
  have hn := room.hn
  obtain ⟨ma,va,sa,oa,line⟩ := data
  let v := calculate U X Y tape s rowArgs
  have ev : Exec U X Y tape (straight rowArgs) s 15 v := straight_exec U X Y _ _ _
  have sv : Stable s v 78 := by
    intro j hj
    simp only [v,rowArgs,calculate,Prim.eval,Data.write,if_false,show j≠69 by omega,show j≠51 by omega,
      show j≠70 by omega,show j≠71 by omega,show j≠72 by omega,show j≠73 by omega,show j≠74 by omega,
      show j≠75 by omega,show j≠76 by omega,show j≠77 by omega,show j≠78 by omega]
  have regs : v.reg 51=Packed.width n ∧ v.reg 70=340*n^5 ∧ v.reg 71=L.out n i ∧
      v.reg 72=Packed.width n ∧ v.reg 73=Packed.base n ∧ v.reg 74=n^12 ∧
      v.reg 75=L.mat i ∧ v.reg 76=L.vec i ∧ v.reg 77=L.sh i ∧ v.reg 78=1 := by
    unfold Layout.mat at ma
    unfold Layout.vec at va
    unfold Layout.sh at sa
    unfold Layout.out at oa
    simp (config:={decide:=true}) only [v,rowArgs,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,ri,base.2.1,base.2.2,add_zero,pa.r82,pa.r83,pa.r84,pa.r85,
      pa.r86,pa.r87,pa.r88,sc.r110,args.r169,args.r170,args.r171,
      dec (by omega : 0<1+i) (by omega : 1+i<radix U n),show 1+i-1=i by omega,
      Nat.mod_eq_of_lt (show i*L.mr<radix U n by omega),Nat.mod_eq_of_lt (show i*L.vr<radix U n by omega),
      Nat.mod_eq_of_lt (show i*L.sr<radix U n by omega),Nat.mod_eq_of_lt (show i*Packed.width n<radix U n by omega),
      Layout.out,Layout.mat,Layout.vec,Layout.sh]
    repeat' first | constructor | apply Nat.mod_eq_of_lt; omega
  obtain ⟨v51,v70,v71,v72,v73,v74,v75,v76,v77,v78⟩ := regs
  obtain ⟨u,eu,su,fu,du⟩ := DV.wipe_correct U X Y (dropTape tape 15) v 70
    (base_keep base sv) v70 v51 (by omega)
  have work : Work n s u := fun j hj => fu _ (by omega)
  have su' : Stable s u 78 := fun j hj => (su j (by omega)).trans (sv j hj)
  let τ := dropTape (dropTape tape 15) (2+(5*Packed.width n+3))
  obtain ⟨t,ht,d,ed,sd,fd,dd⟩ := sumLoop_run U X Y τ u room (base_keep base su')
    (args.move (higher su' (by decide))) (sc.move (higher su' (by decide))) hm
    ((su _ (by decide)).trans v75) ((su _ (by decide)).trans v76)
    ((su _ (by decide)).trans v77) ((su _ (by decide)).trans v78)
    ((su _ (by decide)).trans v70) ((su _ (by decide)).trans v74) ((su' _ (by decide)).trans pa.re)
    (x:=x) (y:=y) (r:=r) (fun j => (line j).move (fun j hj => work _ (.inl hj)))
    (Counts.blank (fun j hj => by simpa using du j hj))
  have keep (j : ℕ) (lo : 70≤j) (hi : j≤74) : d.reg j=v.reg j :=
    (sd j (by omega) (by omega)).trans (su j (by omega))
  obtain ⟨t',ht',z,ez,sz,fz,dz⟩ := Packed.normalize_run U X Y (dropTape τ t)
    room.hn room.word (base_keep (base_keep base su') sd.high)
    (by show 340*n^5+Packed.width n+1<_;omega) (by show L.out n i+Packed.width n+1<_;omega)
    (.inr (by omega)) ((keep _ (by decide) (by decide)).trans v70)
    ((keep _ (by decide) (by decide)).trans v71) ((keep _ (by decide) (by decide)).trans v72)
    ((keep _ (by decide) (by decide)).trans v73) ((keep _ (by decide) (by decide)).trans v74) dd
  refine ⟨15+((2+(5*Packed.width n+3))+(t+t')),by unfold Config.rowCost;omega,
    z,.seq ev (.seq eu (.seq ed ez)),?_,?_,dz⟩
  · exact fun j hj => (sz j (by omega)).trans ((sd.high _ hj).trans (su' _ hj))
  · exact fun j hj ne => (fz _ ne).trans ((fd _ hj).trans (work _ hj))

end XYSort.RAM.Restore
end

-- Solutions.RestoreBlock
section
namespace XYSort.RAM.Restore
open MS FP PJ
variable {n q k g m t i w : ℕ} {C : Config} {s z : Data} {L : Layout}
def Writes (n a b : ℕ) (s z : Data) :=
  ∀ j, (j<340*n^5 ∨ 345*n^5≤j) → (j<a ∨ b≤j) → z.mem j=s.mem j

def BlockData (C : Config) (L : Layout) (n m : ℕ) (s : Data) (v : Fin w → ℤ) :=
  ∀ i : Fin w, ∀ u, Writes n L.dst (L.out n i.val) s u →
    ∃ (x y : Fin m → ℤ) (r : Fin m → ℕ), RowData C L n i.val u x y r ∧
      ∑ j, summand x y r j=v i

variable (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n)) (s : Data)
set_option maxHeartbeats 2500000 in
theorem block_run {v : Fin w → ℤ}
    (room : C.Room n q k g (radix U n)) (base : Base n s)
    (args : C.Args n q k g s) (sc : Scratch n s) (hm : m≤2*n) (hw : w≤12*n)
    (pa : Params s L m) (ri : s.reg 89=1) (rw : s.reg 80=w) (data : BlockData C L n m s v) :
    ∃ t ≤ w*C.rowCost n m+2, ∃ z, Exec U X Y tape (block C.K) s t z ∧ Stable s z 89 ∧
      Writes n L.dst (L.out n w) s z ∧ Packed.WordsAt z n L.dst v := by
  let I (i : ℕ) (u : Data) := (∀ j, (j<2 ∨ j=9 ∨ 78<j) → j≠89 → u.reg j=s.reg j) ∧
    Writes n L.dst (L.out n i) s u ∧
    ∀ j : Fin w, j.val< i → ∀ l<Packed.width n, u.mem (L.out n j.val+l)=Packed.digit n l (v j)
  have init : I 0 s := ⟨fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ hi => by omega⟩
  have body (i : ℕ) (hi : i<w) (u : Data) (τ : ℕ → Fin (radix U n)) (cur : u.reg 89=1+i)
      (stop : u.reg 80=1+w-1) (unit : u.reg 1=1) (inv : I i u) :
      ∃ t z, Exec U X Y τ (row C.K) u t z ∧ 0≤t ∧ t≤C.rowCost n m-3 ∧
        z.reg 89=1+i ∧ z.reg 80=1+w-1 ∧ z.reg 1=1 ∧ I (i+1) (z.write (radix U n) 89 (1+i+1)) := by
    obtain ⟨su,fu,vu⟩ := inv
    obtain ⟨x,y,r,rd,eq⟩ := data ⟨i,hi⟩ u fu
    have pu : Params u L m := by
      cases pa
      constructor <;> rw [su _ (by decide) (by decide)] <;> assumption
    have stable : Stable s u 89 := fun j hj => su j (by omega) (by omega)
    obtain ⟨t,ht,z,ez,sz,fz,vz⟩ := row_run U X Y τ u room (base_keep base stable)
      (args.move (higher stable (by decide))) (sc.move (higher stable (by decide))) hm
      (hi.trans_le hw) pu cur rd
    rw [eq] at vz
    refine ⟨t,z,ez,Nat.zero_le _,ht,(sz _ (by decide)).trans cur,(sz _ (by decide)).trans stop,
      (sz _ (by decide)).trans unit,?_,?_,?_⟩
    · intro j hj ne
      exact (show (z.write (radix U n) 89 (1+i+1)).reg j=z.reg j from if_neg ne).trans
        ((sz _ hj).trans (su _ hj ne))
    · intro j hj sep
      simp only [Layout.out,Nat.succ_mul] at sep
      exact (fz _ hj (by unfold Layout.out;omega)).trans (fu _ hj (by unfold Layout.out;omega))
    · intro j hj l hl
      change z.mem (L.out n j.val+l)=_
      by_cases e : j.val=i
      · rw [show j=(⟨i,hi⟩:Fin w) from Fin.ext e]
        exact vz l hl
      · have le := Nat.mul_le_mul_right (Packed.width n) (show j.val+1≤ i by omega)
        rw [Nat.succ_mul] at le
        have lt : L.out n j.val+l<L.out n i := by unfold Layout.out;omega
        have bound : L.out n i+Packed.width n≤339*n^5 := rd.oi
        exact (fz _ (.inl (by omega)) (.inl lt)).trans (vu j (by omega) l hl)
  have mem := room.mem
  have num := room.num
  have hn := room.hn
  obtain ⟨t,z,ez,_,ht,_,_,_,sz,fz,vz⟩ := exec_range_bounds
    (base:=1) (m:=w) (cur:=89) (last:=80) (one:=1) U X Y tape s _ I
    (fun _ => 0) (fun _ => C.rowCost n m-3) (by decide) (by decide) (by omega) (by omega)
    ri (by omega) base.2.1 init body
  rw [rangeCost_const,Nat.sub_add_cancel (by unfold Config.rowCost;omega : 3≤C.rowCost n m),mul_comm] at ht
  exact ⟨t,ht,z,ez,fun j hj => sz _ (by omega) (by omega),fz,fun j => vz j j.isLt⟩

end XYSort.RAM.Restore
end

-- Solutions.RestoreArgs
section
namespace XYSort.RAM.Restore
open MS FP PJ
variable {n q k g : ℕ} {C : Config}
def src (C : Config) (n k : ℕ) : Layout := ⟨312*n^5,k*C.Q,330*n^5,0,332*n^5,0,320*n^5⟩

def gap (C : Config) (n k : ℕ) : Layout := ⟨300*n^5+k*C.Q,0,331*n^5,C.W,333*n^5,1,321*n^5⟩

variable (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n)) (s : Data)
set_option maxHeartbeats 2000000 in
theorem prepare_run (room : C.Room n q k g (radix U n)) (base : Base n s)
 :
    ∃ z, Exec U X Y tape (straight prepare) s 13 z ∧ Stable s z 159 ∧ z.mem=s.mem ∧
      Scratch n z ∧ z.reg 100=n^5 := by
  have mem := room.mem
  have hn := room.hn
  have num := room.num
  have dc := room.dCap
  have sh := room.shape
  have ww := room.tiny
  let z := calculate U X Y tape s prepare
  refine ⟨z,straight_exec U X Y _ _ _,?_,rfl,?_⟩
  · intro j hj
    simp only [z,prepare,calculate,Prim.eval,Data.write,if_false,show j≠100 by omega,show j≠110 by omega,show j≠111 by omega,show j≠112 by omega,show j≠113 by omega,show j≠114 by omega]
  · have p2 := Nat.pow_le_pow_right (show 0<n by omega) (by decide : 2≤5)
    have p4 := Nat.pow_le_pow_right (show 0<n by omega) (by decide : 4≤5)
    constructor
    · constructor
      all_goals
        simp (config:={decide:=true}) only [z,prepare,calculate,Prim.eval,Data.write,Op.eval,if_true,if_false,
          base.1,show n*n=n^2 by ring,show n^2*n^2=n^4 by ring,show n^4*n=n^5 by ring,
          Nat.mod_eq_of_lt (show n^2<radix U n by omega),Nat.mod_eq_of_lt (show n^4<radix U n by omega),
          Nat.mod_eq_of_lt (show n^5<radix U n by omega),
          Nat.mod_eq_of_lt (show 340<radix U n by omega),
          Nat.mod_eq_of_lt (show 341<radix U n by omega),
          Nat.mod_eq_of_lt (show 342<radix U n by omega),
          Nat.mod_eq_of_lt (show 343<radix U n by omega),
          Nat.mod_eq_of_lt (show 344<radix U n by omega)]
        try first | rfl | apply Nat.mod_eq_of_lt;omega
    · simp (config:={decide:=true}) only [z,prepare,calculate,Prim.eval,Data.write,Op.eval,if_true,if_false,
        base.1,show n*n=n^2 by ring,show n^2*n^2=n^4 by ring,show n^4*n=n^5 by ring,
        Nat.mod_eq_of_lt (show n^2<radix U n by omega),Nat.mod_eq_of_lt (show n^4<radix U n by omega),
        Nat.mod_eq_of_lt (show n^5<radix U n by omega)]

set_option maxHeartbeats 2000000 in
theorem source_run (room : C.Room n q k g (radix U n)) (base : Base n s)
    (args : C.Args n q k g s) (step : s.reg 100=n^5) :
    ∃ z, Exec U X Y tape (straight source) s 14 z ∧ Stable s z 89 ∧ z.mem=s.mem ∧
      Params z (src C n k) k ∧ z.reg 89=1 ∧ z.reg 80=q := by
  have mem := room.mem
  have hn := room.hn
  have num := room.num
  have dc := room.dCap
  have sh := room.shape
  have ww := room.tiny
  let z := calculate U X Y tape s source
  refine ⟨z,straight_exec U X Y _ _ _,?_,rfl,?_⟩
  · intro j hj
    simp only [z,source,calculate,Prim.eval,Data.write,if_false,show j≠80 by omega,show j≠81 by omega,show j≠82 by omega,show j≠83 by omega,show j≠84 by omega,show j≠85 by omega,show j≠86 by omega,show j≠87 by omega,show j≠88 by omega,show j≠89 by omega]
  · constructor
    · constructor
      all_goals
        simp (config:={decide:=true}) only [z,source,calculate,Prim.eval,Data.write,Op.eval,if_true,if_false,
          base.2.2,add_zero,step,src,args.r160,args.r161,args.r163,
          Nat.mod_eq_of_lt (show 312<radix U n by omega),
          Nat.mod_eq_of_lt (show 330<radix U n by omega),
          Nat.mod_eq_of_lt (show 0<radix U n by omega),
          Nat.mod_eq_of_lt (show 332<radix U n by omega),
          Nat.mod_eq_of_lt (show 320<radix U n by omega),
          Nat.mod_eq_of_lt (show 1<radix U n by omega)]
        try first | rfl | apply Nat.mod_eq_of_lt;omega
    · simp (config:={decide:=true}) only [z,source,calculate,Prim.eval,Data.write,Op.eval,if_true,if_false,
        base.2.2,add_zero,args.r160,Nat.mod_eq_of_lt (show 1<radix U n by omega)]
      try repeat' first | constructor | apply Nat.mod_eq_of_lt;omega

set_option maxHeartbeats 2000000 in
theorem gather_run (room : C.Room n q k g (radix U n)) (base : Base n s)
    (args : C.Args n q k g s) (step : s.reg 100=n^5) :
    ∃ z, Exec U X Y tape (straight gather) s 13 z ∧ Stable s z 89 ∧ z.mem=s.mem ∧
      Params z (gap C n k) 1 ∧ z.reg 89=1 ∧ z.reg 80=g := by
  have mem := room.mem
  have hn := room.hn
  have num := room.num
  have dc := room.dCap
  have sh := room.shape
  have ww := room.tiny
  let z := calculate U X Y tape s gather
  refine ⟨z,straight_exec U X Y _ _ _,?_,rfl,?_⟩
  · intro j hj
    simp only [z,gather,calculate,Prim.eval,Data.write,if_false,show j≠80 by omega,show j≠81 by omega,show j≠82 by omega,show j≠83 by omega,show j≠84 by omega,show j≠85 by omega,show j≠86 by omega,show j≠87 by omega,show j≠88 by omega,show j≠89 by omega]
  · constructor
    · constructor
      all_goals
        simp (config:={decide:=true}) only [z,gather,calculate,Prim.eval,Data.write,Op.eval,if_true,if_false,
          base.2.2,add_zero,step,gap,args.r162,args.r164,args.r165,
          Nat.mod_eq_of_lt (show 1<radix U n by omega),
          Nat.mod_eq_of_lt (show 0<radix U n by omega),
          Nat.mod_eq_of_lt (show 331<radix U n by omega),
          Nat.mod_eq_of_lt (show 333<radix U n by omega),
          Nat.mod_eq_of_lt (show 321<radix U n by omega)]
        try first | rfl | apply Nat.mod_eq_of_lt;omega
    · simp (config:={decide:=true}) only [z,gather,calculate,Prim.eval,Data.write,Op.eval,if_true,if_false,
        base.2.2,add_zero,args.r162,Nat.mod_eq_of_lt (show 1<radix U n by omega)]
      try repeat' first | constructor | apply Nat.mod_eq_of_lt;omega

end XYSort.RAM.Restore
end

-- Solutions.RestoreData
section
namespace XYSort.RAM.Restore
open FP MS PJ
variable {n q k g N : ℕ} {C : Config} {s z : Data}
variable {T : Matrix (Fin q) (Fin k) ℤ} {D : ℤ} {v : Fin k → ℤ} {y : Fin g → ℤ}
  {f : Fin k → ℕ} {h : Fin g → ℕ}
theorem Config.Room.dst (room : C.Room n q k g N) {i : ℕ} (hi : i≤12*n) :
    i*Packed.width n≤n^5 := (Nat.mul_le_mul_right _ hi).trans room.raw

theorem srcData (room : C.Room n q k g N) (data : C.DataOK n s T D v y f h)
    (eq : z.mem=s.mem) : BlockData C (src C n k) n k z (values T v f) := by
  intro i u fu
  have sh := room.shape
  have num := room.num
  have cap := room.tCap
  have bound : (i.val+1)*(k*C.Q)≤n^5 :=
    (Nat.mul_le_mul_right _ i.isLt).trans (by rw [← Nat.mul_assoc];exact cap)
  rw [Nat.succ_mul] at bound
  have di := room.dst (show i.val+1≤12*n by omega)
  rw [Nat.succ_mul] at di
  simp only [Writes,src,Layout.out] at fu
  refine ⟨T i,v,f,⟨?_,?_,?_,?_,?_⟩,rfl⟩
  · simp only [src,Layout.mat];omega
  · simp only [src,Layout.vec,mul_zero,add_zero];omega
  · simp only [src,Layout.sh,mul_zero,add_zero];omega
  · simp only [src,Layout.out];omega
  · intro j
    simp only [src,Layout.mat,Layout.vec,Layout.sh,mul_zero,add_zero]
    have bounds := Nat.mul_le_mul_right C.Q j.isLt
    have vec := (Nat.mul_le_mul_right C.W j.isLt).trans room.vCap
    rw [Nat.succ_mul] at bounds vec
    refine ⟨by omega,by omega,by omega,?_,?_,?_,data.matFit i j,data.prodFit i j,data.vsFit j⟩
    · intro l hl
      exact (fu _ (.inl (by omega)) (.inl (by omega))).trans
        ((congrFun eq _).trans (data.mat i j l hl))
    · intro l hl
      exact (fu _ (.inl (by omega)) (.inr (by omega))).trans
        ((congrFun eq _).trans (data.vec j l hl))
    · exact (fu _ (.inl (by omega)) (.inr (by omega))).trans ((congrFun eq _).trans (data.vs j))

theorem gapData (room : C.Room n q k g N) (data : C.DataOK n s T D v y f h)
    (eq : Writes n (320*n^5) (321*n^5) s z) :
    BlockData C (gap C n k) n 1 z (gaps D y h) := by
  intro i u fu
  have sh := room.shape
  have num := room.num
  have cap := room.dCap
  have bound := (Nat.mul_le_mul_right C.W i.isLt).trans room.yCap
  rw [Nat.succ_mul] at bound
  have di := room.dst (show i.val+1≤12*n by omega)
  rw [Nat.succ_mul] at di
  simp only [Writes,gap,Layout.out] at fu
  refine ⟨fun _ => D,fun _ => y i,fun _ => h i,⟨?_,?_,?_,?_,?_⟩,?_⟩
  · simp only [gap,Layout.mat,mul_zero,add_zero];omega
  · simp only [gap,Layout.vec];omega
  · simp only [gap,Layout.sh,mul_one];omega
  · simp only [gap,Layout.out];omega
  · intro j
    simp only [gap,Layout.mat,Layout.vec,Layout.sh,mul_zero,add_zero,show j.val=0 by omega,
      zero_mul,mul_one]
    refine ⟨by omega,by omega,by omega,?_,?_,?_,data.detFit,data.gapFit i,data.gsFit i⟩
    · intro l hl
      exact (fu _ (.inl (by omega)) (.inl (by omega))).trans
        ((eq _ (.inl (by omega)) (.inl (by omega))).trans (data.det l hl))
    · intro l hl
      exact (fu _ (.inl (by omega)) (.inr (by omega))).trans
        ((eq _ (.inl (by omega)) (.inr (by omega))).trans (data.gap i l hl))
    · exact (fu _ (.inl (by omega)) (.inr (by omega))).trans
        ((eq _ (.inl (by omega)) (.inr (by omega))).trans (data.gs i))
  · simp [summand,gaps]

end XYSort.RAM.Restore
end

-- Solutions.RestoreRun
section
namespace XYSort.RAM.Restore
open MS FP PJ
variable {n q k g : ℕ}
theorem time (C : Config) {t t' : ℕ} (h : t≤q*C.rowCost n k+2)
    (h' : t'≤g*C.rowCost n 1+2) : 13+(14+(t+(13+t')))≤C.cost n q k g := by
  change _≤1000+(q+g)*(100*(Packed.width n+1))+(q*k+g)*C.unit
  simp only [Config.rowCost,one_mul,Nat.mul_add q,Nat.mul_add g,Nat.add_mul,
    Nat.mul_assoc q k] at h h' ⊢
  omega

set_option maxHeartbeats 2200000 in
theorem run_correct (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n)) (s : Data)
    (C : Config) (T : Matrix (Fin q) (Fin k) ℤ) (D : ℤ) (v : Fin k → ℤ) (y : Fin g → ℤ)
    (f : Fin k → ℕ) (h : Fin g → ℕ) (room : C.Room n q k g (radix U n))
    (base : Base n s) (args : C.Args n q k g s) (data : C.DataOK n s T D v y f h) :
    ∃ t ≤ C.cost n q k g, ∃ z, Exec U X Y tape (run C.K) s t z ∧ Stable s z 159 ∧
      (∀ i, i<320*n^5 ∨ 322*n^5≤ i → i<340*n^5 ∨ 345*n^5≤ i → z.mem i=s.mem i) ∧
      Packed.Input z n (values T v f) (gaps D y h) := by
  have sh := room.shape
  have hn := room.hn
  obtain ⟨a,ea,sa,ma,sc,step⟩ := prepare_run U X Y tape s room base
  obtain ⟨b,eb,sb,mb,pb,ib,wb⟩ := source_run U X Y (dropTape tape 13) a room
    (base_keep base sa) (args.move sa) step
  let τ := dropTape (dropTape tape 13) 14
  have sb' : Stable s b 159 := fun j hj => (sb _ (by omega)).trans (sa _ hj)
  have mb' := mb.trans ma
  obtain ⟨t,ht,c,ec,st,fc,vc⟩ := block_run U X Y τ b room (base_keep base sb') (args.move sb')
    (sc.move (higher sb (by decide))) (by omega) (by omega) pb ib wb (srcData room data mb')
  have st' : Stable s c 159 := fun j hj => (st _ (by omega)).trans (sb' _ hj)
  let τ' := dropTape τ t
  obtain ⟨d,ed,sd,md,pd,id,wd⟩ := gather_run U X Y τ' c room (base_keep base st') (args.move st')
    ((st _ (by decide)).trans ((sb _ (by decide)).trans step))
  have sd' : Stable s d 159 := fun j hj => (sd _ (by omega)).trans (st' _ hj)
  have sc' : Scratch n d := sc.move (fun j hj =>
    (sd _ (by omega)).trans ((st _ (by omega)).trans (sb _ (by omega))))
  have dst := room.dst (show q≤12*n by omega)
  have dst' := room.dst (show g≤12*n by omega)
  simp only [Writes,src,Layout.out] at fc
  have fd : Writes n (320*n^5) (321*n^5) s d := fun j hj sep =>
    (congrFun md j).trans ((fc _ hj (by omega)).trans (congrFun mb' j))
  obtain ⟨t',ht',z,ez,sz,fz,vz⟩ := block_run U X Y (dropTape τ' 13) d room
    (base_keep base sd') (args.move sd') sc' (by omega) (by omega) pd id wd (gapData room data fd)
  simp only [Writes,gap,Layout.out] at fz
  refine ⟨13+(14+(t+(13+t'))),time C ht ht',z,.seq ea (.seq eb (.seq ec (.seq ed ez))),
    fun j hj => (sz _ (by omega)).trans (sd' _ hj),?_,?_,vz⟩
  · exact fun j hj ne => (fz _ ne (by omega)).trans (fd _ ne (by omega))
  · intro i j hj
    have lim := room.dst (show i.val+1≤12*n by omega)
    rw [Nat.succ_mul] at lim
    exact (fz _ (.inl (by omega)) (.inl (by omega))).trans ((congrFun md _).trans (vc i j hj))

end XYSort.RAM.Restore
end

-- Solutions.PackedModel
section
namespace XYSort.RAM.Packed
open MS Signed
variable {n k : ℕ}
def rounds (n : ℕ) := width n-2

def shift (n : ℕ) := base n^(rounds n-1)

def tie (n j : ℕ) := if j<n then j*n else (j-n)+1

def form (n j : ℕ) (x : ℤ) := (x+shift n)*(base n:ℤ)^2+tie n j

def listA (f : Signed.Input n → ℤ) (i : Fin n) := form n i.val (f (false,i))

def listB (f : Signed.Input n → ℤ) (i : Fin n) := form n (n+i.val) (f (true,i))

theorem low_tie (hn : 120000000≤n) {j : ℕ} (hj : j<2*n) : tie n j<(base n)^2 := by
  have hb := base_low n
  unfold tie
  split <;> nlinarith [Nat.sub_le j n]

theorem upper (hn : 120000000≤n) {j : ℕ} (hj : j<2*n) {x : ℤ} (hx : x.natAbs≤shift n) :
    0≤form n j x ∧ form n j x < (base n:ℤ)^width n := by
  have hb := base_low n
  have h₁ : 2*shift n+1≤base n^(rounds n) := by
    have eq : base n^(rounds n)=shift n*base n := by
      rw [shift,←pow_succ,Nat.sub_add_cancel (by unfold rounds width;omega)]
    have pos : 0<shift n := by unfold shift;exact pow_pos (base_pos _) _
    rw [eq];nlinarith
  have lim : x+(shift n:ℤ)+1≤(base n:ℤ)^rounds n := by
    have h : (2:ℤ)*shift n+1≤(base n:ℤ)^rounds n := by exact_mod_cast h₁
    omega
  have mul := mul_le_mul_of_nonneg_right lim (sq_nonneg (base n:ℤ))
  have lt : (tie n j:ℤ)<(base n:ℤ)^2 := by exact_mod_cast low_tie hn hj
  have ge : (0:ℤ)≤x+shift n := by omega
  constructor
  · unfold form;positivity
  rw [show width n=rounds n+2 by unfold rounds width;omega,pow_add,form]
  rw [add_mul,one_mul] at mul
  omega

theorem model_sum (f : Signed.Input n → ℤ) (p : Cell n) :
    val (listA f) (listB f) p =
      (val (fun i => f (false,i)) (fun i => f (true,i)) p+2*shift n)*(base n:ℤ)^2+lexCode p := by
  simp [val,listA,listB,form,tie,lexCode]
  ring

theorem model_lt (hn : 120000000≤n) (f : Signed.Input n → ℤ) (p q : Cell n)
    (h : sumRank (fun i => f (false,i)) (fun i => f (true,i)) p <
      sumRank (fun i => f (false,i)) (fun i => f (true,i)) q) :
    val (listA f) (listB f) p < val (listA f) (listB f) q := by
  let A := fun i => f (false,i)
  let B := fun i => f (true,i)
  rw [model_sum,model_sum]
  rcases (sumRank_lt_iff A B p q).mp h with h | ⟨he,ht⟩
  · have scaled := mul_le_mul_of_nonneg_right (show val A B p + 1 ≤ val A B q by omega)
      (sq_nonneg (base n:ℤ))
    have hb := base_low n
    have cap : (lexCode p:ℤ) < (base n:ℤ)^2 := by
      exact_mod_cast (lexCode_bound p).trans_lt (by nlinarith : n^2<(base n)^2)
    dsimp only [A,B] at scaled
    linarith only [scaled,cap,Int.natCast_nonneg (lexCode q)]
  · dsimp only [A,B] at he
    rw [he]
    exact add_lt_add_right (Int.ofNat_lt.mpr (lexCode_lt p q ht)) _

theorem model_good (hn : 120000000≤n) (f : Signed.Input n → ℤ)
    (small : ∀ i, (f i).natAbs≤shift n) :
    (∀ j, 0≤listA f j ∧ 0≤listB f j) ∧ Function.Injective (val (listA f) (listB f)) ∧
      ∀ p, intVals (listA f) (listB f) p < 2^modelBits n := by
  have left (i : Fin n) := upper hn (j:=i.val) (by omega) (small (false,i))
  have right (i : Fin n) := upper hn (j:=n+i.val) (by omega) (small (true,i))
  refine ⟨fun i => ⟨(left i).1,(right i).1⟩,?_,?_⟩
  · intro p q he
    let A := fun i => f (false,i)
    let B := fun i => f (true,i)
    rcases lt_trichotomy (sumRank A B p) (sumRank A B q) with h|h|h
    · exact ((model_lt hn f p q h).ne he).elim
    · exact (mem_allRanks.mp (sumRank_mem A B)).1 h
    · exact ((model_lt hn f q p h).ne he.symm).elim
  intro p
  have eq : 2^modelBits n=(base n)^width n*4 := by
    rw [modelBits,if_pos hn,pow_add,base,←pow_mul,width,mul_comm (ell n)]
    norm_num
  have cast : ((base n:ℤ)^width n)=((base n^width n:ℕ):ℤ) := by push_cast;rfl
  have a := (left p.1).2
  have b := (right p.2).2
  rw [cast] at a b
  rw [eq,intVals,val,listA,listB]
  have po : 0<base n^width n := pow_pos (base_pos n) _
  omega

theorem digit_block {x : ℤ} (pos : 0≤x) (k : ℕ) :
    Carry.block (ell n) k x.toNat=digit n k x := by
  rw [Carry.block,Carry.segment,Nat.mul_comm k, pow_mul,←Int.toNat_natCast
    (x.toNat / (2^ell n)^k % 2^ell n),Int.natCast_mod,Int.natCast_ediv,Int.toNat_of_nonneg pos]
  simp [digit,base]

theorem high_digit (hn : 120000000≤n) {j : ℕ} (hj : j<2*n) {x : ℤ} (hx : x.natAbs≤shift n)
    (hk : width n≤k) : digit n k (form n j x)=0 := by
  have h := upper hn hj hx
  have le : (base n : ℤ)^width n≤(base n:ℤ)^k :=
    pow_le_pow_right₀ (by have := base_pos n; omega) hk
  rw [digit,Int.ediv_eq_zero_of_lt h.1 (h.2.trans_le le)]
  simp

theorem low_digits (hn : 120000000≤n) {j : ℕ} (hj : j<2*n) (x : ℤ) :
    digit n 0 (form n j x)=tie n j%base n ∧ digit n 1 (form n j x)=tie n j/base n := by
  have pos := base_pos n
  have e : form n j x = (tie n j:ℤ)+base n*((base n:ℤ)*(x+shift n)) := by unfold form;ring
  have lim := (Nat.div_lt_iff_lt_mul pos).mpr (show tie n j<base n*base n by
    rw [←pow_two];exact low_tie hn hj)
  constructor
  · rw [digit,e,pow_zero,Int.ediv_one,Int.add_mul_emod_self_left,←Int.natCast_mod,Int.toNat_natCast]
  · rw [digit,e,pow_one,Int.add_mul_ediv_left _ _ (by positivity),Int.add_mul_emod_self_left,
      ←Int.natCast_ediv,←Int.natCast_mod,Int.toNat_natCast,Nat.mod_eq_of_lt lim]

theorem main_digit (hn : 120000000≤n) {j : ℕ} (hj : j<2*n) (x : ℤ) (hk : k<rounds n) :
    digit n (k+2) (form n j x)=
      (digit n k x+(if k+1=rounds n then 1 else 0))%base n := by
  have pos := base_pos n
  have low : (tie n j:ℤ)<(base n:ℤ)^2 := by exact_mod_cast low_tie hn hj
  have e : form n j x = (tie n j:ℤ)+(base n:ℤ)^2*(x+shift n) := by unfold form;ring
  have div : form n j x/(base n:ℤ)^2=x+shift n := by
    rw [e,Int.add_mul_ediv_left _ _ (by positivity),Int.ediv_eq_zero_of_lt (by positivity) low,zero_add]
  rw [digit,Nat.add_comm k 2,pow_add,←Int.ediv_ediv_of_nonneg (by positivity),div]
  have step : (shift n:ℤ)=(base n:ℤ)^k*(base n:ℤ)^(rounds n-1-k) := by
    rw [←pow_add,show k+(rounds n-1-k)=rounds n-1 by omega,shift,Nat.cast_pow]
  rw [step,Int.add_mul_ediv_left _ _ (by positivity)]
  split
  next ht =>
    rw [show rounds n-1-k=0 by omega,pow_zero,←Int.toNat_natCast ((digit n k x+1)%base n),
      Int.natCast_mod,Nat.cast_add,digit_cast,Nat.cast_one,Int.emod_add_emod]
  next ht =>
    rw [show rounds n-1-k=1+(rounds n-2-k) by omega,pow_add,pow_one,Int.add_mul_emod_self_left,
      Nat.add_zero,Nat.mod_eq_of_lt (digit_lt n k x)]
    rfl

end XYSort.RAM.Packed
end

-- Solutions.PackedLayout
section
namespace XYSort.RAM.Packed
open MS Gap.OpMap
variable {n q g r k i j : ℕ} {s z : Data} {x : Fin (q+g) → ℤ}
  {u : Fin q → ℤ} {d : Fin g → ℤ}
def src (n : ℕ) := 320*n^5

def gap (n : ℕ) := 321*n^5

def vec (n : ℕ) := 322*n^5

def temp (n : ℕ) := 323*n^5

def carries (n : ℕ) := 324*n^5

def dest (n k : ℕ) := n^4+k*(3*n)

def words (n : ℕ) := 18*n

def table (n : ℕ) := WT.blocks n * (3*n)

structure Space (n r R : ℕ) : Prop where
  hn : 120000000≤n
  small : r≤16*n
  power : 2*n^12<R
  upper : n^6<R
  a : 30*n≤n^2
  b : 30*n^2≤n^3
  c : 30*n^3≤n^4
  d : 30*n^4≤n^5
  lim : 325*n^5<n^6
  len : r * width n<n^5
  fit : n^4+table n<n^5

theorem space {R : ℕ} (hn : 120000000≤n) (small : r≤16*n) (power : 2*n^12<R) :
    Space n r R := by
  have cap := Nat.pow_le_pow_right (by omega : 0<n) (by decide : 6≤12)
  obtain ⟨a,b,c,d,_⟩ := Gap.Batch.spaces (by omega : 30≤n)
  have p : 2000000000*n^2≤n^4 := by
    rw [show n^4=n^2*n^2 by ring]
    exact Nat.mul_le_mul_right _ (by nlinarith)
  refine ⟨hn,small,power,by omega,a,b,c,d,?_,?_,?_⟩
  · rw [show n^6=n*n^5 by ring];exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
  · have x := Nat.mul_le_mul_right (width n) small
    have e : 16*n*width n=1920000000*n^2 := by unfold width;ring
    omega
  · unfold table WT.blocks;nlinarith

theorem Space.top {R : ℕ} (sp : Space n r R) : n^4+width n*(3*n)+18*n<n^5 := by
  have h := sp.fit
  rw [table,WT.blocks,Nat.add_mul] at h
  unfold width;omega

theorem Space.room {R : ℕ} (sp : Space n r R) :
    120000000≤n ∧ r≤16*n ∧ 2*n^12<R ∧ n^6<R ∧
    30*n≤n^2 ∧ 30*n^2≤n^3 ∧ 30*n^3≤n^4 ∧ 30*n^4≤n^5 ∧ 325*n^5<n^6 ∧
    r*width n<n^5 ∧ n^4+width n*(3*n)+18*n<n^5 ∧ width n≤n^2 ∧
    base n<4*n ∧ 2*n≤base n ∧ rounds n+2=width n := by
  have hn := sp.hn
  exact ⟨hn,sp.small,sp.power,sp.upper,sp.a,sp.b,sp.c,sp.d,sp.lim,sp.len,sp.top,
    by unfold width;nlinarith,(WT.width hn).2.1,base_low _,by unfold rounds width;omega⟩

def address (n q i : ℕ) := if i<q then src n+i*width n else gap n+(i-q)*width n

def Readable (s : Data) (n q : ℕ) {r : ℕ} (x : Fin r → ℤ) :=
  ∀ i, ∀ k<width n, s.mem (address n q i.val+k)=digit n k (x i)

theorem Input.read (ok : Input s n u d) : Readable s n q (Fin.append u d) := by
  intro i
  refine Fin.addCases (m:=q) (n:=g) ?_ ?_ i
  · intro j k hk
    simpa [address,src] using ok.1 j k hk
  · intro j k hk
    simpa [address,gap] using ok.2 j k hk

theorem addr_bounds {R : ℕ} (sp : Space n r R) (hi : i<r) (hk : k<width n) :
    320*n^5≤address n q i+k ∧ address n q i+k<322*n^5 := by
  have top := sp.len
  have e := Nat.mul_le_mul_right (width n) hi
  rw [Nat.succ_mul] at e
  have sub := Nat.mul_le_mul_right (width n) (Nat.sub_le i q)
  unfold address src gap;split <;> omega

theorem Readable.move {R : ℕ} (ok : Readable s n q x) (sp : Space n (q+g) R)
    (same : ∀ i, 320*n^5≤ i → i<322*n^5 → z.mem i=s.mem i) : Readable z n q x := by
  intro i k hk
  obtain ⟨a,b⟩ := addr_bounds (q:=q) sp i.isLt hk
  exact (same _ a b).trans (ok i k hk)

structure Loc (n q g : ℕ) (s : Data) : Prop where
  bs : Base n s
  mod : s.reg 60=modulus n
  len : s.reg 61=q+g
  v : s.reg 62=vec n
  t : s.reg 63=temp n
  c : s.reg 64=carries n
  b : s.reg 65=bias n
  pad : s.reg 66=padding n
  last : s.reg 68=rounds n
  width : s.reg 69=Packed.width n
  src : s.reg 70=Packed.src n
  gap : s.reg 71=Packed.gap n
  out : s.reg 72=n^4
  two : s.reg 73=2*n
  three : s.reg 74=3*n
  high : s.reg 77=dest n (Packed.width n)
  words : s.reg 78=Packed.words n
  next : s.reg 79=dest n 1
  q : s.reg 160=q
  g : s.reg 162=g
  base : s.reg 170=Packed.base n

theorem Loc.move (p : Loc n q g s) (st : Stable s z 59) : Loc n q g z := by
  have bs := UF.base_eq p.bs st
  obtain ⟨_,a,b,c,d,e,f,h,i,j,k,l,m,o,p,q,r,t,u,v,w⟩ := p
  constructor
  · exact bs
  all_goals rw [st _ (by decide)];assumption

theorem Loc.keep (p : Loc n q g s) (st : Kept s z) : Loc n q g z :=
  p.move fun i hi => st i (by omega)

end XYSort.RAM.Packed
end

-- Solutions.PackedSetup
section
namespace XYSort.RAM.Packed
open MS Gap.OpMap
variable {n q g r k i j : ℕ} {s z : Data}
variable (A : Program) (X Y : Fin n → ℝ) (w : ℕ → Fin (radix A n))
set_option maxHeartbeats 1300000 in
theorem headOps_run (sp : Space n (q+g) (radix A n)) (bs : Base n s)
    (srcq : s.reg 160=q) (gaps : s.reg 162=g) (r65 : s.reg 65=bias n) :
    ∃ z, Exec A X Y w (straight headOps) s 11 z ∧ Stable s z 72 ∧ z.mem=s.mem ∧
      z.reg 60=modulus n ∧ z.reg 61=q+g ∧ z.reg 62=vec n ∧ z.reg 63=temp n ∧
      z.reg 64=carries n ∧ z.reg 70=src n ∧ z.reg 71=gap n ∧ z.reg 72=n^4 ∧
      z.reg 65=s.reg 65 ∧ z.reg 66=s.reg 66 ∧ z.reg 67=s.reg 67 := by
  obtain ⟨a,b,c,d,e,f,h,i,j,l,m,o,p,r,t⟩ := sp.room
  have v0 : n^2<radix A n := by omega
  have v1 : n^4<radix A n := by omega
  have v2 : n^5<radix A n := by omega
  have v3 : n^12<radix A n := by omega
  have v4 : 320<radix A n := by omega
  have v5 : 320*n^5<radix A n := by omega
  have v6 : 321*n^5<radix A n := by omega
  have v7 : 322*n^5<radix A n := by omega
  have v8 : 323*n^5<radix A n := by omega
  have v9 : 324*n^5<radix A n := by omega
  have v10 : q+g<radix A n := by omega
  refine ⟨_,straight_exec A X Y _ w s,?_,rfl,?_⟩
  · intro x hx; simp only [headOps,calculate,Prim.eval,Data.write,if_false,show x≠2 by omega,show x≠3 by omega,show x≠60 by omega,show x≠61 by omega,show x≠62 by omega,show x≠63 by omega,show x≠64 by omega,show x≠70 by omega,show x≠71 by omega,show x≠72 by omega]
  simp (config:={decide:=true}) only [headOps,calculate,Prim.eval,Data.write,Op.eval,if_true,if_false,
    bs.1,srcq,gaps,r65,bias,modulus,src,gap,vec,temp,carries,
    show n*n=n^2 by ring,show n^2*n^2=n^4 by ring,show n^4*n=n^5 by ring,
    show n^4*n^8=n^12 by ring,show 320*n^5+n^5=321*n^5 by omega,
    show 321*n^5+n^5=322*n^5 by omega,show 322*n^5+n^5=323*n^5 by omega,
    show 323*n^5+n^5=324*n^5 by omega,Nat.mod_eq_of_lt v0,Nat.mod_eq_of_lt v1,Nat.mod_eq_of_lt v2,Nat.mod_eq_of_lt v3,Nat.mod_eq_of_lt v4,Nat.mod_eq_of_lt v5,Nat.mod_eq_of_lt v6,Nat.mod_eq_of_lt v7,Nat.mod_eq_of_lt v8,Nat.mod_eq_of_lt v9,Nat.mod_eq_of_lt v10,and_self]

theorem tailOps_run (sp : Space n r (radix A n)) (bs : Base n s) (r72 : s.reg 72=n^4) :
    ∃ z, Exec A X Y w (straight tailOps) s 11 z ∧ z.mem=s.mem ∧
      (∀ i, i<3 ∨ 3< i ∧ i≠68 ∧ i≠69 ∧ i≠73 ∧ i≠74 ∧ i≠77 ∧ i≠78 ∧ i≠79 → z.reg i=s.reg i) ∧
      z.reg 68=rounds n ∧ z.reg 69=width n ∧ z.reg 73=2*n ∧ z.reg 74=3*n ∧
      z.reg 77=dest n (width n) ∧ z.reg 78=words n ∧ z.reg 79=dest n 1 := by
  obtain ⟨a,b,c,d,e,f,h,i,j,l,m,o,p,r,t⟩ := sp.room
  have v0 : 120000000<radix A n := by omega
  have v1 : width n<radix A n := by omega
  have v2 : 2<radix A n := by omega
  have v3 : 2*n<radix A n := by omega
  have v4 : 3*n<radix A n := by omega
  have v5 : width n*(3*n)<radix A n := by omega
  have v6 : n^4+width n*(3*n)<radix A n := by omega
  have v7 : 18<radix A n := by omega
  have v8 : 18*n<radix A n := by omega
  have v9 : n^4+3*n<radix A n := by omega
  have sub : (width n+radix A n-2)%radix A n=rounds n := by
    rw [show width n+radix A n-2=rounds n+radix A n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  refine ⟨_,straight_exec A X Y _ w s,rfl,?_,?_⟩
  · intro x hx; simp only [tailOps,calculate,Prim.eval,Data.write,if_false,show x≠3 by omega,show x≠68 by omega,show x≠69 by omega,show x≠73 by omega,show x≠74 by omega,show x≠77 by omega,show x≠78 by omega,show x≠79 by omega]
  simp (config:={decide:=true}) only [tailOps,calculate,Prim.eval,Data.write,Op.eval,if_true,if_false,
    bs.1,r72,dest,words,one_mul,sub,show 120000000*n=width n by rfl,
    show n+n=2*n by omega,show 2*n+n=3*n by omega,Nat.mod_eq_of_lt v0,Nat.mod_eq_of_lt v1,Nat.mod_eq_of_lt v2,Nat.mod_eq_of_lt v3,Nat.mod_eq_of_lt v4,Nat.mod_eq_of_lt v5,Nat.mod_eq_of_lt v6,Nat.mod_eq_of_lt v7,Nat.mod_eq_of_lt v8,Nat.mod_eq_of_lt v9,and_self]

theorem setup_run (sp : Space n (q+g) (radix A n)) (bs : Base n s)
    (srcq : s.reg 160=q) (gaps : s.reg 162=g) (r170 : s.reg 170=base n) :
    ∃ z, Exec A X Y w setup s 29 z ∧ Stable s z 79 ∧ z.mem=s.mem ∧
      Loc n q g z ∧ z.reg 67=1 := by
  let a := s.write (radix A n) 73 (s.reg 170+s.reg 9)
  have sa : Stable s a 73 := by intro i hi;simp only [a,Data.write,if_neg (show i≠73 by omega)]
  have a73 : a.reg 73=base n := by
    obtain ⟨a₁,b,c,d,e,f,h,i,j,l,m,o,p,r,t⟩ := sp.room
    simp [a,Data.write,r170,bs.2.2,Nat.mod_eq_of_lt (by omega : base n<radix A n)]
  obtain ⟨u,eu,su,mu,u65,u66,u67⟩ := biasOps_run A X Y (dropTape w 1) sp.hn sp.power
    (UF.base_eq bs sa) a73
  have st : Stable s u 73 := fun i hi => (su _ (by omega)).trans (sa i hi)
  obtain ⟨y,ey,sy,my,y60,y61,y62,y63,y64,y70,y71,y72,y65,y66,y67⟩ :=
    headOps_run A X Y (dropTape (dropTape w 1) 6) sp (UF.base_eq bs st)
      ((st 160 (by decide)).trans srcq) ((st 162 (by decide)).trans gaps) u65
  obtain ⟨z,ez,mz,sz,z68,z69,z73,z74,z77,z78,z79⟩ := tailOps_run A X Y
    (dropTape (dropTape (dropTape w 1) 6) 11) sp (UF.base_eq (UF.base_eq bs st) sy) y72
  have keep : Stable s z 79 := fun i hi =>
    (sz i (by omega)).trans ((sy i (by omega)).trans (st i (by omega)))
  refine ⟨z,.seq (.prim (.bin 73 .add 170 9)) (.seq eu (.seq ey ez)),keep,mz.trans (my.trans mu),
    ⟨UF.base_eq bs keep,?_,?_,?_,?_,?_,?_,?_,z68,z69,?_,?_,?_,z73,z74,z77,z78,z79,
      (keep 160 (by decide)).trans srcq,(keep 162 (by decide)).trans gaps,
      (keep 170 (by decide)).trans r170⟩,(sz _ (by decide)).trans (y67.trans u67)⟩
  all_goals rw [sz _ (by decide)];first | assumption | exact y65.trans u65 | exact y66.trans u66

end XYSort.RAM.Packed
end

-- Solutions.PackedTie
section
namespace XYSort.RAM.Packed
open MS Gap.OpMap
variable {n q g k i j : ℕ} {s z : Data}
variable (A : Program) (X Y : Fin n → ℝ) (w : ℕ → Fin (radix A n))
theorem tieOp_run (sp : Space n (q+g) (radix A n)) (loc : Loc n q g s)
    (hi : i<2*n) (idx : s.reg 18=1+i) :
    ∃ t≤4, ∃ z, Exec A X Y w tieOp s t z ∧ Stable s z 3 ∧ z.mem=s.mem ∧
      z.reg 2=i ∧ z.reg 3=tie n i := by
  obtain ⟨a,b,c,d,e,f,h,j,l,m,o,p,r,t,u⟩ := sp.room
  have sub : (1+i+radix A n-1)%radix A n=i := by
    rw [show 1+i+radix A n-1=i+radix A n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  by_cases lt : i<n
  · have fit : i*n<radix A n := (Nat.mul_lt_mul_of_pos_right lt (by omega : 0<n)).trans
      (by rw [←pow_two];omega)
    refine ⟨3,by decide,_,.ifTrue (by rw [idx,loc.bs.1];omega)
      (straight_exec A X Y [.bin 2 .sub 18 1,.bin 3 .mul 2 0] _ s),?_,rfl,?_⟩
    · intro j hj;simp only [calculate,Prim.eval,Data.write,if_false,show j≠2 by omega,show j≠3 by omega]
    simp [calculate,Prim.eval,Data.write,Op.eval,loc.bs.1,loc.bs.2.1,idx,sub,tie,lt,Nat.mod_eq_of_lt fit]
  have sub' : (1+i+radix A n-n)%radix A n=i-n+1 := by
    rw [show 1+i+radix A n-n=i-n+1+radix A n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  refine ⟨4,by decide,_,.ifFalse (by rw [idx,loc.bs.1];omega)
    (straight_exec A X Y [.bin 2 .sub 18 1,.bin 3 .sub 18 0] _ s),?_,rfl,?_⟩
  · intro j hj;simp only [calculate,Prim.eval,Data.write,if_false,show j≠2 by omega,show j≠3 by omega]
  simp [calculate,Prim.eval,Data.write,Op.eval,loc.bs.1,loc.bs.2.1,idx,sub,sub',tie,lt]

set_option maxHeartbeats 1500000 in
theorem tieSave_run (sp : Space n (q+g) (radix A n)) (loc : Loc n q g s)
    (hi : i<2*n) (r2 : s.reg 2=i) (r3 : s.reg 3=tie n i) :
    ∃ z, Exec A X Y w (straight tieSave) s 8 z ∧ Stable s z 6 ∧
      ∀ j, z.mem j=if j=carries n+i then bias n else if j=n^4+3*n+i then tie n i/base n
        else if j=n^4+i then tie n i%base n else s.mem j := by
  obtain ⟨a,b,c,d,e,f,h,j,l,m,o,p,r,t,u⟩ := sp.room
  have v₁ : n^4+i<radix A n := by omega
  have v₂ : n^4+3*n+i<radix A n := by omega
  have v₃ : carries n+i<radix A n := by unfold carries;omega
  have v₄ : tie n i%base n<radix A n := (Nat.mod_lt _ (base_pos _)).trans (by omega)
  have v₅ : tie n i/base n<radix A n :=
    ((Nat.div_lt_iff_lt_mul (base_pos _)).mpr (by rw [←pow_two];exact low_tie sp.hn hi)).trans (by omega)
  refine ⟨_,straight_exec A X Y _ w s,?_,?_⟩
  · intro j hj;simp only [tieSave,calculate,Prim.eval,Data.write,Data.store,
      show j≠4 by omega,show j≠5 by omega,show j≠6 by omega,if_false]
  intro j
  simp (config:={decide:=true}) only [tieSave,calculate,Prim.eval,Data.write,Data.store,Op.eval,
    if_true,if_false,loc.out,loc.next,loc.c,loc.b,loc.base,r2,r3,dest,one_mul,
    Nat.mod_eq_of_lt v₁,Nat.mod_eq_of_lt v₂,Nat.mod_eq_of_lt v₃,Nat.mod_eq_of_lt v₄,
    Nat.mod_eq_of_lt v₅]

def Tied (s : Data) (n : ℕ) :=
  (∀ i < 2*n, s.mem (n^4+i)=tie n i%base n ∧ s.mem (n^4+3*n+i)=tie n i/base n) ∧
    ∀ i < words n, s.mem (dest n (width n)+i)=0

def Changed (s z : Data) (n : ℕ) :=
  ∀ i, (i<n^4 ∨ n^5≤ i) → (i<carries n ∨ carries n+2*n≤ i) → z.mem i=s.mem i

set_option maxHeartbeats 1700000 in
theorem first_run (sp : Space n (q+g) (radix A n)) (loc : Loc n q g s) :
    ∃ t≤30*n+3, ∃ z, Exec A X Y w first s t z ∧ Kept s z ∧
      (∀ j, (j<n^4 ∨ n^4+5*n≤j) → (j<carries n ∨ carries n+2*n≤j) → z.mem j=s.mem j) ∧
      (∀ i<2*n, z.mem (n^4+i)=tie n i%base n ∧ z.mem (n^4+3*n+i)=tie n i/base n) ∧
      ∀ i<2*n, z.mem (carries n+i)=bias n := by
  obtain ⟨a,b,c,d,e,f,h,j,l,m,o,p,r,t,u⟩ := sp.room
  have high : n^4+5*n<carries n := by unfold carries;omega
  let inv (i : ℕ) (mem : ℕ → ℕ) :=
    (∀ j, (j<n^4 ∨ n^4+5*n≤j) → (j<carries n ∨ carries n+2*n≤j) → mem j=s.mem j) ∧
      (∀ j < i, mem (n^4+j)=tie n j%base n ∧ mem (n^4+3*n+j)=tie n j/base n) ∧
      ∀ j < i, mem (carries n+j)=bias n
  have init : inv 0 s.mem := ⟨fun _ _ _ => rfl,fun _ hi => by omega,fun _ hi => by omega⟩
  have body (i : ℕ) (hi : i<2*n) (v : Data) (tape : ℕ → Fin (radix A n))
      (sv : Kept s v) (idx : v.reg 18=1+i) (iv : inv i v.mem) :
      ∃ t ≤ 12, ∃ z, Exec A X Y tape (.seq tieOp (straight tieSave)) v t z ∧
        Stable v z 15 ∧ inv (i+1) z.mem := by
    obtain ⟨t,ht,x,ex,sx,mx,x2,x3⟩ := tieOp_run A X Y tape sp (loc.keep sv) hi idx
    obtain ⟨z,ez,sz,mz⟩ := tieSave_run A X Y (dropTape tape t) sp
      ((loc.keep sv).move (fun j hj => sx j (by omega))) hi x2 x3
    obtain ⟨rest,ties,carr⟩ := iv
    refine ⟨t+8,by omega,z,.seq ex ez,fun j hj => (sz j (by omega)).trans (sx j (by omega)),?_,?_,?_⟩
    · intro j hj hc
      rw [mz,mx,rest _ hj hc];split_ifs <;> omega
    · intro j hj
      by_cases eq : j=i
      · subst j
        rw [mz,mz];split_ifs <;> omega
      obtain ⟨h₁,h₂⟩ := ties j (by omega)
      rw [mz,mz,mx,h₁,h₂];split_ifs <;> omega
    · intro j hj
      by_cases eq : j=i
      · subst j;rw [mz,if_pos rfl]
      rw [mz,mx,carr j (by omega)];split_ifs <;> omega
  obtain ⟨t,ht,z,ez,sz,res⟩ := loopOver_run A X Y w 12 (by decide) loc.bs (by omega) loc.two inv init body
  exact ⟨t,by omega,z,ez,sz,res⟩

theorem prepare_run (sp : Space n (q+g) (radix A n)) (loc : Loc n q g s) :
    ∃ t≤140*n+6, ∃ z, Exec A X Y w prepare s t z ∧ Kept s z ∧ Changed s z n ∧
      Tied z n ∧ ∀ i<2*n, z.mem (carries n+i)=bias n := by
  obtain ⟨a,b,c,d,e,f,h,j,l,m,o,p,r,t,u⟩ := sp.room
  have act (i : ℕ) (hi : i<words n) (x : Data) (tape : ℕ → Fin (radix A n))
      (sx : Kept s x) (idx : x.reg 18=1+i) (_ : Frame s x (dest n (width n)) i) :
      ∃ t≤3, ∃ z, Exec A X Y tape (straight [.bin 2 .sub 18 1,.bin 2 .add 77 2,.store 2 9]) x t z ∧
        Stable x z 15 ∧ Updated x z (dest n (width n)+i) 0 := by
    unfold words at hi
    have sub : (1+i+radix A n-1)%radix A n=i := by
      rw [show 1+i+radix A n-1=i+radix A n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    have fit : dest n (width n)+i<radix A n := by unfold dest;omega
    have lx := loc.keep sx
    refine ⟨3,le_rfl,_,straight_exec A X Y _ tape x,?_,?_,?_⟩
    · intro j hj;simp only [calculate,Prim.eval,Data.write,Data.store,show j≠2 by omega,if_false]
    · simp [calculate,Prim.eval,Data.write,Data.store,Op.eval,lx.high,lx.bs.2.1,lx.bs.2.2,idx,sub,Nat.mod_eq_of_lt fit]
    · intro j hj
      simp [calculate,Prim.eval,Data.write,Data.store,Op.eval,lx.high,lx.bs.2.1,idx,sub,Nat.mod_eq_of_lt fit,hj]
  obtain ⟨t,ht,x,ex,sx,mx,zero⟩ := writeAll A X Y w 3 (by decide) loc.bs
    (by unfold words;omega) loc.words (fun _ => 0) act
  obtain ⟨k,hk,z,ez,sz,mz,ties,car⟩ := first_run A X Y (dropTape w t) sp (loc.keep sx)
  refine ⟨t+k,by unfold words at ht;omega,z,.seq ex ez,fun i hi => (sz i hi).trans (sx i hi),?_,⟨ties,?_⟩,car⟩
  · intro i hi hc;rw [mz _ (by omega) hc,mx _ (by unfold dest words;omega)]
  · intro i hi
    have start : 5*n≤width n*(3*n) := by unfold width;nlinarith
    rw [mz _ (by unfold dest;omega) (by unfold dest carries;unfold words at hi;omega),zero _ hi]

end XYSort.RAM.Packed
end

-- Solutions.PackedSave
section
namespace XYSort.RAM.Packed
open MS Gap.OpMap
variable {n q g k i j : ℕ} {s z : Data} {x f : Fin (q+g) → ℤ}
theorem dest_lt {R r : ℕ} (sp : Space n r R) (hk : k < rounds n) :
    n^4+5*n≤dest n (k+2) ∧ dest n (k+2)+2*n≤dest n (width n) ∧ dest n (width n)<n^5 := by
  have low := Nat.mul_le_mul_right (3*n) (show 2≤k+2 by omega)
  have hi := Nat.mul_le_mul_right (3*n) (show k+2+1≤width n by unfold rounds at hk;omega)
  rw [Nat.succ_mul] at hi
  have := sp.top
  unfold dest;omega

variable (A : Program) (X Y : Fin n → ℝ) (w : ℕ → Fin (radix A n))
set_option maxHeartbeats 2300000 in
theorem putOps_run [NeZero (modulus n)] (sp : Space n (q+g) (radix A n)) (loc : Loc n q g s)
    (hi : i<2*n) (hk : k<rounds n) (idx : s.reg 18=1+i) (r67 : s.reg 67=1+k)
    (hf : ∀ j, (f j).natAbs≤n^4)
    (old : s.mem (carries n+i)=carryWord n k x f)
    (val : s.mem (temp n+i)=(UF.dotMod (digits n k x) f).val) :
    ∃ z, Exec A X Y w (straight putOps) s 19 z ∧ Stable s z 6 ∧
      ∀ j, z.mem j=if j=dest n (k+2)+i then digit n (k+2) (form n i (value x f))
        else if j=carries n+i then carryWord n (k+1) x f else s.mem j := by
  obtain ⟨a,b,c,d,e,h,l,m,o,p,r,t,u,v,z⟩ := sp.room
  obtain ⟨start,ending,high⟩ := dest_lt sp hk
  let y := (UF.dotMod (digits n k x) f).val
  let carry := carryWord n k x f
  have incl : y<modulus n := ZMod.val_lt _
  have ca : carry≤2*bias n := carry_le a b hf
  have cost := sum_le a incl ca
  have ident : s.mem (temp n+i)=y := val
  have co : s.mem (carries n+i)=carry := old
  have cr : modulus n=n^12 := rfl
  have sub : (1+i+radix A n-1)%radix A n=i := by
    rw [show 1+i+radix A n-1=i+radix A n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  have v1 : temp n+i<radix A n := by unfold temp;omega
  have v2 : carries n+i<radix A n := by unfold carries;omega
  have v3 : y<radix A n := by omega
  have v4 : carry<radix A n := by omega
  have v5 : y+carry<radix A n := by omega
  have v6 : y+carry+padding n<radix A n := by omega
  let total := combined n y carry
  let bit := if k+1=rounds n then 1 else 0
  have v7 : total<radix A n := (Nat.mod_lt _ (NeZero.pos (modulus n))).trans (by omega)
  have v8 : total/base n<radix A n := (Nat.div_le_self _ _).trans_lt v7
  have v9 := Nat.mod_lt total (base_pos n)
  have mb : bit≤1 := by unfold bit;split <;> omega
  have v10 : total%base n<radix A n := by omega
  have v11 : bit<radix A n := by omega
  have v12 : total%base n+bit<radix A n := by omega
  have v13 : (total%base n+bit)%base n<radix A n := (Nat.mod_le _ _).trans_lt v12
  have v14 : k+2<radix A n := by omega
  have v15 : (k+2)*(3*n)<radix A n := by unfold dest at ending high;omega
  have v16 : dest n (k+2)<radix A n := by omega
  have v17 : dest n (k+2)+i<radix A n := by omega
  have bit' : (1+k)/rounds n=bit := by
    unfold bit
    split
    next h => rw [show 1+k=rounds n by omega,Nat.div_self (by omega)]
    next h => exact Nat.div_eq_of_lt (by omega)
  have ans : total%base n=digit n k (value x f) ∧ total/base n=carryWord n (k+1) x f :=
    carry_step a b hf
  have ht : (y+carry+padding n)%modulus n=total := rfl
  have hd : n^4+(k+2)*(3*n)=dest n (k+2) := rfl
  have saved : (total%base n+bit)%base n=digit n (k+2) (form n i (value x f)) := by
    rw [main_digit a hi _ hk,ans.1]
  refine ⟨_,straight_exec A X Y _ w s,?_,?_⟩
  · intro j hj;simp only [putOps,calculate,Prim.eval,Data.write,Data.store,if_false,
      show j≠2 by omega,show j≠3 by omega,show j≠4 by omega,show j≠5 by omega,show j≠6 by omega]
  intro j
  simp (config:={decide:=true}) only [putOps,calculate,Prim.eval,Data.write,Data.store,Op.eval,
    if_true,if_false,idx,r67,loc.bs.2.1,sub,loc.t,loc.c,loc.pad,loc.mod,loc.base,loc.last,
    loc.out,loc.three,ident,co,ht,bit',show 1+k+1=k+2 by omega,hd,
    Nat.mod_eq_of_lt v1,Nat.mod_eq_of_lt v2,Nat.mod_eq_of_lt v3,Nat.mod_eq_of_lt v4,
    Nat.mod_eq_of_lt v5,Nat.mod_eq_of_lt v6,Nat.mod_eq_of_lt v7,Nat.mod_eq_of_lt v8,
    Nat.mod_eq_of_lt v10,Nat.mod_eq_of_lt v11,Nat.mod_eq_of_lt v12,Nat.mod_eq_of_lt v13,
    Nat.mod_eq_of_lt v14,Nat.mod_eq_of_lt v15,Nat.mod_eq_of_lt v16,Nat.mod_eq_of_lt v17]
  all_goals rw [ans.2,saved]

end XYSort.RAM.Packed
end

-- Solutions.PackedRound
section
namespace XYSort.RAM.Packed
open MS Gap.OpMap
variable {n q g k i j : ℕ} {s z : Data} {x : Fin (q+g) → ℤ}
  {F : Signed.Input n → Fin (q+g) → ℤ}
def Carry (s : Data) (n k : ℕ) {r : ℕ} (x : Fin r → ℤ)
    (F : Signed.Input n → Fin r → ℤ) :=
  ∀ i, s.mem (carries n+PJ.idx i)=carryWord n k x (F i)

def Saved (s : Data) (n k : ℕ) (f : Signed.Input n → ℤ) :=
  ∀ i, s.mem (dest n (k+2)+PJ.idx i)=digit n (k+2) (form n (PJ.idx i) (f i))

def Interior (s : Data) (n k : ℕ) (f : Signed.Input n → ℤ) :=
  Tied s n ∧ ∀ j < k, Saved s n j f

theorem idx_inj : Function.Injective (PJ.idx (n:=n)) := by
  rintro ⟨b,i⟩ ⟨c,j⟩ h
  cases b <;> cases c <;> simp [PJ.idx] at h ⊢ <;> omega

def result {r : ℕ} (x : Fin r → ℤ) (F : Signed.Input n → Fin r → ℤ) (i : Signed.Input n) :=
  value x (F i)

def Write (n k : ℕ) (s z : Data) :=
  ∀ i, (i<dest n (k+2) ∨ dest n (k+2)+2*n≤ i) →
    (i<carries n ∨ carries n+2*n≤ i) → z.mem i=s.mem i

theorem after_write {R : ℕ} (sp : Space n (q+g) R) (hk : k<rounds n) (wr : Write n k s z)
    (prev : Interior s n k (result x F)) (next : Saved z n k (result x F)) :
    Interior z n (k+1) (result x F) := by
  obtain ⟨a,a₁,a₂,a₃,a₄,a₅,a₆,a₇,a₈,a₉,a₁₀,_⟩ := sp.room
  obtain ⟨lo,hi,top⟩ := dest_lt sp hk
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i h
    rw [wr _ (by omega) (by unfold carries;omega),wr _ (by omega) (by unfold carries;omega)]
    exact prev.1.1 i h
  · intro i h
    rw [wr _ (by omega) (by unfold carries dest;unfold words at h;omega)]
    exact prev.1.2 i h
  · intro j hj
    by_cases eq : j=k
    · subst j;exact next
    have bound := Nat.mul_le_mul_right (3*n) (show j+2+1≤k+2 by omega)
    rw [Nat.succ_mul] at bound
    intro i
    have := idx_bound i
    unfold dest at hi top
    rw [wr _ (by unfold dest;omega) (by unfold dest carries;omega)]
    exact prev.2 j (by omega) i

variable (A : Program) (X Y : Fin n → ℝ) (w : ℕ → Fin (radix A n))
set_option maxHeartbeats 2200000 in
theorem saveRound_run [NeZero (modulus n)] (sp : Space n (q+g) (radix A n))
    (loc : Loc n q g s) (hk : k<rounds n) (r67 : s.reg 67=1+k)
    (hf : ∀ i j, (F i j).natAbs≤n^4) (old : Carry s n k x F)
    (val : PJ.Values s (temp n) F (digits n k x)) :
    ∃ t≤44*n+3, ∃ z, Exec A X Y w saveRound s t z ∧ Kept s z ∧
      Write n k s z ∧ Saved z n k (result x F) ∧ Carry z n (k+1) x F := by
  obtain ⟨a,a₁,a₂,a₃,a₄,a₅,a₆,a₇,a₈,a₉,_⟩ := sp.room
  obtain ⟨lo,hi,top⟩ := dest_lt sp hk
  let inv (j : ℕ) (m : ℕ → ℕ) :=
    (∀ i, (i<dest n (k+2) ∨ dest n (k+2)+j≤ i) →
      (i<carries n ∨ carries n+j≤ i) → m i=s.mem i) ∧
    ∀ i, PJ.idx i<j →
      m (dest n (k+2)+PJ.idx i)=digit n (k+2) (form n (PJ.idx i) (result x F i)) ∧
      m (carries n+PJ.idx i)=carryWord n (k+1) x (F i)
  have init : inv 0 s.mem := ⟨fun _ _ _ => rfl,fun _ h => by omega⟩
  have body (j : ℕ) (hj : j<2*n) (v : Data) (tape : ℕ → Fin (radix A n))
      (sv : Kept s v) (idx : v.reg 18=1+j) (iv : inv j v.mem) :
      ∃ t ≤ 19, ∃ z, Exec A X Y tape (straight putOps) v t z ∧ Stable v z 15 ∧ inv (j+1) z.mem := by
    obtain ⟨i,rfl⟩ := cover_idx hj
    obtain ⟨rest,prev⟩ := iv
    have before := (rest (carries n+PJ.idx i) (by unfold carries;omega) (by omega)).trans (old i)
    have word := (rest (temp n+PJ.idx i) (by unfold temp;omega) (by unfold temp carries;omega)).trans (val i)
    obtain ⟨z,ez,sz,mz⟩ := putOps_run A X Y tape sp (loc.keep sv) hj hk idx
      ((sv 67 (by decide)).trans r67) (hf i) before word
    refine ⟨19,le_rfl,z,ez,fun l hl => sz l (by omega),?_,?_⟩
    · intro j hj hc;rw [mz,rest _ (by omega) (by omega)];split_ifs <;> omega
    intro y hy
    by_cases eq : PJ.idx y=PJ.idx i
    · have eq' := idx_inj eq
      subst y
      rw [mz,mz,if_pos rfl,if_neg (by unfold carries;omega),if_pos rfl]
      exact ⟨rfl,rfl⟩
    obtain ⟨h₁,h₂⟩ := prev y (by omega)
    rw [mz,mz,h₁,h₂]
    unfold carries
    split_ifs <;> omega
  obtain ⟨t,ht,z,ez,sz,rest,post⟩ := loopOver_run A X Y w 19 (by decide) loc.bs (by omega)
    loc.two inv init body
  exact ⟨t,by omega,z,ez,sz,rest,fun i => (post i (idx_bound _)).1,
    fun i => (post i (idx_bound _)).2⟩

end XYSort.RAM.Packed
end

-- Solutions.PackedVector
section
namespace XYSort.RAM.Packed
open MS Gap.OpMap
variable {n q g k i j : ℕ} {s z : Data} {x : Fin (q+g) → ℤ}
variable (A : Program) (X Y : Fin n → ℝ) (w : ℕ → Fin (radix A n))
theorem chooseAddr_run (sp : Space n (q+g) (radix A n)) (loc : Loc n q g s)
    (hi : i<q+g) (idx : s.reg 18=1+i) :
    ∃ t≤6, ∃ z, Exec A X Y w chooseAddr s t z ∧ Stable s z 3 ∧ z.mem=s.mem ∧
      z.reg 2=i ∧ z.reg 3=address n q i := by
  obtain ⟨a,b,c,d,e,f,h,j,l,m,o,p,r,t,u⟩ := sp.room
  have bound := (Nat.mul_le_mul_right (width n) hi.le).trans_lt m
  have bound' := (Nat.mul_le_mul_right (width n) (Nat.sub_le i q)).trans_lt bound
  have sub : (1+i+radix A n-1)%radix A n=i := by
    rw [show 1+i+radix A n-1=i+radix A n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  have v1 : i*width n<radix A n := by omega
  have v2 : src n+i*width n<radix A n := by unfold src;omega
  have v3 : (i-q)*width n<radix A n := by omega
  have v4 : gap n+(i-q)*width n<radix A n := by unfold gap;omega
  by_cases lt : i<q
  · refine ⟨4,by decide,_,.ifTrue (by rw [idx,loc.q];omega)
      (straight_exec A X Y [.bin 2 .sub 18 1,.bin 3 .mul 2 69,.bin 3 .add 70 3] _ s),?_,rfl,?_⟩
    · intro j hj;simp only [calculate,Prim.eval,Data.write,if_false,show j≠2 by omega,show j≠3 by omega]
    simp [calculate,Prim.eval,Data.write,Op.eval,loc.width,loc.src,loc.bs.2.1,idx,sub,address,lt,
      Nat.mod_eq_of_lt v1,Nat.mod_eq_of_lt v2]
  have sub' : (i+radix A n-q)%radix A n=i-q := by
    rw [show i+radix A n-q=i-q+radix A n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  refine ⟨6,by decide,_,.ifFalse (by rw [idx,loc.q];omega)
    (straight_exec A X Y [.bin 2 .sub 18 1,.bin 3 .sub 2 160,.bin 3 .mul 3 69,.bin 3 .add 71 3] _ s),?_,rfl,?_⟩
  · intro j hj;simp only [calculate,Prim.eval,Data.write,if_false,show j≠2 by omega,show j≠3 by omega]
  simp [calculate,Prim.eval,Data.write,Op.eval,loc.width,loc.gap,loc.bs.2.1,loc.q,idx,sub,address,lt,
    sub',Nat.mod_eq_of_lt v3,Nat.mod_eq_of_lt v4]

theorem loadDigit_run (sp : Space n (q+g) (radix A n)) (loc : Loc n q g s)
    (hi : i<q+g) (hk : k<width n) (r67 : s.reg 67=1+k)
    (r2 : s.reg 2=i) (r3 : s.reg 3=address n q i)
    (cap : s.mem (address n q i+k)<radix A n) :
    ∃ z, Exec A X Y w (straight loadDigit) s 5 z ∧ Stable s z 4 ∧
      Updated s z (vec n+i) (s.mem (address n q i+k)) := by
  obtain ⟨a,b,c,d,e,f,h,j,l,m,o,p,r,t,u⟩ := sp.room
  have sub : (1+k+radix A n-1)%radix A n=k := by
    rw [show 1+k+radix A n-1=k+radix A n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  have v₁ : address n q i+k<radix A n := (addr_bounds sp hi hk).2.trans (by omega)
  have v₂ : vec n+i<radix A n := by unfold vec;omega
  refine ⟨_,straight_exec A X Y _ w s,?_,?_,?_⟩
  · intro j hj;simp only [loadDigit,calculate,Prim.eval,Data.write,Data.store,
      show j≠2 by omega,show j≠3 by omega,show j≠4 by omega,if_false]
  · simp [loadDigit,calculate,Prim.eval,Data.write,Data.store,Op.eval,loc.bs.2.1,loc.v,r67,r2,r3,
      sub,Nat.mod_eq_of_lt v₁,Nat.mod_eq_of_lt v₂,Nat.mod_eq_of_lt cap]
  · intro j hj
    simp [loadDigit,calculate,Prim.eval,Data.write,Data.store,Op.eval,loc.v,r2,Nat.mod_eq_of_lt v₂,hj]

theorem getVector_run [NeZero (modulus n)] (sp : Space n (q+g) (radix A n))
    (loc : Loc n q g s) (hk : k<rounds n) (r67 : s.reg 67=1+k)
    (ok : Readable s n q x) :
    ∃ t ≤ 14*(q+g)+3, ∃ z, Exec A X Y w getVector s t z ∧
      Kept s z ∧ Frame s z (vec n) (q+g) ∧ PJ.Vector z (vec n) (digits n k x) := by
  obtain ⟨a,b,c,d,e,f,h,j,l,m,o,p,r,t,u⟩ := sp.room
  have lt : k<width n := by omega
  let vals := fun i => s.mem (address n q i+k)
  have act (i : ℕ) (hi : i<q+g) (v : Data) (tape : ℕ → Fin (radix A n))
      (sv : Kept s v) (idx : v.reg 18=1+i) (mv : Frame s v (vec n) i) :
      ∃ t≤11, ∃ z, Exec A X Y tape (.seq chooseAddr (straight loadDigit)) v t z ∧
        Stable v z 15 ∧ Updated v z (vec n+i) (vals i) := by
    obtain ⟨t,ht,y,ey,sy,my,y2,y3⟩ := chooseAddr_run A X Y tape sp (loc.keep sv) hi idx
    have eq : y.mem (address n q i+k)=vals i :=
      (congrFun my _).trans (mv _ (Or.inl (addr_bounds sp hi lt).2))
    have fit : vals i<radix A n :=
      (ok ⟨i,hi⟩ k lt).trans_lt ((digit_lt _ _ _).trans (by omega))
    obtain ⟨z,ez,sz,mz⟩ := loadDigit_run A X Y (dropTape tape t) sp
      ((loc.keep sv).move (fun j hj => sy j (by omega))) hi lt
      ((sy 67 (by decide)).trans ((sv 67 (by decide)).trans r67)) y2 y3 (eq.trans_lt fit)
    exact ⟨t+5,by omega,z,.seq ey ez,fun j hj => (sz j (by omega)).trans (sy j (by omega)),
      mz.cell.trans eq,fun j hj => (mz.rest j hj).trans (congrFun my _)⟩
  obtain ⟨t,ht,z,ez,sz,mz,res⟩ := writeAll A X Y w 11 (by decide) loc.bs (by omega) loc.len vals act
  refine ⟨t,ht,z,ez,sz,mz,?_⟩
  intro i
  have lim := Nat.pow_le_pow_right (by omega : 0<n) (by decide : 2≤12)
  have fit : digit n k (x i)<modulus n := (digit_lt _ _ _).trans (by unfold modulus;omega)
  rw [res _ i.isLt,digits,ZMod.val_natCast,Nat.mod_eq_of_lt fit];exact ok i k lt

end XYSort.RAM.Packed
end

-- Solutions.PackedPass
section
namespace XYSort.RAM.Packed
open MS Gap.OpMap Gap Signed
variable {n q g k M : ℕ} {s z : Data} {x : Fin (q+g) → ℤ}
  {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
  {G : Vertex n → Fin (q+g) → ℤ}
def Protected (n : ℕ) (s z : Data) :=
  ∀ i, (i<n^4 ∨ n^5≤ i) → (i<100*n^5 ∨ 102*n^5≤ i) →
    (i<322*n^5 ∨ 325*n^5≤ i) → z.mem i=s.mem i

theorem Protected.trans {u : Data} (a : Protected n s u) (b : Protected n u z) :
    Protected n s z := fun i hi hj hk => (b i hi hj hk).trans (a i hi hj hk)

structure Stage (s : Data) (tag : Fin M → Fin (matchingCount n)) (P Q : Fin M → IndexPair n)
    (G : Vertex n → Fin (q+g) → ℤ) (q' : ℕ) (x : Fin (q+g) → ℤ) (k : ℕ) : Prop where
  code : Dual.Compiled s tag P Q G
  read : Readable s n q' x
  prev : Interior s n k (result x (output G))
  carry : Carry s n k x (output G)

theorem Interior.move {R : ℕ} {f : Signed.Input n → ℤ} (sp : Space n (q+g) R)
    (hk : k<rounds n) (old : Interior s n k f)
    (mem : ∀ i, n^4≤ i → i<n^5 → z.mem i=s.mem i) : Interior z n k f := by
  obtain ⟨a,b,c,d,e,h,j,l,m,o,p,t,u,v,w⟩ := sp.room
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i hi
    rw [mem _ (by omega) (by omega),mem _ (by omega) (by omega)];exact old.1.1 i hi
  · intro i hi
    rw [mem _ (by unfold dest;omega) (by unfold dest;unfold words at hi;omega)]
    exact old.1.2 i hi
  · intro i hi y
    obtain ⟨a',b',c'⟩ := dest_lt sp (hi.trans hk)
    have := idx_bound y
    rw [mem _ (by omega) (by omega)]
    exact old.2 i hi y

theorem Loc.write67 {R i : ℕ} (a : Loc n q g s) : Loc n q g (s.write R 67 i) :=
  ⟨⟨a.bs.1,a.bs.2.1,a.bs.2.2⟩,a.mod,a.len,a.v,a.t,a.c,a.b,a.pad,a.last,
    a.width,a.src,a.gap,a.out,a.two,a.three,a.high,a.words,a.next,a.q,a.g,a.base⟩

variable (A : Program) (X Y : Fin n → ℝ) (w : ℕ → Fin (radix A n))
set_option maxHeartbeats 2600000 in
theorem round_run (sp : Space n (q+g) (radix A n)) (loc : Loc n q g s)
    (hk : k<rounds n) (r67 : s.reg 67=1+k)
    (hf : ∀ i j, (output G i j).natAbs≤n^4) (old : Stage s tag P Q G q x k) :
    ∃ t≤40000*n, ∃ z, Exec A X Y w roundCmd s t z ∧ Stable s z 59 ∧
      Protected n s z ∧ Stage z tag P Q G q x (k+1) := by
  obtain ⟨a,b,c,d,e,h,j,l,m,o,p,t,u,v,r⟩ := sp.room
  let : NeZero (modulus n) := ⟨by unfold modulus;positivity⟩
  obtain ⟨t,ht,y,ey,sy,my,vector⟩ := getVector_run A X Y w sp loc hk r67 old.read
  have ly := loc.keep sy
  have cy := old.code.move (z:=y) (by omega) (fun _ _ _ => my _ (by unfold vec;omega))
  obtain ⟨f,hf',v,ev,sv,cv,mv,values⟩ := Dual.forward_run A X Y tag P Q G
    (by omega) (by omega) sp.upper (modulus n) sp.power (digits n k x) (vec n) (temp n)
    (dropTape w t) y ly.bs cy (by unfold vec;omega) (by unfold vec;omega)
    (by unfold temp;omega) (by unfold temp;omega) ly.mod ly.len ly.v ly.t vector
  have remain (i : ℕ) (ha : i<100*n^5 ∨ 102*n^5≤ i)
      (hb : i<322*n^5 ∨ 324*n^5≤ i) : v.mem i=s.mem i :=
    (mv _ ha (by unfold temp;omega)).trans (my _ (by unfold vec;omega))
  have carry : Carry v n k x (output G) := by
    intro i
    rw [remain _ (by unfold carries;omega) (by unfold carries;omega)]
    exact old.carry i
  have prev := old.prev.move sp hk (z:=v) (fun i hi h' => remain i (by omega) (by omega))
  obtain ⟨w',hw,z,ez,sz,mz,saved,cur⟩ := saveRound_run A X Y (dropTape (dropTape w t) f)
    sp (ly.move (fun i hi => sv i (by omega))) hk
    ((sv 67 (by decide)).trans ((sy 67 (by decide)).trans r67)) hf carry values
  obtain ⟨lo,hi,top⟩ := dest_lt sp hk
  refine ⟨t+(f+w'),by unfold Dual.cost at hf';omega,z,.seq ey (.seq ev ez),
    fun i hi => (sz i (by omega)).trans ((sv i (by omega)).trans (sy i (by omega))),
    ?_,cv.move (by omega) (fun _ _ _ => mz _ (by omega) (by unfold carries;omega)),
    old.read.move sp ?_,after_write sp hk mz prev saved,cur⟩
  · intro i ha hb hc
    exact (mz _ (by omega) (by unfold carries;omega)).trans (remain _ hb (by omega))
  · intro i ha hb
    exact (mz _ (by omega) (by unfold carries;omega)).trans (remain _ (by omega) (by omega))

set_option maxHeartbeats 1800000 in
theorem passes_run (sp : Space n (q+g) (radix A n)) (loc : Loc n q g s)
    (r67 : s.reg 67=1) (hf : ∀ i j, (output G i j).natAbs≤n^4)
    (old : Stage s tag P Q G q x 0) :
    ∃ t≤5000000000000*n^2, ∃ z, Exec A X Y w passes s t z ∧ Stable s z 67 ∧
      Protected n s z ∧ Interior z n (rounds n) (result x (output G)) := by
  obtain ⟨a,b,c,d,e,h,j,l,m,o,p,t,u,v,r⟩ := sp.room
  let inv (i : ℕ) (z : Data) :=
    Stable s z 67 ∧ Protected n s z ∧ Loc n q g z ∧ Stage z tag P Q G q x i
  have init : inv 0 s := ⟨fun _ _ => rfl,fun _ _ _ _ => rfl,loc,old⟩
  have body (k : ℕ) (hk : k<rounds n) (y : Data) (tape : ℕ → Fin (radix A n))
      (idx : y.reg 67=1+k) (last : y.reg 68=1+rounds n-1) (one : y.reg 1=1) (iy : inv k y) :
      ∃ t z, Exec A X Y tape roundCmd y t z ∧ 0 ≤ t ∧ t ≤ 40000*n ∧ z.reg 67=1+k ∧
        z.reg 68=1+rounds n-1 ∧ z.reg 1=1 ∧ inv (k+1) (z.write (radix A n) 67 (1+k+1)) := by
    obtain ⟨sy,my,ly,stage⟩ := iy
    obtain ⟨t,ht,z,ez,sz,mz,next⟩ := round_run A X Y tape sp ly hk idx hf stage
    refine ⟨t,z,ez,by omega,ht,(sz 67 (by decide)).trans idx,(sz 68 (by decide)).trans last,
      (sz 1 (by decide)).trans one,?_,my.trans mz,(ly.move sz).write67,
      ⟨next.code.move (by omega) (fun _ _ _ => rfl),next.read,next.prev,next.carry⟩⟩
    intro i hi;simp only [Data.write,if_neg (show i≠67 by omega)]
    exact (sz i (by omega)).trans (sy i hi)
  obtain ⟨t,z,ez,_,cost,_,_,_,st,mz,_,end'⟩ :=
    exec_range_bounds (cur:=67) (last:=68) (one:=1) (base:=1) (m:=rounds n) A X Y
      w s roundCmd inv (fun _ => 0) (fun _ => 40000*n)
      (by decide) (by decide) (by omega) (by omega) r67 (by rw [loc.last];omega)
      loc.bs.2.1 init body
  rw [rangeCost_const] at cost
  have lim := Nat.mul_le_mul_left (40000*n+3) (show rounds n≤120000000*n by unfold rounds width;omega)
  refine ⟨t,?_,z,ez,st,mz,end'.prev⟩
  nlinarith

end XYSort.RAM.Packed
end

-- Solutions.PackedFinish
section
namespace XYSort.RAM.Packed
open MS Gap.OpMap Gap Signed Endpt Finset
variable {n q g k M : ℕ} {s z : Data} {u : Fin q → ℤ} {d : Fin g → ℤ}
  {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
  {G : Vertex n → Fin (q+g) → ℤ}
theorem rows_eq (f : Signed.Input n → ℤ) (i : Signed.Input n) :
    WT.rows (toListNat (listA f)) (toListNat (listB f)) (PJ.idx i)=
      (form n (PJ.idx i) (f i)).toNat := by
  rcases i with ⟨b,j⟩
  cases b <;> simp [WT.rows,toListNat,PJ.idx,listA,listB]

theorem complete {f : Signed.Input n → ℤ} (hn : 120000000≤n)
    (small : ∀ i, (f i).natAbs≤shift n) (done : Interior s n (rounds n) f) :
    WT.inputArray s (n^4) (toListNat (listA f)) (toListNat (listB f)) := by
  intro k hk j hj
  obtain ⟨i,rfl⟩ := cover_idx hj
  rw [rows_eq,digit_block (upper hn hj (small i)).1]
  by_cases low : k<2
  · interval_cases k
    · simpa using (done.1.1 _ hj).1.trans ((low_digits hn hj (f i)).1.symm)
    · simpa using (done.1.1 _ hj).2.trans ((low_digits hn hj (f i)).2.symm)
  by_cases high : width n≤k
  · rw [high_digit hn hj (small i) high]
    have hlt : k<width n+6 := hk
    let j := (k-width n)*(3*n)+PJ.idx i
    have bound := Nat.mul_le_mul_right (3*n) (show k-width n≤5 by omega)
    have fit : j<words n := by unfold j words;omega
    have eq : n^4+k*(3*n)+PJ.idx i=dest n (width n)+j := by
      unfold dest j
      rw [Nat.sub_mul]
      have := Nat.mul_le_mul_right (3*n) high
      omega
    rw [eq,done.1.2 _ fit]
  have less : k-2<rounds n := by unfold rounds;omega
  rw [show k=k-2+2 by omega]
  exact done.2 (k-2) less i

variable (A : Program) (X Y : Fin n → ℝ) (w : ℕ → Fin (radix A n))
theorem finishOps_run (sp : Space n (q+g) (radix A n)) (bs : Base n s) (r72 : s.reg 72=n^4) :
    ∃ z, Exec A X Y w (straight finishOps) s 3 z ∧ z.mem=s.mem ∧ Base n z ∧
      z.reg 50=n^3 ∧ z.reg 43=n^4 := by
  obtain ⟨a,b,c,d,e,h,j,l,m,o,p,t,u,v,r⟩ := sp.room
  refine ⟨_,straight_exec A X Y _ w s,rfl,⟨bs.1,bs.2.1,bs.2.2⟩,?_⟩
  simp [finishOps,calculate,Prim.eval,Data.write,Op.eval,r72,bs.1,bs.2.2,
    show n*n=n^2 by ring,show n^2*n=n^3 by ring,Nat.mod_eq_of_lt (by omega : n^2<radix A n),
    Nat.mod_eq_of_lt (by omega : n^3<radix A n),Nat.mod_eq_of_lt (by omega : n^4<radix A n)]

set_option maxHeartbeats 2300000 in
theorem restore_run (hn : 120000000≤n) (small : q+g≤16*n) (power : 2*n^12<radix A n)
    (bs : Base n s) (r160 : s.reg 160=q) (r162 : s.reg 162=g) (r170 : s.reg 170=base n)
    (code : Dual.Compiled s tag P Q G) (input : Input s n u d)
    (coeff : ∀ i j, (output G i j).natAbs≤n^4)
    (bound : ∀ i, (result (Fin.append u d) (output G) i).natAbs≤shift n) :
    let f := result (Fin.append u d) (output G)
    ∃ t≤5000000001000*n^2, ∃ z, Exec A X Y w restore s t z ∧ Protected n s z ∧
      Base n z ∧ z.reg 50=n^3 ∧ z.reg 43=n^4 ∧
      WT.inputArray z (n^4) (toListNat (listA f)) (toListNat (listB f)) := by
  let f := result (Fin.append u d) (output G)
  have sp := space hn small power
  obtain ⟨a,b,c,d',e,h,j,l,m,o,p,t,u',v,r⟩ := sp.room
  obtain ⟨x,ex,sx,mx,lx,x67⟩ := setup_run A X Y w sp bs r160 r162 r170
  obtain ⟨t,ht,y,ey,sy,my,ties,biases⟩ := prepare_run A X Y (dropTape w 29) sp lx
  have ly := lx.keep sy
  have side : Protected n s y := fun i h₁ _ h₂ =>
    (my _ h₁ (by unfold carries;omega)).trans (congrFun mx _)
  have ready : Stage y tag P Q G q (Fin.append u d) 0 := by
    refine ⟨code.move (by omega) ?_,input.read.move sp ?_,⟨ties,fun _ hi => by omega⟩,?_⟩
    · intro i hi hj;exact (my _ (by omega) (by unfold carries;omega)).trans (congrFun mx _)
    · intro i hi hj;exact (my _ (by omega) (by unfold carries;omega)).trans (congrFun mx _)
    · intro i
      rw [biases _ (idx_bound i),carry_zero]
  let τ := dropTape (dropTape w 29) t
  obtain ⟨b,hb,v,ev,sv,mv,done⟩ := passes_run A X Y τ sp ly
    ((sy 67 (by decide)).trans x67) coeff ready
  obtain ⟨z,ez,mz,bz,z50,z43⟩ := finishOps_run A X Y (dropTape τ b) sp (UF.base_eq ly.bs sv)
    ((sv 72 (by decide)).trans ly.out)
  refine ⟨29+(t+(b+3)),by nlinarith,z,.seq ex (.seq ey (.seq ev ez)),
    fun i hi hj hk => (congrFun mz _).trans ((side.trans mv) i hi hj hk),bz,z50,z43,?_⟩
  intro i hi j hj
  rw [mz]
  exact complete hn bound done i hi j hj

end XYSort.RAM.Packed
end

-- Solutions.PackedSemantic
section
namespace XYSort.RAM.Packed
open Finset MS Gap Gap.OpMap Cross Signed Endpt Request
open scoped Classical
variable {n K M r : ℕ} {s : Data} {tag : Fin M → Fin (matchingCount n)}
  {P Q : Fin M → IndexPair n} {D : HeavyData n M K} {T : RoundTape n} {hp : 0<n}
  {F : Finset (Fin M)} {u : Fin (sources D T).card → ℤ} {d : Fin F.card → ℤ}
theorem value_bound (hn : 120000000≤n) (small : r≤16*n) {x c : Fin r → ℤ}
    (mag : ∀ j, (x j).natAbs≤2^(115000000*n*ell n))
    (coef : ∀ j, (c j).natAbs≤n^4) : (value x c).natAbs≤shift n := by
  have h := base_low n
  have each (j : Fin r) (_ : j∈univ) :
      (c j*x j).natAbs ≤ n^4*2^(115000000*n*ell n) := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul (coef j) (mag j)
  have all := sum_le_sum each
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,←mul_assoc] at all
  apply (Int.natAbs_sum_le _ _).trans (all.trans ?_)
  have eq : (2:ℕ)^(115000000*n*ell n)=base n^(115000000*n) := by
    rw [base,←pow_mul,mul_comm (ell n)]
  rw [eq]
  have size : r*n^4≤base n^6 := calc
    _ ≤ n^2*n^4 := Nat.mul_le_mul_right _ (by nlinarith)
    _ = n^6 := by ring
    _ ≤ base n^6 := Nat.pow_le_pow_left (by omega) _
  apply (Nat.mul_le_mul_right _ size).trans
  rw [←pow_add,shift]
  exact Nat.pow_le_pow_right (base_pos n) (by unfold rounds width;omega)

theorem fullCoeff (F : Finset (Fin M))
    (mass : ∀ i, Forest.mass (transforms tag P Q D T hp i) ≤ n^4) :
    ∀ i j, (output (Dual.fullMap tag P Q D T hp (Bins.enumTimes F)) i j).natAbs≤n^4 := by
  intro i j
  let c := transforms tag P Q D T hp i
  change (c (Dual.slot (orderedSrc D T) (Bins.enumTimes F) j)).natAbs≤n^4
  exact (single_le_sum (f:=fun x => (c x).natAbs) (fun _ _ => Nat.zero_le _)
    (mem_univ _)).trans (mass i)

theorem diff (tag : Fin M → Fin (matchingCount n)) (P Q : Fin M → IndexPair n)
    (D : HeavyData n M K) (T : RoundTape n) (hp : 0<n) (F : Finset (Fin M))
    (u : Fin (sources D T).card → ℤ) (d : Fin F.card → ℤ) (i : Fin M) :
    let f := result (Fin.append u d) (output (Dual.fullMap tag P Q D T hp (Bins.enumTimes F)))
    let a := fun j => f (false,j)
    let b := fun j => f (true,j)
    Forest.eval (fun j => (u j:ℝ)) (matrixRows tag P Q D T hp i) +
      Forest.eval (fun j => (d j:ℝ)) (fun j =>
        Cross.compactGaps P Q (transforms tag P Q D T hp) F i (F.orderIsoOfFin rfl j)) =
      (val a b (P i):ℝ) - (val a b (Q i):ℝ) := by
  intro f a b
  let Φ := output (Dual.fullMap tag P Q D T hp (Bins.enumTimes F))
  have first (j : Fin (sources D T).card) :
      PJ.Row P Q Φ i (Fin.castAdd F.card j)=matrixRows tag P Q D T hp i j := by
    simp only [Φ,PJ.Row,Pi.add_apply,Pi.sub_apply,output,Dual.fullMap,Function.comp_apply,
      Dual.slot_left]
    rfl
  have last (j : Fin F.card) :
      PJ.Row P Q Φ i (Fin.natAdd (sources D T).card j)=
      Cross.compactGaps P Q (transforms tag P Q D T hp) F i (F.orderIsoOfFin rfl j) := by
    simp only [Φ,PJ.Row,Pi.add_apply,Pi.sub_apply,output,Dual.fullMap,Function.comp_apply,
      Dual.slot_right]
    rfl
  have linear : val a b (P i) - val a b (Q i) = value (Fin.append u d) (PJ.Row P Q Φ i) := by
    simp only [val,a,b,f,result,Φ,PJ.Row,Pi.add_apply,Pi.sub_apply,value,sub_mul,add_mul,
      sum_sub_distrib,sum_add_distrib]
  rw [← Int.cast_sub,linear,value,Fin.sum_univ_add]
  simp only [Forest.eval,first,last,Fin.append_left,Fin.append_right,Int.cast_add,Int.cast_sum,
    Int.cast_mul]

variable (A : Program) (X Y : Fin n → ℝ) (w : ℕ → Fin (radix A n))
set_option maxHeartbeats 2200000 in
theorem semantic_run (hn : 120000000≤n) (small : (sources D T).card+F.card≤16*n)
    (power : 2*n^12<radix A n) (bs : Base n s) (r160 : s.reg 160=(sources D T).card)
    (r162 : s.reg 162=F.card) (r170 : s.reg 170=base n)
    (code : Dual.Compiled s tag P Q (Dual.fullMap tag P Q D T hp (Bins.enumTimes F)))
    (input : Input s n u d) (mass : ∀ i, Forest.mass (transforms tag P Q D T hp i) ≤ n^4)
    (uBound : ∀ i, (u i).natAbs ≤ 2^(115000000*n*ell n))
    (dBound : ∀ i, (d i).natAbs ≤ 2^(115000000*n*ell n))
    (loss : (univ.filter fun i => ¬(0< Forest.eval (fun j => (u j:ℝ)) (matrixRows tag P Q D T hp i) +
      Forest.eval (fun j => (d j:ℝ)) (fun j => Cross.compactGaps P Q (transforms tag P Q D T hp)
        F i (F.orderIsoOfFin rfl j)))).card ≤ lossLimit n M) :
    ∃ t≤5000000001000*n^2, ∃ z, Exec A X Y w restore s t z ∧ Protected n s z ∧
      ∃ a b : Fin n → ℤ, (∀ i, 0≤a i ∧ 0≤b i) ∧ Function.Injective (val a b) ∧
        (∀ p, intVals a b p<2^modelBits n) ∧
        (univ.filter fun i => sumRank a b (P i)<sumRank a b (Q i)).card ≤ lossLimit n M ∧
        (∀ j<sampleLength n, z.mem (1+4*n^2+j)=s.mem (1+4*n^2+j)) ∧
        Base n z ∧ z.reg 50=n^3 ∧ z.reg 43=n^4 ∧
        WT.inputArray z (n^4) (toListNat a) (toListNat b) ∧
        (Blank n z → RowOutput P Q s z a b) := by
  let f := result (Fin.append u d) (output (Dual.fullMap tag P Q D T hp (Bins.enumTimes F)))
  have coeff := fullCoeff F mass
  have bound : ∀ i, (f i).natAbs ≤ shift n := by
    intro i
    apply value_bound hn small _ (coeff i)
    intro j
    refine Fin.addCases (m:=(sources D T).card) (n:=F.card) ?_ ?_ j
    · intro k;rw [Fin.append_left];exact uBound k
    · intro k;rw [Fin.append_right];exact dBound k
  obtain ⟨t,ht,z,ez,mz,bz,z50,z43,arr⟩ :=
    restore_run A X Y w hn small power bs r160 r162 r170 code input coeff bound
  obtain ⟨pos,inj,len⟩ := model_good hn f bound
  have ok : (univ.filter fun i => sumRank (listA f) (listB f) (P i)<
      sumRank (listA f) (listB f) (Q i)).card ≤ lossLimit n M := by
    apply le_trans (card_le_card ?_) loss
    intro i hi
    refine mem_filter.mpr ⟨mem_univ _,fun h => ?_⟩
    rw [diff,sub_pos] at h
    have rev := model_lt hn f (Q i) (P i) ((sumRank_lt_iff _ _ _ _).mpr (.inl (Int.cast_lt.mp h)))
    exact (lt_asymm (mem_filter.mp hi).2 ((sumRank_lt_iff _ _ _ _).mpr (.inl rev)))
  have b := Nat.mul_le_mul_right (n^2) (show 60≤n by omega)
  rw [show n*n^2=n^3 by ring] at b
  obtain ⟨_,_,_,_,a,_,c,d',_⟩ := (space hn small power).room
  have sample : ∀ j<sampleLength n, z.mem (1+4*n^2+j)=s.mem (1+4*n^2+j) := by
    intro j hj
    have := sampleLength_le (by omega : 2≤n)
    exact mz _ (by omega) (by omega) (by omega)
  refine ⟨t,ht,z,ez,mz,listA f,listB f,pos,inj,len,ok,sample,bz,z50,z43,arr,?_⟩
  intro blank
  exact ⟨pos,inj,len,ok,sample,bz,⟨n^3,n^4,by omega,by omega,by omega,z50,z43,arr⟩,blank⟩

end XYSort.RAM.Packed
end

-- Solutions.RestoreFinish
section
namespace XYSort.RAM.Restore
open MS Endpt Request Gap Gap.OpMap Cross Signed Blocks PCols Finset Cut.Columns
open scoped Classical
noncomputable section
variable {n M K l : ℕ} {s : Data} {tag : Fin M → Fin (matchingCount n)}
  {P Q : Fin M → IndexPair n} {D : HeavyData n M K} {T : RoundTape n} {hp : 0<n}
  {F good : Finset (Fin M)} {A : Plan M F} {C : Config}
  {R : RowPartition (A.kept n (Hpar n) good) (A.block (Hpar n)) l}
  {e : Order A n}
  {x : ∀ i : Fin l, Fin (A.cols (Hpar n) digitRounds (R.id i)).card → ℤ}
  {w : Fin l → ℕ}
def Produced (P Q : Fin M → IndexPair n) (s z : Data) :=
  (∀ i, i<n^4 ∨ n^6≤ i → z.mem i=s.mem i) ∧
  ∃ a b : Fin n → ℤ, (∀ i, 0≤a i ∧ 0≤b i) ∧ Function.Injective (val a b) ∧
    (∀ p, intVals a b p<2^modelBits n) ∧
    (univ.filter fun i => sumRank a b (P i)<sumRank a b (Q i)).card ≤ lossLimit n M ∧
    (∀ j<sampleLength n, z.mem (1+4*n^2+j)=s.mem (1+4*n^2+j)) ∧
    Base n z ∧ z.reg 50=n^3 ∧ z.reg 43=n^4 ∧
    WT.inputArray z (n^4) (toListNat a) (toListNat b) ∧
    (Blank n z → RowOutput P Q s z a b)

local notation "q₀" => (Finset.card (sources D T))
local notation "g₀" => matrixRows tag P Q D T hp
local notation "c₀" => compactGaps P Q (transforms tag P Q D T hp) F
local notation "H₀" => physical n A c₀ R e
set_option maxHeartbeats 2600000 in
theorem finish_run (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n))
    (room : C.Room n q₀ A.P.card F.card (radix U n)) (ww : C.W≤n)
    (time : C.cost n q₀ A.P.card F.card ≤ 200000000000*n^2)
    (bs : Base n s) (args : C.Args n q₀ A.P.card F.card s)
    (code : Dual.Compiled s tag P Q (Dual.fullMap tag P Q D T hp (Bins.enumTimes F)))
    (mass : ∀ i, Forest.mass (transforms tag P Q D T hp i) ≤ n^4)
    (valid : Valid A n (Hpar n) (digitDepth n) digitRounds good Subtype.val g₀ c₀)
    (hcount : q₀+Fintype.card F<n^50)
    (hg : ∀ t ∈ good, Forest.mass (g₀ t)≤n^4)
    (hc : ∀ t ∈ good, Forest.mass (c₀ t)≤n^4)
    (hs : ∀ t ∈ good, ∀ i : F, c₀ t i≠0 → i.val≤t)
    (hl : M-good.card≤2*groupLoss n (matchingCount n))
    (hx : ∀ i j, FP.Fits (w i) (x i j))
    (budget : ∑ i,w i≤111000000*n*ell n)
    (le : (∑ i, ((H₀).errors x i).card)≤M/Hpar n)
    (prec : ∀ m : ℕ, (m:ℝ)≤(n:ℝ)^(53/100:ℝ) → ratioHeight n q₀+m+20≤C.W)
    (height : ratioHeight n q₀+2≤C.Q)
    (bits : ∀ i, (w i : ℝ)≤(n:ℝ)^(53/100:ℝ))
    (mat : FP.Rect s C.Q (312*n^5) (A.P.card*C.Q) C.Q (kernel g₀ A.P))
    (det : FP.Code s C.Q (300*n^5+A.P.card*C.Q) (den g₀ A.P))
    (vec : ∀ j, FP.Code s C.W (330*n^5+j.val*C.W) (Local.pivot R e x j))
    (gaps : ∀ j, FP.Code s C.W (331*n^5+j.val*C.W) (Local.gap R e x j))
    (vs : ∀ j, s.mem (332*n^5+j.val)=Local.pivotShift R w j)
    (gs : ∀ j, s.mem (333*n^5+j.val)=Local.gapShift R w j) :
    ∃ t≤5200000001000*n^2, ∃ z, Exec U X Y tape (finish C.K) s t z ∧ Produced P Q s z := by
  have hn := room.hn
  have hq := room.shape.2.1
  have hm := room.shape.2.2
  have data := Local.input room ww valid hg hx budget prec height bits mat det vec gaps vs gs
  obtain ⟨tu,hu,u,eu,su,fu,inp⟩ := run_correct U X Y tape s C _ _ _ _ _ _ room bs args data
  obtain ⟨ub,db,loss⟩ := Local.semantic valid (by omega) hq hm hcount hg hc hs hl hx budget le
  have keep := args.move su
  obtain ⟨tz,hz,z,ez,fz,a,b,pos,inj,len,ok,sample,bz,z50,z43,arr,out⟩ :=
    Packed.semantic_run U X Y (dropTape tape tu) hn (by omega) room.word (PJ.base_keep bs su)
      keep.r160 keep.r162 keep.r170 (code.move (by omega) (fun i _ hi => fu _ (by omega) (by omega)))
      inp mass ub db loss
  have pow : 345*n^5≤n^6 := by rw [pow_succ' n 5];exact Nat.mul_le_mul_right _ (by omega)
  have small : n^4≤n^5 := Nat.pow_le_pow_right hp (by decide)
  have lim := Nat.mul_le_mul_right (n^2) (show 6≤n by omega)
  rw [show n*n^2=n^3 by ring] at lim
  have up : n^3≤n^5 := Nat.pow_le_pow_right hp (by decide)
  have same (j : ℕ) (hj : j<sampleLength n) : z.mem (1+4*n^2+j)=s.mem (1+4*n^2+j) := by
    have := sampleLength_le (by omega : 2≤n)
    have : 0<n^2 := by positivity
    exact (sample j hj).trans (fu _ (by omega) (by omega))
  refine ⟨tu+tz,by omega,z,.seq eu ez,?_,a,b,pos,inj,len,ok,same,bz,z50,z43,arr,?_⟩
  · intro i hi
    exact (fz _ (by omega) (by omega) (by omega)).trans (fu _ (by omega) (by omega))
  · exact fun blank => ⟨pos,inj,len,ok,same,bz,(out blank).out,blank⟩

end
end XYSort.RAM.Restore
end

-- Solutions.LocalLookup
section
namespace XYSort.RAM.Restore.Local
open Blocks MS Finset Cut Cut.Columns FP
open scoped Classical
variable {n W p k f j r b t : ℕ} {s z : Data} {v : ℤ}
def Read (s : Data) (n W f k : ℕ) (v : ℤ) :=
  (f=0 ∧ v=0) ∨ ∃ i a w c, i<n^2 ∧ f=i+1 ∧ s.mem k=c+1 ∧
    s.mem (325*n^5+i)=a ∧ s.mem (326*n^5+i)=w ∧
    0<w ∧ w≤W ∧ 327*n^5≤a ∧ a+c*w+w≤328*n^5 ∧ Fits w v ∧ Code s w (a+c*w) v

def Path (s : Data) (n W f r : ℕ) (mode : Bool) (t : ℕ) (v : ℤ) :=
  if mode then Read s n W f (pivotAddress n r) v
  else ∃ a, a<n^2 ∧ s.mem (Bins.record n r+(2+t))=Bins.record n a ∧
    Read s n W f (repAddress n a t) v

def Entry (s : Data) (n W : ℕ) (mode : Bool) (j : ℕ) (v : ℤ) :=
  ∃ (r b d : ℕ) (x : ℕ → ℤ), r<n^2 ∧ b<n^2 ∧ d<n^2 ∧
    (if mode then ∃ t<n^2, s.mem (PJ.listBase n+j)=t ∧ s.mem (217*n^5+t)=1+r ∧
      s.mem (223*n^5+t)=b
    else r=j ∧ s.mem (220*n^5+j)=b) ∧
    s.mem (219*n^5+r)=Bins.record n r ∧ s.mem (243*n^5+b)=d ∧
    (∀ t<rounds mode, Path s n W (s.mem (328*n^5+d)) r mode t (x t)) ∧
    ∑ t∈range (rounds mode), x t=v

end XYSort.RAM.Restore.Local
end

-- Solutions.LocalMove
section
namespace XYSort.RAM.Restore.Local
open MS FP Finset
variable {n W f k j r b d t m a Q : ℕ} {s z : Data} {v : ℤ} {mode : Bool}
structure Space (n W Q : ℕ) : Prop where
  large : 50000≤n
  pos : 2≤W
  width : W≤n
  low : 50000*n≤n^2
  mid : n^2≤n^4
  high : 10000*n^4≤n^5
  rad : 500*n^5<Q

theorem space (U : Program) (hn : 50000≤n) (hf : 70≤U.factor)
    (pos : 2≤W) (width : W≤n) : Space n W (radix U n) := by
  have rad := radix_power_lt U n (by omega : 6≤U.factor+1)
  refine ⟨hn,pos,width,?_,Nat.pow_le_pow_right (by omega) (by decide),?_,?_⟩
  · rw [sq];exact Nat.mul_le_mul_right _ hn
  · rw [pow_succ' n 4];exact Nat.mul_le_mul_right _ (by omega)
  · refine lt_of_le_of_lt ?_ rad
    rw [pow_succ' n 5];exact Nat.mul_le_mul_right _ (by omega)

def scratch (n : ℕ) := 329*n^5

def Before (s z : Data) (n : ℕ) := ∀ k, k<329*n^5 → z.mem k=s.mem k

theorem Read.move (h : Read s n W f k v) (sp : Space n W Q) (small : k<329*n^5)
    (eq : Before s z n) : Read z n W f k v := by
  rcases h with h|⟨i,a,w,c,hi,fnd,col,ptr,len,pos,width,lo,up,fits,code⟩
  · exact Or.inl h
  obtain ⟨_,_,_,_,_,_,_⟩ := sp
  refine Or.inr ⟨i,a,w,c,hi,fnd,(eq _ small).trans col,(eq _ (by omega)).trans ptr,
    (eq _ (by omega)).trans len,pos,width,lo,up,fits,?_⟩
  exact fun j hj => (eq _ (by omega)).trans (code _ hj)

theorem Path.move (h : Path s n W f r mode t v) (sp : Space n W Q)
    (hr : r<n^2) (ht : t<rounds mode) (eq : Before s z n) : Path z n W f r mode t v := by
  have room : ∀ i<n^2, ∀ t<2500, Bins.record n i+(2+t)<215*n^5 := by
    obtain ⟨_,_,_,_,_,_,_⟩ := sp
    intro i hi t ht
    unfold Bins.record Bins.stride digitRounds;omega
  cases mode
  · obtain ⟨a,ha,ptr,read⟩ := h
    have l : t<2500 := ht
    have := room r hr t l
    have := room a ha t l
    exact ⟨a,ha,(eq _ (by omega)).trans ptr,read.move sp (by unfold Cut.Columns.repAddress;omega) eq⟩
  · have := room r hr 0 (by decide)
    exact Read.move h sp (by unfold Cut.Columns.pivotAddress;omega) eq

theorem Entry.move (h : Entry s n W mode j v) (sp : Space n W Q)
    (hj : j<n^2) (eq : Before s z n) : Entry z n W mode j v := by
  obtain ⟨r,b,d,x,hr,hb,hd,addr,record,num,paths,sum⟩ := h
  have low := sp.mid;have high := sp.high
  refine ⟨r,b,d,x,hr,hb,hd,?_,(eq _ (by omega)).trans record,(eq _ (by omega)).trans num,?_,sum⟩
  · cases mode
    · exact ⟨addr.1,(eq _ (by omega)).trans addr.2⟩
    · obtain ⟨t,ht,ev,rank,bin⟩ := addr
      exact ⟨t,ht,(eq _ (by unfold PJ.listBase;omega)).trans ev,(eq _ (by omega)).trans rank,
        (eq _ (by omega)).trans bin⟩
  · intro t ht
    rw [eq _ (by omega)]
    exact (paths _ ht).move sp hr ht eq

structure Pins (s : Data) (n W f r d : ℕ) (mode : Bool) : Prop where
  base : Base n s
  found : s.reg 60=f
  record : s.reg 61=Bins.record n r
  bank : s.reg 62=30*n^5
  ptr : s.reg 63=325*n^5
  widths : s.reg 64=326*n^5
  work : s.reg 65=scratch n
  out : s.reg 66=d
  len : s.reg 67=rounds mode
  bits : s.reg 80=W

theorem Pins.move (h : Pins s n W f r d mode)
    (st : Stable s z 59) : Pins z n W f r d mode :=
  ⟨PJ.base_keep h.base st,(st _ (by decide)).trans h.found,(st _ (by decide)).trans h.record,
    (st _ (by decide)).trans h.bank,(st _ (by decide)).trans h.ptr,
    (st _ (by decide)).trans h.widths,(st _ (by decide)).trans h.work,(st _ (by decide)).trans h.out,
    (st _ (by decide)).trans h.len,(st _ (by decide)).trans h.bits⟩

structure Place (n W d : ℕ) : Prop where
  lo : 330*n^5≤d
  hi : d+W≤332*n^5

def Frame (n W d : ℕ) (s z : Data) :=
  ∀ j, (j<scratch n ∨ scratch n+W≤j) → (j<d ∨ d+W≤j) → z.mem j=s.mem j

theorem Frame.before (h : Frame n W d s z) (a : Place n W d) : Before s z n :=
  fun _ l => h _ (Or.inl l) (Or.inl (by have := a.lo;omega))

end XYSort.RAM.Restore.Local
end

-- Solutions.LocalProbe
section
namespace XYSort.RAM.Restore.Local
open MS FP
variable {n W f k j r b d t a Q : ℕ} {s z : Data} {v : ℤ} {mode : Bool}
variable (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n))
set_option maxHeartbeats 1000000 in
theorem key_run (sp : Space n W (radix U n)) (pins : Pins s n W f r d mode)
    (hr : r<n^2) (ht : t<rounds mode) (idx : s.reg 68=1+t)
    (path : Path s n W f r mode t v) :
    ∃ u≤5, ∃ z k, Exec U X Y tape (straight (keyOps mode)) s u z ∧ Stable s z 59 ∧
      z.mem=s.mem ∧ z.reg 43=k ∧ Read z n W f k v := by
  obtain ⟨_,_,_,_,_,_,_⟩ := sp
  have one := pins.base.2.1
  have recp := pins.record
  have bank := pins.bank
  have room (j) (hj : j<n^2) : Bins.record n j+2501<215*n^5 := by
    unfold Bins.record Bins.stride digitRounds;omega
  have := room r hr
  cases mode
  · obtain ⟨a,ha,ptr,h⟩ := path
    have := room a ha
    have lt : t<2500 := ht
    refine ⟨5,by decide,_,_,straight_exec U X Y (keyOps false) tape s,?_,rfl,?_,h⟩
    · intro u hu
      simp only [keyOps,Bool.false_eq_true,↓reduceIte,calculate,Prim.eval,Data.write,
        if_neg (show u≠3 by omega),if_neg (show u≠43 by omega)]
    · simp (config:={decide:=true}) only [keyOps,calculate,Prim.eval,Data.write,Op.eval,
        if_false,if_true,one,recp,bank,idx,show 1+t+1=2+t by omega,
        Nat.mod_eq_of_lt (by omega : 2+t<radix U n),
        Nat.mod_eq_of_lt (by omega : Bins.record n r+(2+t)<radix U n),ptr,
        Nat.mod_eq_of_lt (by omega : Bins.record n a<radix U n),
        Nat.mod_eq_of_lt (by omega : Bins.record n a+(2+t)<radix U n),
        Nat.mod_eq_of_lt (by omega : 30*n^5+(Bins.record n a+(2+t))<radix U n),
        Cut.Columns.repAddress]
  · refine ⟨2,by decide,_,Cut.Columns.pivotAddress n r,straight_exec U X Y (keyOps true) tape s,
      ?_,rfl,?_,path⟩
    · intro u hu;simp only [keyOps,↓reduceIte,calculate,Prim.eval,Data.write,if_neg (show u≠43 by omega)]
    · simp (config:={decide:=true}) only [keyOps,calculate,Prim.eval,Data.write,Op.eval,
        if_false,if_true,one,recp,bank,Nat.mod_eq_of_lt (by omega : Bins.record n r+1<radix U n),
        Nat.mod_eq_of_lt (by omega : 30*n^5+(Bins.record n r+1)<radix U n),Cut.Columns.pivotAddress]

set_option maxHeartbeats 1250000 in
theorem fetch_run (sp : Space n W (radix U n)) (pins : Pins s n W f r d mode)
    (act : 1≤f) (key : s.reg 43=k) (h : Read s n W f k v) :
    ∃ z a w, Exec U X Y tape (straight fetchOps) s 9 z ∧ Stable s z 59 ∧
      z.mem=s.mem ∧ z.reg 35=w ∧ z.reg 39=a ∧ 0<w ∧ a+w≤328*n^5 ∧ Fits w v ∧ Code z w a v := by
  rcases h with ⟨h,_⟩|⟨i,a,w,c,hi,fnd,col,ptr,len,pos,width,lo,up,fits,code⟩
  · omega
  have ci := Nat.le_mul_of_pos_right c pos
  obtain ⟨_,_,_,_,_,_,_⟩ := sp
  refine ⟨_,a+c*w,w,straight_exec U X Y fetchOps tape s,?_,rfl,?_,?_,pos,up,fits,code⟩
  · intro j hj
    simp only [fetchOps,calculate,Prim.eval,Data.write,if_neg (show j≠3 by omega),
      if_neg (show j≠35 by omega),if_neg (show j≠39 by omega),if_neg (show j≠4 by omega)]
  all_goals
    simp (config:={decide:=true}) only [fetchOps,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,pins.found,pins.base.2.1,pins.ptr,pins.widths,key,fnd,
      show i+1=1+i by omega,Cut.dec (by omega : i<radix U n),
      Nat.mod_eq_of_lt (by omega : 325*n^5+i<radix U n),ptr,
      Nat.mod_eq_of_lt (by omega : 326*n^5+i<radix U n),len,col,
      Nat.mod_eq_of_lt (by omega : w<radix U n),Nat.mod_eq_of_lt (by omega : a<radix U n),
      Nat.mod_eq_of_lt (by omega : 1+c<radix U n),show c+1=1+c by omega,
      Cut.dec (by omega : c<radix U n),Nat.mod_eq_of_lt (by omega : c*w<radix U n),
      Nat.mod_eq_of_lt (by omega : a+c*w<radix U n)]

end XYSort.RAM.Restore.Local
end

-- Solutions.LocalVisit
section
namespace XYSort.RAM.Restore.Local
open MS FP
variable {n W f r d t : ℕ} {s z : Data} {x v : ℤ} {mode : Bool}
variable (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n))
set_option maxHeartbeats 1100000 in
theorem sum_run (sp : Space n W (radix U n)) (pins : Pins s n W f r d mode)
    (place : Place n W d) (acc : Code s W d x) (incr : Code s W (scratch n) v) :
    ∃ u≤15*W+10, ∃ z, Exec U X Y tape sumCmd s u z ∧ Stable s z 59 ∧
      MS.Frame s z d W ∧ Code z W d (x+v) := by
  obtain ⟨_,_,_,_,_,_,_⟩ := sp
  obtain ⟨_,_⟩ := place
  let w := calculate U X Y tape s addOps
  have ew : Exec U X Y tape (straight addOps) s 4 w := straight_exec U X Y addOps _ _
  have sw : Stable s w 47 := by
    intro j hj
    simp only [w,addOps,calculate,Prim.eval,Data.write,if_neg (show j≠35 by omega),
      if_neg (show j≠39 by omega),if_neg (show j≠45 by omega),if_neg (show j≠46 by omega)]
  have fit : scratch n+W<radix U n := by unfold scratch;omega
  have reg : w.reg 35=W ∧ w.reg 39=d ∧ w.reg 45=scratch n ∧ w.reg 46=d := by
    simp (config:={decide:=true}) only [w,addOps,calculate,Prim.eval,Data.write,Op.eval,if_true,
      if_false,pins.base.2.2,pins.bits,pins.work,pins.out,add_zero,
      Nat.mod_eq_of_lt (by omega : W<radix U n),Nat.mod_eq_of_lt (by omega : d<radix U n),
      Nat.mod_eq_of_lt (by omega : scratch n<radix U n),and_self]
  obtain ⟨k,hk,z,ez,sz,fz,out⟩ := arith_correct U X Y (dropTape tape 4) w false
    (by omega : 0<W) (by omega) (by omega : d+W<radix U n) fit (by omega : d+W<radix U n)
    (PJ.base_keep pins.base sw) reg.1 reg.2.1 reg.2.2.1 reg.2.2.2 (Or.inl le_rfl)
    (Or.inr (by unfold scratch;omega)) (x:=x) (y:=v) acc incr
  exact ⟨4+k,by omega,z,.seq ew ez,fun j hj => (sz _ (by omega)).trans (sw _ (by omega)),fz,out⟩

set_option maxHeartbeats 1100000 in
theorem visit_run (sp : Space n W (radix U n)) (pins : Pins s n W f r d mode)
    (hr : r<n^2) (ht : t<rounds mode) (idx : s.reg 68=1+t)
    (path : Path s n W f r mode t v) (act : 1≤f)
    (place : Place n W d) (acc : Code s W d x) :
    ∃ u≤100*W, ∃ z, Exec U X Y tape (visit mode) s u z ∧ Stable s z 59 ∧
      Frame n W d s z ∧ Code z W d (x+v) := by
  obtain ⟨k,hk,a,key,ea,sa,ma,addr,h⟩ := key_run U X Y tape sp pins hr ht idx path
  let tau := dropTape tape k
  obtain ⟨b,src,w,eb,sb,mb,len,ptr,pos,sep,fits,code⟩ :=
    fetch_run U X Y tau sp (pins.move sa) act addr h
  have reg := (pins.move sa).move sb
  have fit : scratch n+W<radix U n := by
    unfold scratch;obtain ⟨_,_,_,_,_,_,_⟩ := sp;omega
  have wp : 0<W := by have := sp.pos;omega
  let tau' := dropTape tau 9
  obtain ⟨c,ec,sc,fc,digit⟩ := extend_run U X Y tau' reg.base wp fit pos
    (by unfold scratch;omega) reg.bits reg.work ptr len fits code
  have old : Code b W d x := by
    intro j hj;rw [mb,ma];exact acc _ hj
  have carry := code_move old fc (Or.inr (by
    obtain ⟨_,_,_,_,_,_,_⟩ := sp;have := place.lo;unfold scratch;omega))
  obtain ⟨u,hu,z,ez,sz,fz,out⟩ := sum_run U X Y (dropTape tau' (PJ.tabTime W 4)) sp
    (reg.move (fun j hj => sc _ (by omega))) place carry digit
  refine ⟨k+(9+(PJ.tabTime W 4+u)),by unfold PJ.tabTime;omega,z,
    .seq ea (.seq eb (.seq ec ez)),?_,?_,out⟩
  · intro j hj;rw [sz j hj,sc _ (by omega),sb _ hj,sa _ hj]
  · intro j lo hi;rw [fz _ hi,fc _ lo,mb,ma]

end XYSort.RAM.Restore.Local
end

-- Solutions.LocalHead
section
namespace XYSort.RAM.Restore.Local
open MS FP
variable {n W f k j r b d t a Q : ℕ} {s z : Data} {v : ℤ} {mode : Bool}
def baseAddr (n : ℕ) (mode : Bool) := (if mode then 330 else 331)*n^5

def output (n W : ℕ) (mode : Bool) (j : ℕ) := baseAddr n mode+j*W

theorem output_range (sp : Space n W Q) (mode : Bool) (hj : j<n^2) :
    baseAddr n mode≤output n W mode j ∧ output n W mode j+W≤baseAddr n mode+n^4 := by
  have le := Nat.mul_le_mul (show j+1≤n^2 from hj) (sp.width.trans (Nat.le_self_pow (by decide) n : n≤n^2))
  rw [Nat.succ_mul,show n^2*n^2=n^4 by ring] at le
  unfold output;omega

theorem output_place (sp : Space n W Q) (mode : Bool) (hj : j<n^2) : Place n W (output n W mode j) := by
  have e := output_range sp mode hj
  have := sp.high
  unfold baseAddr at e
  split at e <;> constructor <;> omega

def IndexAt (s : Data) (n : ℕ) (mode : Bool) (j r b : ℕ) :=
  if mode then ∃ t<n^2, s.mem (PJ.listBase n+j)=t ∧ s.mem (217*n^5+t)=1+r ∧
    s.mem (223*n^5+t)=b
  else r=j ∧ s.mem (220*n^5+j)=b

structure Head (s : Data) (n W j r b : ℕ) (mode : Bool) : Prop where
  base : Base n s
  bits : s.reg 80=W
  pow : s.reg 20=n^5
  rank : s.reg 21=r
  bin : s.reg 22=b
  dst : s.reg 66=output n W mode j
  len : s.reg 67=rounds mode

variable (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n))
set_option maxHeartbeats 1800000 in
theorem index_run (sp : Space n W (radix U n)) (base : Base n s)
    (hj : j<n^2) (hr : r<n^2) (hb : b<n^2) (src : IndexAt s n mode j r b)
    (idx : s.reg 69=1+j) (bits : s.reg 80=W) :
    ∃ u≤22, ∃ z, Exec U X Y tape (straight (indexOps mode)) s u z ∧ Stable s z 68 ∧
      z.mem=s.mem ∧ Head z n W j r b mode := by
  have rg := output_range sp mode hj
  unfold output baseAddr at rg
  have e : j*W≤n^4 := by omega
  obtain ⟨_,_,_,_,_,_,_⟩ := sp
  have word (x : ℕ) (h : x≤2500) : x<radix U n := by omega
  have addr (x : ℕ) (h : x≤331) : x*n^5<radix U n :=
    (Nat.mul_le_mul_right (n^5) h).trans_lt (by omega)
  cases mode
  · obtain ⟨rfl,hbin⟩ := src
    refine ⟨14,by decide,_,straight_exec U X Y (indexOps false) tape s,?_,rfl,
      base,bits,?_,?_,?_,?_,?_⟩
    · intro u hu
      simp only [indexOps,Bool.false_eq_true,↓reduceIte,List.cons_append,List.nil_append,
        calculate,Prim.eval,Data.write,if_neg (show u≠3 by omega),if_neg (show u≠4 by omega),if_neg (show u≠20 by omega),if_neg (show u≠21 by omega),if_neg (show u≠22 by omega),if_neg (show u≠66 by omega),if_neg (show u≠67 by omega)]
    all_goals
      simp (config:={decide:=true}) only [indexOps,rounds,digitRounds,output,baseAddr,List.cons_append,
        List.nil_append,calculate,Prim.eval,Data.write,Op.eval,if_true,if_false,base.1,base.2.1,
        base.2.2,idx,bits,add_zero,hbin,Cut.dec (by omega : r<radix U n),
        show n*n=n^2 by ring,show n^2*n^2=n^4 by ring,show n^4*n=n^5 by ring,
        Nat.mod_eq_of_lt (by omega : n^2<radix U n),
        Nat.mod_eq_of_lt (by omega : n^4<radix U n),
        Nat.mod_eq_of_lt (by omega : n^5<radix U n),
        Nat.mod_eq_of_lt (by omega : r<radix U n),
        Nat.mod_eq_of_lt (by omega : r*W<radix U n),
        Nat.mod_eq_of_lt (by omega : 331*n^5+r*W<radix U n),
        Nat.mod_eq_of_lt (by omega : 220*n^5+r<radix U n),
        Nat.mod_eq_of_lt (by omega : b<radix U n),
        Nat.mod_eq_of_lt (word 220 (by decide)),Nat.mod_eq_of_lt (addr 220 (by decide)),
        Nat.mod_eq_of_lt (word 331 (by decide)),Nat.mod_eq_of_lt (addr 331 (by decide)),
        Nat.mod_eq_of_lt (word 2500 (by decide))]
  · obtain ⟨t,ht,ev,pos,hbin⟩ := src
    unfold PJ.listBase at ev
    refine ⟨22,by decide,_,straight_exec U X Y (indexOps true) tape s,?_,rfl,
      base,bits,?_,?_,?_,?_,?_⟩
    · intro u hu
      simp only [indexOps,↓reduceIte,List.cons_append,List.nil_append,
        calculate,Prim.eval,Data.write,if_neg (show u≠3 by omega),if_neg (show u≠4 by omega),if_neg (show u≠20 by omega),if_neg (show u≠21 by omega),if_neg (show u≠22 by omega),if_neg (show u≠66 by omega),if_neg (show u≠67 by omega)]
    all_goals
      simp (config:={decide:=true}) only [indexOps,rounds,output,baseAddr,List.cons_append,
        List.nil_append,calculate,Prim.eval,Data.write,Op.eval,if_true,if_false,base.1,base.2.1,
        idx,bits,hbin,ev,pos,Cut.dec (by omega : j<radix U n),Cut.dec (by omega : r<radix U n),
        show n*n=n^2 by ring,show n^2*n^2=n^4 by ring,show n^4*n=n^5 by ring,
        Nat.mod_eq_of_lt (by omega : n^2<radix U n),
        Nat.mod_eq_of_lt (by omega : n^4<radix U n),
        Nat.mod_eq_of_lt (by omega : n^5<radix U n),
        Nat.mod_eq_of_lt (by omega : j*W<radix U n),
        Nat.mod_eq_of_lt (by omega : 330*n^5+j*W<radix U n),
        Nat.mod_eq_of_lt (by omega : 29*n^5+j<radix U n),
        Nat.mod_eq_of_lt (by omega : 217*n^5+t<radix U n),
        Nat.mod_eq_of_lt (by omega : 223*n^5+t<radix U n),
        Nat.mod_eq_of_lt (by omega : t<radix U n),
        Nat.mod_eq_of_lt (by omega : 1+r<radix U n),
        Nat.mod_eq_of_lt (by omega : b<radix U n),
        Nat.mod_eq_of_lt (word 29 (by decide)),Nat.mod_eq_of_lt (addr 29 (by decide)),
        Nat.mod_eq_of_lt (word 217 (by decide)),Nat.mod_eq_of_lt (addr 217 (by decide)),
        Nat.mod_eq_of_lt (word 223 (by decide)),Nat.mod_eq_of_lt (addr 223 (by decide)),
        Nat.mod_eq_of_lt (word 330 (by decide)),Nat.mod_eq_of_lt (addr 330 (by decide)),
        Nat.mod_eq_of_lt (word 1 (by decide))]

end XYSort.RAM.Restore.Local
end

-- Solutions.LocalBegin
section
namespace XYSort.RAM.Restore.Local
open MS FP Finset
variable {n W f k j r b d t a Q : ℕ} {s z : Data} {v : ℤ} {mode : Bool}
theorem Path.bound (h : Path s n W f r mode t v) : f≤n^2 ∧ (f=0 → v=0) := by
  suffices ∃ k, Read s n W f k v by
    rcases this with ⟨k,⟨h,v⟩|⟨i,a,w,c,hi,h,_⟩⟩ <;> constructor <;> intros <;> omega
  cases mode
  · obtain ⟨a,_,_,read⟩ := h;exact ⟨_,read⟩
  · exact ⟨_,h⟩

variable (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n))
set_option maxHeartbeats 1800000 in
theorem head_run (sp : Space n W (radix U n)) (head : Head s n W j r b mode)
    (hr : r<n^2) (hb : b<n^2) (hd : d<n^2) (hf : f≤n^2)
    (recp : s.mem (219*n^5+r)=Bins.record n r)
    (num : s.mem (243*n^5+b)=d) (find : s.mem (328*n^5+d)=f) :
    ∃ z, Exec U X Y tape (straight headOps) s 20 z ∧ Stable s z 68 ∧
      z.mem=s.mem ∧ Pins z n W f r (output n W mode j) mode := by
  obtain ⟨_,_,_,_,_,_,_⟩ := sp
  have word (x : ℕ) (h : x≤2500) : x<radix U n := by omega
  have addr (x : ℕ) (h : x≤331) : x*n^5<radix U n :=
    (Nat.mul_le_mul_right (n^5) h).trans_lt (by omega)
  have rg : Bins.record n r<radix U n := by unfold Bins.record Bins.stride digitRounds;omega
  refine ⟨_,straight_exec U X Y headOps tape s,?_,rfl,
    head.base,?_,?_,?_,?_,?_,?_,head.dst,head.len,head.bits⟩
  · intro u hu
    simp only [headOps,calculate,Prim.eval,Data.write,
      if_neg (show u≠4 by omega),
      if_neg (show u≠60 by omega),
      if_neg (show u≠61 by omega),
      if_neg (show u≠62 by omega),
      if_neg (show u≠63 by omega),
      if_neg (show u≠64 by omega),
      if_neg (show u≠65 by omega)]
  all_goals
    simp (config:={decide:=true}) only [headOps,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,head.pow,head.bin,head.rank,recp,num,find,scratch,
      Nat.mod_eq_of_lt (by omega : 243*n^5+b<radix U n),
      Nat.mod_eq_of_lt (by omega : 328*n^5+d<radix U n),
      Nat.mod_eq_of_lt (by omega : 219*n^5+r<radix U n),
      Nat.mod_eq_of_lt (by omega : d<radix U n),
      Nat.mod_eq_of_lt (by omega : f<radix U n),
      Nat.mod_eq_of_lt (word 243 (by decide)),Nat.mod_eq_of_lt (addr 243 (by decide)),
      Nat.mod_eq_of_lt (word 328 (by decide)),Nat.mod_eq_of_lt (addr 328 (by decide)),
      Nat.mod_eq_of_lt (word 219 (by decide)),Nat.mod_eq_of_lt (addr 219 (by decide)),
      Nat.mod_eq_of_lt (word 30 (by decide)),Nat.mod_eq_of_lt (addr 30 (by decide)),
      Nat.mod_eq_of_lt (word 325 (by decide)),Nat.mod_eq_of_lt (addr 325 (by decide)),
      Nat.mod_eq_of_lt (word 326 (by decide)),Nat.mod_eq_of_lt (addr 326 (by decide)),
      Nat.mod_eq_of_lt (word 329 (by decide)),Nat.mod_eq_of_lt (addr 329 (by decide)),
      Nat.mod_eq_of_lt rg]

theorem begin_run (sp : Space n W (radix U n)) (base : Base n s)
    (hj : j<n^2) (entry : Entry s n W mode j v)
    (idx : s.reg 69=1+j) (bits : s.reg 80=W) :
    ∃ u≤42, ∃ z f r, ∃ (x : ℕ → ℤ), Exec U X Y tape (beginOps mode) s u z ∧ Stable s z 68 ∧
      z.mem=s.mem ∧ Pins z n W f r (output n W mode j) mode ∧ r<n^2 ∧
      (∀ t<rounds mode, Path z n W f r mode t (x t)) ∧ ∑ t∈range (rounds mode), x t=v := by
  obtain ⟨r,b,d,x,hr,hb,hd,loc,recp,num,paths,sum⟩ := entry
  obtain ⟨u,hu,m,em,sm,mm,head⟩ := index_run U X Y tape sp base hj hr hb (mode:=mode) loc idx bits
  have pos : 0<rounds mode := by cases mode <;> decide
  have hf := (paths 0 pos).bound.1
  obtain ⟨z,ez,sz,mz,pins⟩ := head_run U X Y (dropTape tape u) sp head hr hb hd hf
    ((congrFun mm _).trans recp) ((congrFun mm _).trans num) (congrFun mm _)
  have mem := mz.trans mm
  exact ⟨u+20,by omega,z,_,r,x,.seq em ez,fun j hj => (sz _ hj).trans (sm _ hj),mem,pins,hr,
    fun _ h => (paths _ h).move sp hr h (fun _ _ => congrFun mem _),sum⟩

end XYSort.RAM.Restore.Local
end

-- Solutions.LocalOne
section
namespace XYSort.RAM.Restore.Local
open MS FP Finset
variable {n W f k j r b d t a Q : ℕ} {s z : Data} {v : ℤ} {mode : Bool}
theorem rounds_lt (mode : Bool) : rounds mode ≤2500 := by cases mode <;> decide

variable (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n))
set_option maxHeartbeats 1700000 in
theorem collect_run (sp : Space n W (radix U n)) (pins : Pins s n W f r d mode)
    (hr : r<n^2) (x : ℕ → ℤ) (path : ∀ t<rounds mode, Path s n W f r mode t (x t))
    (place : Place n W d) (acc : Code s W d 0) :
    ∃ u≤260000*W, ∃ z, Exec U X Y tape (collect mode) s u z ∧ Stable s z 68 ∧
      Frame n W d s z ∧ Code z W d (∑ t∈range (rounds mode), x t) := by
  have found := pins.found
  have one := pins.base.2.1
  have hw := sp.pos
  by_cases act : 1≤f
  · let J := fun k (mem : ℕ → ℕ) =>
      Frame n W d s ⟨s.reg,mem⟩ ∧ Code ⟨s.reg,mem⟩ W d (∑ t∈range k,x t)
    have pos : 1+rounds mode<radix U n := by
      have := rounds_lt mode;obtain ⟨_,_,_,_,_,_,_⟩ := sp;omega
    have init : J 0 s.mem := ⟨fun _ _ _ => rfl,by rw [range_zero,sum_empty];exact acc⟩
    obtain ⟨u,hu,z,ez,sz,out⟩ := GCols.loop_run (j:=68) U X Y (dropTape tape 1)
      (fun j => 59<j ∧ j≠68) (visit mode) (fun _ : Fin (rounds mode) => 100*W)
      pins.base pins.len (by decide) (by decide) (by decide) (by decide) (by decide)
      pos J init (by
        intro i w tau sw idx prev
        have reg : Pins w n W f r d mode :=
          ⟨sw.base pins.base,(sw _ (by decide)).trans pins.found,(sw _ (by decide)).trans pins.record,
            (sw _ (by decide)).trans pins.bank,(sw _ (by decide)).trans pins.ptr,
            (sw _ (by decide)).trans pins.widths,(sw _ (by decide)).trans pins.work,
            (sw _ (by decide)).trans pins.out,(sw _ (by decide)).trans pins.len,
            (sw _ (by decide)).trans pins.bits⟩
        have fr : Frame n W d s w := prev.1
        have read := (path _ i.isLt).move sp hr i.isLt (fr.before place)
        have val : Code w W d (∑ t∈range i.val,x t) := prev.2
        obtain ⟨t,ht,b,eb,sb,fb,code⟩ := visit_run U X Y tau sp reg hr i.isLt idx read act place val
        refine ⟨t,ht,b,eb,fun j hj => sb j (by omega),(sb _ (by decide)).trans idx,
          fun j lo hi => (fb _ lo hi).trans (fr _ lo hi),?_⟩
        rw [sum_range_succ];exact code)
    refine ⟨1+u,?_,z,.ifTrue (by omega) ez,fun j hj => sz _ (by omega),out⟩
    simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hu
    have lim := rounds_lt mode
    have := Nat.mul_le_mul_right (100*W) lim
    omega
  · have sum : (∑ t∈range (rounds mode), x t)=0 :=
      sum_eq_zero (fun t ht => (path _ (mem_range.mp ht)).bound.2 (by omega))
    rw [sum]
    exact ⟨2,by omega,s,.ifFalse (by omega) .skip,fun _ _ => rfl,fun _ _ _ => rfl,acc⟩

theorem single_run (sp : Space n W (radix U n)) (base : Base n s)
    (hj : j<n^2) (entry : Entry s n W mode j v)
    (idx : s.reg 69=1+j) (bits : s.reg 80=W) :
    ∃ u≤261000*W, ∃ z, Exec U X Y tape (single mode) s u z ∧ Stable s z 68 ∧
      Frame n W (output n W mode j) s z ∧ Code z W (output n W mode j) v := by
  obtain ⟨t,ht,a,f,r,x,ea,sa,ma,pins,hr,paths,sum⟩ := begin_run U X Y tape sp base hj entry idx bits
  let tau := dropTape tape t
  have place := output_place sp mode hj
  have endp := place.hi
  have hw := sp.pos
  have rad := sp.rad
  obtain ⟨b,eb,sb,fb,zero⟩ := clear_run U X Y tau pins.base (by omega : 0<W)
    (by omega : output n W mode j+W<radix U n) pins.bits pins.out
  have pr : Frame n W (output n W mode j) a b := fun j _ h => fb j h
  obtain ⟨u,hu,z,ez,sz,fz,out⟩ := collect_run U X Y (dropTape tau (PJ.tabTime W 1)) sp
    (pins.move (fun j hj => sb j (by omega))) hr x
    (fun i hi => (paths _ hi).move sp hr hi (pr.before place)) place zero
  rw [sum] at out
  exact ⟨t+(PJ.tabTime W 1+u),by unfold PJ.tabTime;omega,z,.seq ea (.seq eb ez),
    fun j hj => (sz _ hj).trans ((sb _ (by omega)).trans (sa _ hj)),
    fun j lo hi => (fz _ lo hi).trans ((fb _ hi).trans (congrFun ma _)),out⟩

end XYSort.RAM.Restore.Local
end

-- Solutions.LocalScan
section
namespace XYSort.RAM.Restore.Local
open MS FP Finset
variable {n W m : ℕ} {s z : Data}
set_option maxRecDepth 8000
set_option maxHeartbeats 1500000
variable (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n))
set_option maxHeartbeats 1400000 in
theorem scan_run (sp : Space n W (radix U n)) (base : Base n s)
    (mode : Bool) (vals : Fin m → ℤ) (len : m≤12*n)
    (read : ∀ i : Fin m, Entry s n W mode i.val (vals i))
    (bits : s.reg 80=W) (count : s.reg (if mode then 81 else 82)=m) :
    ∃ u≤3200000*n^2, ∃ z, Exec U X Y tape (scan mode) s u z ∧ Stable s z 79 ∧
      (∀ j, (j<scratch n ∨ scratch n+W≤j) → (j<baseAddr n mode ∨ baseAddr n mode+n^4≤j) →
        z.mem j=s.mem j) ∧ ∀ i, Code z W (output n W mode i.val) (vals i) := by
  let out := baseAddr n mode
  let fr (mem : ℕ → ℕ) := ∀ j, (j<scratch n ∨ scratch n+W≤j) →
    (j<out ∨ out+n^4≤j) → mem j=s.mem j
  let J (k : ℕ) (mem : ℕ → ℕ) := fr mem ∧
    ∀ i : Fin m, i.val<k → Code ⟨s.reg,mem⟩ W (output n W mode i.val) (vals i)
  have lim : m≤n^2 := by have := sp.low;omega
  have b : 330*n^5≤out := by unfold out baseAddr;split <;> omega
  have big : 1+m<radix U n := by obtain ⟨_,_,_,_,_,_,_⟩ := sp;omega
  have init : J 0 s.mem := ⟨fun _ _ _ => rfl,fun i h => by omega⟩
  obtain ⟨t,ht,z,ez,sz,res⟩ := GCols.loop_run (j:=69) U X Y tape (fun j => 79<j)
    (single mode) (fun _ : Fin m => 261000*W) base count
    (by split <;> decide) (by decide) (by split <;> decide) (by decide) (by split <;> decide)
    big J init (by
      intro i a tau sa idx prev
      have old : Before s a n := fun _ h => prev.1 _ (Or.inl h) (Or.inl (by omega))
      have hi := i.isLt.trans_le lim
      obtain ⟨u,hu,v,ev,sv,fv,code⟩ := single_run U X Y tau sp (sa.base base) hi
        ((read i).move sp hi old) idx ((sa _ (by decide)).trans bits)
      have lo : out≤output n W mode i.val := (output_range sp mode hi).1
      have up : output n W mode i.val+W≤out+n^4 := (output_range sp mode hi).2
      refine ⟨u,hu,v,ev,fun j hj => sv _ (by omega),(sv _ (by decide)).trans idx,
        fun j h₁ h₂ => (fv _ h₁ (by omega)).trans (prev.1 _ h₁ h₂),?_⟩
      intro l hl
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hl) with h|h
      · have sep := Nat.mul_le_mul_right W h
        rw [Nat.succ_mul] at sep
        have lt := (output_range sp mode (l.isLt.trans_le lim)).1
        change out≤_ at lt
        have bd : output n W mode l.val+W≤output n W mode i.val := by unfold output;omega
        have a₁ := sp.low;have a₂ := sp.mid;have a₃ := sp.high;have a₄ := sp.width
        intro j hj
        exact (fv _ (Or.inr (by unfold scratch;omega)) (Or.inl (by omega))).trans
          (prev.2 l h j hj)
      rw [Fin.ext h];exact code)
  refine ⟨t,?_,z,ez,fun j hj => sz _ (by omega),res.1,fun i => res.2 i i.isLt⟩
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at ht
  have lo := sp.low
  have hn := sp.large
  have bound := Nat.mul_le_mul len (Nat.mul_le_mul_left 261000 sp.width)
  rw [show 12*n*(261000*n)=3132000*n^2 by ring] at bound
  omega

end XYSort.RAM.Restore.Local
end

-- Solutions.LocalAccess
section
namespace XYSort.RAM.Restore.Local
open Blocks MS Finset Cut Cut.Columns FP
open scoped Classical
variable {n W p k f j r b t : ℕ} {s z : Data} {v : ℤ}
section
variable {M l : ℕ} {G good : Finset (Fin M)} {A : Plan M G}
    {R : RowPartition (A.kept n (Hpar n) good) (A.block (Hpar n)) l}
    {e : Order A n}
    {x : ∀ i : Fin l, Fin (A.cols (Hpar n) digitRounds (R.id i)).card → ℤ}
    {w : Fin l → ℕ}
theorem Stored.read (a : Stored s R e x w) (lim : l≤n^2) (width : ∀ i, w i≤W)
    (bd : b≤(A.cuts (Hpar n)).card)
    (u : A.cols (Hpar n) digitRounds b) (key : s.mem k=(e b u).val+1) :
    Read s n W (s.mem (328*n^5+b)) k (value R e x u.val) := by
  by_cases ex : ∃ i,R.id i=b
  · obtain ⟨i,rfl⟩ := ex
    rw [value_of R e x i u.property]
    obtain ⟨lo,hi,code⟩ := a.ptr i
    have endp := Nat.mul_le_mul_right (w i) (e (R.id i) u).isLt
    rw [Nat.succ_mul] at endp
    exact Or.inr ⟨i.val,_,w i,(e _ u).val,i.isLt.trans_le lim,a.find i,key,
      rfl,a.width i,by have := a.pos i;omega,width i,lo,by omega,a.fits i _,code _⟩
  exact Or.inl ⟨a.empty _ bd ex,value_zero R e x (by rw [A.coordBlock_eq u.property];exact ex)⟩

variable {q : ℕ} {g : Fin M → Fin q → ℤ} {c : Fin M → G → ℤ} {rank : A.P → ℕ}
theorem pivot_entry (a : Stored s R e x w) (lim : l≤n^2) (width : ∀ i, w i≤W)
    (hm : M≤n^2) (site : PCols.Site n s A e rank)
    (ok : Valid A n (Hpar n) (digitDepth n) digitRounds good Subtype.val g c)
    (i : Fin A.P.card) : Entry s n W true i.val (pivot R e x i) := by
  let u := A.P.orderIsoOfFin rfl i
  have hb := ok.rowBin _ (ok.basis.subset u.property)
  have hd := (number_bound (A.cuts (Hpar n)) _).trans_lt (hb.trans_le site.size)
  refine ⟨rank u,A.bin u.val,A.block (Hpar n) u.val,fun _ => pivot R e x i,
    site.num _,hb.trans_le site.size,hd,⟨u.val.val,u.val.isLt.trans_le hm,site.piv.list i,
      site.pos u,site.bins _⟩,site.ptr _,site.id _ hb,?_,?_⟩
  · intro t _
    exact a.read lim width (blockNo_le _ _) (PCols.pkey n A u) (site.col _)
  · simp [rounds]

end
variable {M l : ℕ} {G J good : Finset (Fin M)} {δ : Fin M → ℝ}
    {L : Bins.Layout (Bins.enumTimes G) δ}
    {rep : ∀ b, ℕ → Fin (L.sizes b) → Fin (L.sizes b)}
    {α : Fin M → Fin M → ℚ} {u : J → ℕ}
    {R : RowPartition ((Bins.plan L α u rep r).kept n (Hpar n) good)
      ((Bins.plan L α u rep r).block (Hpar n)) l}
    {e : Order (Bins.plan L α u rep r) n}
    {x : ∀ i : Fin l, Fin ((Bins.plan L α u rep r).cols (Hpar n) digitRounds (R.id i)).card → ℤ}
    {w : Fin l → ℕ}
local notation "B" => (Bins.plan L α u rep r)
local notation "D" => (GCols.guide n L e)
set_option maxHeartbeats 1100000 in
theorem gap_entry (a : Stored s R e x w) (lim : l≤n^2) (width : ∀ i, w i≤W)
    (hm : G.card≤n^2) (loc : GCols.Located n s D)
    (i : Fin G.card) : Entry s n W false i.val (gap R e x i) := by
  obtain ⟨⟨b,j⟩,rfl⟩ := L.at_rank i
  let h := L.rank b j
  let X : Listed L.sizes := ⟨b,j⟩
  have eq : (B).e.symm (G.orderIsoOfFin rfl h)=X :=
    (B).e.symm_apply_eq.mpr rfl
  have id : (D).block h=blockNo ((B).cuts (Hpar n)) b.val :=
    congrArg (blockNo ((B).cuts (Hpar n))) (L.at_bin b j)
  refine ⟨h.val,(D).bin h,(D).block h,fun t => value R e x ((B).chosen X t),
    h.isLt.trans_le hm,loc.bin _,loc.block _,⟨rfl,loc.bins _⟩,loc.record _,loc.id _,?_,?_⟩
  · intro t ht
    have lt : t<digitRounds := ht
    have key := loc.num h t lt
    change _ = GCols.ordinal n B e (back L (L.rank b j)) t + 1 at key
    rw [back_rank] at key;unfold GCols.ordinal at key;erw [dif_pos lt] at key
    rw [id]
    exact ⟨((D).repr h t).val,((D).repr h t).isLt.trans_le hm,loc.ptr h t lt,
      a.read lim width (blockNo_le _ _) (GCols.fixedKey B n X t lt) key⟩
  · unfold gap;erw [eq];rfl

end XYSort.RAM.Restore.Local
end

-- Solutions.LocalRun
section
namespace XYSort.RAM.Restore.Local
open MS FP Blocks Finset Cut.Columns
open scoped Classical
variable {n W r q : ℕ} {s : Data}
variable {M l : ℕ} {G J good : Finset (Fin M)} {δ : Fin M → ℝ}
    {L : Bins.Layout (Bins.enumTimes G) δ}
    {rep : ∀ b, ℕ → Fin (L.sizes b) → Fin (L.sizes b)}
    {α : Fin M → Fin M → ℚ} {u : J → ℕ}
    {R : RowPartition ((Bins.plan L α u rep r).kept n (Hpar n) good)
      ((Bins.plan L α u rep r).block (Hpar n)) l}
    {e : Order (Bins.plan L α u rep r) n}
    {x : ∀ i : Fin l, Fin ((Bins.plan L α u rep r).cols (Hpar n) digitRounds (R.id i)).card → ℤ}
    {w : Fin l → ℕ}
local notation "B" => (Bins.plan L α u rep r)
local notation "D" => (GCols.guide n L e)
variable {g : Fin M → Fin q → ℤ} {c : Fin M → G → ℤ} {rank : J → ℕ}
set_option maxHeartbeats 1800000 in
theorem run (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n))
    (hn : 50000≤n) (hf : 70≤U.factor) (hm : M≤n^2) (hl : l≤n^2)
    (hp : J.card≤2*n) (hg : G.card≤12*n)
    (pos : 2≤W) (ww : W≤n) (width : ∀ i, w i≤W)
    (a : Stored s R e x w) (site : PCols.Site n s B e rank) (loc : GCols.Located n s D)
    (ok : Valid B n (Hpar n) (digitDepth n) digitRounds good Subtype.val g c)
    (base : Base n s) (r80 : s.reg 80=W) (r81 : s.reg 81=J.card) (r82 : s.reg 82=G.card) :
    ∃ t≤6400000*n^2, ∃ z, Exec U X Y tape command s t z ∧ Stable s z 79 ∧
      MS.Frame s z (329*n^5) (3*n^5) ∧
      (∀ j, Code z W (330*n^5+j.val*W) (pivot R e x j)) ∧
      ∀ j, Code z W (331*n^5+j.val*W) (gap R e x j) := by
  have sp := space U hn hf pos ww
  have sq := sp.low
  have mid := sp.mid
  have high := sp.high
  have read := pivot_entry a hl width hm site ok
  obtain ⟨t,ht,v,ev,sv,fv,piv⟩ := scan_run U X Y tape sp base true (pivot R e x)
    (by change J.card≤12*n;omega) read r80 r81
  have old : Before s v n := fun j h => fv _ (Or.inl h) (Or.inl (by change j<330*n^5;omega))
  have lim : G.card≤n^2 := by omega
  have entries (i : Fin G.card) : Entry v n W false i.val (gap R e x i) :=
    (gap_entry a hl width lim loc i).move sp (i.isLt.trans_le lim) old
  obtain ⟨k,hk,z,ez,sz,fz,gapout⟩ := scan_run U X Y (dropTape tape t) sp (PJ.base_keep base sv)
    false (gap R e x) hg entries ((sv _ (by decide)).trans r80) ((sv _ (by decide)).trans r82)
  refine ⟨t+k,by omega,z,.seq ev ez,fun j hj => (sz _ hj).trans (sv _ hj),?_,?_,gapout⟩
  · intro j hj
    rw [fz _ (by unfold scratch;omega) (by change j<331*n^5 ∨ 331*n^5+n^4≤j;omega),
        fv _ (by unfold scratch;omega) (by change j<330*n^5 ∨ 330*n^5+n^4≤j;omega)]
  · intro j i hi
    have hj : j.val<J.card := j.isLt
    have endp := (output_range sp true (by omega : j.val<n^2)).2
    change 330*n^5+j.val*W+W≤330*n^5+n^4 at endp
    exact (fz _ (by unfold scratch;omega) (Or.inl (by change _<331*n^5;omega))).trans (piv j i hi)

end XYSort.RAM.Restore.Local
end

-- Solutions.RestoreReady
section
namespace XYSort.RAM.Restore
set_option exponentiation.threshold 1100
open MS Endpt Request Gap Gap.OpMap Cross Signed Blocks PCols Finset Cut.Columns Filter
open scoped Classical
noncomputable section
variable {n M K l q k d g H B : ℕ} {s z a : Data} {U : Program} {P Q : Fin M → IndexPair n}
theorem Produced.before (h : Produced P Q a z) (hn : 120000000≤n)
    (f : MS.Frame s a (329*n^5) (5*n^5)) : Produced P Q s z := by
  obtain ⟨frame,x,y,pos,inj,len,loss,sample,base,r50,r43,out,ready⟩ := h
  have low := Nat.pow_le_pow_right (by omega : 0<n) (by decide : 4≤5)
  have high : 334*n^5≤n^6 := by rw [pow_succ' n 5];exact Nat.mul_le_mul_right _ (by omega)
  have sq : n^2≤n^5 := Nat.pow_le_pow_right (by omega) (by decide)
  have sample' (j : ℕ) (hj : j<sampleLength n) : z.mem (1+4*n^2+j)=s.mem (1+4*n^2+j) := by
    have := sampleLength_le (by omega : 2≤n)
    have : 0<n^2 := by positivity
    exact (sample j hj).trans (f _ (by omega))
  exact ⟨fun i hi => (frame _ hi).trans (f _ (by omega)),x,y,pos,inj,len,loss,sample',
    base,r50,r43,out,fun b => ⟨pos,inj,len,loss,sample',base,(ready b).out,b⟩⟩

structure Launch (s : Data) (n q k g B N : ℕ) : Prop where
  base : Base n s
  r160 : s.reg 160=q
  r161 : s.reg 161=k
  r162 : s.reg 162=g
  r163 : s.reg 163=B
  r168 : s.reg 168=ell n
  r172 : s.reg 172=N

theorem transfer {N : ℕ} {C : Config} {T : Matrix (Fin q) (Fin k) ℤ} {D : ℤ}
    (room : C.Room n q k g N) (frame : MS.Frame s z (329*n^5) (5*n^5))
    (mat : FP.Rect s C.Q (312*n^5) (k*C.Q) C.Q T)
    (det : FP.Code s C.Q (300*n^5+k*C.Q) D) :
    FP.Rect z C.Q (312*n^5) (k*C.Q) C.Q T ∧ FP.Code z C.Q (300*n^5+k*C.Q) D := by
  have d := room.dCap
  have m := room.tCap
  refine ⟨?_,FP.code_move det frame (.inl (by omega))⟩
  intro i j
  have le := PJ.GP.cell_end i j (312*n^5) C.Q
  exact FP.code_move (mat i j) frame (.inl (by omega))

end
end XYSort.RAM.Restore
end

-- Solutions.RestoreAssemble
section
namespace XYSort.RAM.Restore
open MS Endpt Request Gap Gap.OpMap Cross Signed Blocks PCols Finset Cut.Columns
open scoped Classical
noncomputable section
variable {n M K l r H B : ℕ} {s : Data} {tag : Fin M → Fin (matchingCount n)}
  {P Q : Fin M → IndexPair n} {D : HeavyData n M K} {T : RoundTape n} {hp : 0<n}
  {F good : Finset (Fin M)} {A : Plan M F}
  {R : RowPartition (A.kept n (Hpar n) good) (A.block (Hpar n)) l}
  {e : Order A n}
  {x : ∀ i : Fin l, Fin (A.cols (Hpar n) digitRounds (R.id i)).card → ℤ}
  {w : Fin l → ℕ}
local notation "q₀" => (Finset.card (sources D T))
local notation "g₀" => matrixRows tag P Q D T hp
local notation "c₀" => compactGaps P Q (transforms tag P Q D T hp) F
local notation "H₀" => physical n A c₀ R e
local notation "C₀" => (cfg H n B)
set_option maxHeartbeats 3000000 in
theorem assemble_run (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n))
    (big : Large H n) (hf : 70≤U.factor) (fac : Fast.factor H≤U.factor+1)
    (src : q₀≤sourceLimit n) (gap : F.card≤12*n)
    (height : ratioHeight n q₀+2≤B) (limit : B≤n^3)
    (args : Launch s n q₀ A.P.card F.card B A.N)
    (code : Dual.Compiled s tag P Q (Dual.fullMap tag P Q D T hp (Bins.enumTimes F)))
    (mass : ∀ i, Forest.mass (transforms tag P Q D T hp i) ≤ n^4)
    (valid : Valid A n (Hpar n) (digitDepth n) digitRounds good Subtype.val g₀ c₀)
    (hcount : q₀+Fintype.card F<n^50)
    (hg : ∀ t ∈ good, Forest.mass (g₀ t)≤n^4)
    (hc : ∀ t ∈ good, Forest.mass (c₀ t)≤n^4)
    (hs : ∀ t ∈ good, ∀ i : F, c₀ t i≠0 → i.val≤t)
    (loss : M-good.card≤2*groupLoss n (matchingCount n))
    (budget : ∑ i,w i≤111000000*n*ell n)
    (le : (∑ i, ((H₀).errors x i).card)≤M/Hpar n)
    (bits : ∀ i, (w i : ℝ)≤(n:ℝ)^(53/100:ℝ))
    (mat : FP.Rect s B (312*n^5) (A.P.card*B) B (kernel g₀ A.P))
    (det : FP.Code s B (300*n^5+A.P.card*B) (den g₀ A.P))
    (hx : ∀ i j, FP.Fits (w i) (x i j)) (core : Cmd)
    (spec : ∀ (τ : ℕ → Fin (radix U n)) (a : Data), a.mem=s.mem → 50000≤n →
      q₀≤2*n → A.P.card≤2*n → 2≤(C₀).W → (C₀).W≤n → (∀ i,w i≤(C₀).W) → Base n a →
      a.reg 80=(C₀).W → a.reg 81=A.P.card → a.reg 82=F.card → a.reg 172=A.N → a.reg 168=ell n →
      ∃ t≤10000000*n^2, ∃ z, Exec U X Y τ core a t z ∧ Stable a z 79 ∧
        MS.Frame a z (329*n^5) (5*n^5) ∧
        (∀ j, FP.Code z (C₀).W (330*n^5+j.val*(C₀).W) (Local.pivot R e x j)) ∧
        (∀ j, FP.Code z (C₀).W (331*n^5+j.val*(C₀).W) (Local.gap R e x j)) ∧
        (∀ j, z.mem (332*n^5+j.val)=Local.pivotShift R w j) ∧
        ∀ j, z.mem (333*n^5+j.val)=Local.gapShift R w j) :
    ∃ t≤5200020000000*n^2, ∃ z, Exec U X Y tape (assemble H core) s t z ∧ Produced P Q s z := by
  have hn := big.big
  have hJ : A.P.card≤q₀ := valid.basis.size
  obtain ⟨room,ww,time⟩ := big.all U hf fac _ _ _ B src hJ gap (by omega) limit
  have hq := room.shape.2.1
  have prec := big.prec _ B src
  obtain ⟨ta,ha,a,ea,sa,ma,aa,a80,a81,a82⟩ := setup_run U X Y tape s room args.base ww
    args.r160 args.r161 args.r162 args.r163 args.r168
  have width (i : Fin l) : w i≤(C₀).W := by have := prec _ (bits i);omega
  let τ := dropTape tape ta
  obtain ⟨tb,hb,b,eb,sb,fb,vec,gv,vs,gs⟩ :=
    spec τ a ma (by omega) hq (hJ.trans hq) room.hw ww width (PJ.base_keep args.base sa)
      a80 a81 a82 ((sa _ (by decide)).trans args.r172) aa.r168
  have frame : MS.Frame s b (329*n^5) (5*n^5) := fun i hi => (fb _ hi).trans (congrFun ma _)
  obtain ⟨mb,db⟩ := transfer room frame mat det
  obtain ⟨tz,hz,z,ez,out⟩ := finish_run U X Y (dropTape τ tb) room ww time
    (PJ.base_keep (PJ.base_keep args.base sa) sb) (aa.move (higher sb (by decide)))
    (code.move (by omega) (fun i _ hi => frame i (.inl (by omega)))) mass valid hcount hg hc hs loss
    hx budget le prec height bits mb db vec gv vs gs
  have small := Nat.le_self_pow (by decide : 2≠0) n
  exact ⟨ta+(tb+tz),by omega,z,.seq ea (.seq eb ez),out.before hn frame⟩

end
end XYSort.RAM.Restore
end

-- Solutions.LocalShiftData
section
namespace XYSort.RAM.Restore.Local.Step
open MS Blocks Finset
variable {n m W Q i j N b : ℕ} {s z : Data} {C : Finset ℕ} {r w : ℕ → ℕ}
def charge (d b v : ℕ) := (if b≤d then 0 else v) + (if 0<d ∧ d≤b then v else 0)

def row (C : Finset ℕ) (w : ℕ → ℕ) (b j : ℕ) := charge (blockNo C j) b (w j)

theorem formula (l : ℕ) (r w : ℕ → ℕ) (C : Finset ℕ) (N b : ℕ) :
    b*(100*l) + (∑ i∈range b,r i) + (∑ j∈range N,row C w b j) =
      shift l r (blockWeight N C w) b := by
  have key := shift_prefix l r (blockWeight N C w) b
  rw [blockWeight,sum_binWeight,sum_binWeight,sum_filter,sum_filter,binWeight,sum_filter] at key
  have eq : (∑ j ∈ range N, row C w b j) + (∑ j ∈ range N, if blockNo C j=0 then w j else 0) =
      (∑ j ∈ range N, if blockNo C j∈range b then w j else 0) +
      (∑ j ∈ range N, if blockNo C j∈range (b+1) then w j else 0) := by
    rw [←sum_add_distrib,←sum_add_distrib]
    refine sum_congr rfl ?_
    intro j _
    simp only [row,charge,mem_range]
    split_ifs <;> omega
  unfold blockWeight
  omega

theorem log_le (n : ℕ) : ell n ≤ 2*n :=
  (Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr (Nat.lt_two_pow_self.le)

def Width (s : Data) (n i v : ℕ) :=
  (s.mem (328*n^5+i)=0 ∧ v=12) ∨
    ∃ u a, u<n^2 ∧ a≤n ∧ s.mem (328*n^5+i)=u+1 ∧ s.mem (326*n^5+u)=a ∧ v=12+a

structure Source (s : Data) (n N : ℕ) (C : Finset ℕ) (r w : ℕ → ℕ) : Prop where
  len : N≤12*n
  cut : C.card≤N
  weights : ∀ j<N, s.mem (230*n^5+j)=w j
  ids : ∀ j<N, s.mem (243*n^5+j)=blockNo C j
  widths : ∀ j<C.card, Width s n j (r j)
  total : (∑ j∈range N,w j) ≤ 26*n^2

theorem Source.move (h : Source s n N C r w) (sp : Space n W Q)
    (eq : Before s z n) : Source z n N C r w := by
  have := h.len
  obtain ⟨_,_,_,_,_,_,_⟩ := sp
  have := h.cut
  refine ⟨h.len,h.cut,fun j hj => (eq _ (by omega)).trans (h.weights j hj),
    fun j hj => (eq _ (by omega)).trans (h.ids _ hj),?_,h.total⟩
  intro j hj
  rcases h.widths _ hj with ⟨e,v⟩|⟨u,a,l,g,e,p,v⟩
  · exact Or.inl ⟨(eq _ (by omega)).trans e,v⟩
  exact Or.inr ⟨u,a,l,g,(eq _ (by omega)).trans e,(eq _ (by omega)).trans p,v⟩

theorem Source.bound (h : Source s n N C r w) (sp : Space n W Q)
    (hb : b≤C.card) :
    b*(100*ell n) + (∑ i∈range b,r i) + (∑ j∈range N,row C w b j)<Q := by
  have bnd := hb.trans (h.cut.trans h.len)
  have le₁ := Nat.mul_le_mul bnd (Nat.mul_le_mul_left 100 (log_le n))
  rw [show 12*n*(100*(2*n))=2400*n^2 by ring] at le₁
  have le₂ : (∑ i∈range b,r i) ≤ (12*n)*(12+n) := by
    refine (sum_le_sum (g:=fun _ => 12+n) ?_).trans ?_
    · intro i hi
      rcases h.widths _ ((mem_range.mp hi).trans_le hb) with ⟨_,e⟩|⟨_,_,_,_,_,_,_⟩ <;> omega
    · rw [sum_const,card_range,smul_eq_mul];exact Nat.mul_le_mul_right _ bnd
  rw [show 12*n*(12+n)=144*n+12*n^2 by ring] at le₂
  have le₃ : (∑ j∈range N,row C w b j) ≤ 2*(26*n^2) := by
    apply le_trans _ (Nat.mul_le_mul_left _ h.total)
    rw [mul_sum]
    refine sum_le_sum ?_
    intro i _
    unfold row charge;split_ifs <;> omega
  obtain ⟨_,_,_,_,_,_,_⟩ := sp
  omega

variable {M l q : ℕ} {G good : Finset (Fin M)} {A : Plan M G}
    {R : RowPartition (A.kept n (Hpar n) good) (A.block (Hpar n)) l}
    {e : Cut.Columns.Order A n} {rank : A.P → ℕ}
    {x : ∀ i : Fin l, Fin (A.cols (Hpar n) digitRounds (R.id i)).card → ℤ}
    {wd : Fin l → ℕ} {g : Fin M → Fin q → ℤ} {c : Fin M → G → ℤ}
theorem source (stored : Stored s R e x wd) (site : PCols.Site n s A e rank)
    (ok : Valid A n (Hpar n) (digitDepth n) digitRounds good Subtype.val g c)
    (hn : 0<n) (hl : l≤n^2) (hq : q≤2*n) (len : A.N≤12*n)
    (width : ∀ i, wd i≤n) (weights : ∀ j<A.N, s.mem (230*n^5+j)=A.W j) :
    Source s n A.N (A.cuts (Hpar n)) (widthAt R wd) A.W := by
  refine ⟨len,A.cuts_card _,weights,site.id,?_,?_⟩
  · intro b hb
    by_cases h : ∃ i,R.id i=b
    · obtain ⟨i,rfl⟩ := h
      exact Or.inr ⟨i.val,wd i,i.isLt.trans_le hl,width i,stored.find i,stored.width i,
        widthAt_hit R wd i⟩
    exact Or.inl ⟨stored.empty b hb.le h,widthAt_miss R wd b h⟩
  · have := log_le n
    have le := Nat.mul_le_mul hq (show 5*ell n+3≤13*n by omega)
    rw [show 2*n*(13*n)=26*n^2 by ring] at le
    exact ok.weights.trans le

end XYSort.RAM.Restore.Local.Step
end

-- Solutions.LocalShiftLoop
section
namespace XYSort.RAM.Restore.Local.Step
open MS Finset
variable {n W Q k m a : ℕ} {s z : Data}
def Keep (s z : Data) := ∀ j, j<2 ∨ j=9 ∨ 21<j ∧ j≠65 ∧ j≠68 → z.reg j=s.reg j

def StepKeep (s z : Data) := ∀ j, j<2 ∨ j=9 ∨ 21<j ∧ j≠65 → z.reg j=s.reg j

theorem Keep.trans {u} (h : Keep s u) (g : Keep u z) : Keep s z :=
  fun j hj => (g _ hj).trans (h _ hj)

theorem Keep.base (h : Keep s z) (b : Base n s) : Base n z :=
  ⟨(h _ (by decide)).trans b.1,(h _ (by decide)).trans b.2.1,(h _ (by decide)).trans b.2.2⟩

variable (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n))
set_option maxHeartbeats 1300000 in
theorem fold_run (k : ℕ) (body : Cmd) (cost : ℕ → ℕ)
    (base : Base n s) (len : s.reg k=m) (hk : 21<k ∧ k≠65 ∧ k≠68)
    (big : 1+m<radix U n) (init : s.reg 65=a%radix U n)
    (step : ∀ i<m, ∀ (w : Data) (τ : ℕ → Fin (radix U n)),
      Keep s w → w.mem=s.mem → w.reg 68=1+i → w.reg 65<radix U n →
      ∃ t≤25, ∃ z, Exec U X Y τ body w t z ∧ StepKeep w z ∧ z.mem=w.mem ∧
        z.reg 65=(w.reg 65+cost i)%radix U n) :
    ∃ t≤28*m+3, ∃ z, Exec U X Y tape (fold k body) s t z ∧ Keep s z ∧ z.mem=s.mem ∧
      z.reg 65=(a+∑ i∈range m, cost i)%radix U n := by
  let start := s.write (radix U n) 68 1
  let I (j : ℕ) (v : Data) := Keep s v ∧ v.mem=s.mem ∧
    v.reg 65=(a+∑ i∈range j, cost i)%radix U n
  have first : I 0 start :=
    ⟨fun j h => if_neg (show j≠68 by omega),rfl,by rw [range_zero,sum_empty,add_zero];exact init⟩
  obtain ⟨u,z,ez,_,hu,_,_,_,out⟩ := exec_range_bounds (cur:=68) (last:=k) (one:=1)
    (base:=1) (m:=m) U X Y (dropTape tape 1) start body I (fun _ => 0) (fun _ => 25)
    (by omega) (by decide) (by omega) big
    (by simp [start,Data.write,Nat.mod_eq_of_lt (by omega : 1<radix U n)])
    (by rw [first.1 _ (by omega),len];omega) (first.1.base base).2.1 first (by
      intro i hi v τ idx stop one inv
      obtain ⟨t,ht,y,ey,sy,my,c⟩ := step i hi v τ inv.1 inv.2.1 idx (by rw [inv.2.2];exact Nat.mod_lt _ (by omega))
      refine ⟨t,y,ey,Nat.zero_le _,ht,(sy _ (by decide)).trans idx,(sy _ (by omega)).trans stop,
        (sy _ (by decide)).trans one,
        fun j h => Eq.trans (if_neg (show j≠68 by omega)) ((sy _ (by omega)).trans (inv.1 _ h)),
        my.trans inv.2.1,?_⟩
      change y.reg 65=_
      rw [c,inv.2.2,Nat.mod_add_mod,sum_range_succ,add_assoc])
  rw [rangeCost_const] at hu
  exact ⟨1+u,by omega,z,.seq (.prim (.const 68 1)) ez,out⟩

end XYSort.RAM.Restore.Local.Step
end

-- Solutions.LocalShiftSteps
section
namespace XYSort.RAM.Restore.Local.Step
open MS Finset
variable {n W Q k m a b d w i v : ℕ} {s z : Data}
variable (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n))
set_option maxHeartbeats 1100000 in
theorem width_run (sp : Space n W (radix U n)) (hi : i<n^2)
    (r1 : s.reg 1=1) (r61 : s.reg 61=326*n^5) (r62 : s.reg 62=328*n^5)
    (cur : s.reg 68=1+i) (read : Width s n i v) :
    ∃ t≤25, ∃ z, Exec U X Y tape widthCmd s t z ∧ StepKeep s z ∧ z.mem=s.mem ∧
      z.reg 65=(s.reg 65+v)%radix U n := by
  obtain ⟨_,_,_,_,_,_,_⟩ := sp
  have size : s.mem (328*n^5+i) < radix U n := by
    rcases read with ⟨_,_⟩|⟨u,a,_,_,_,_,_⟩ <;> omega
  let y := calculate U X Y tape s widths
  have ey : Exec U X Y tape (straight widths) s 5 y := straight_exec U X Y widths _ _
  have sy : StepKeep s y := by
    intro j hj
    simp only [y,widths,calculate,Prim.eval,Data.write,if_neg (show j≠4 by omega),
      if_neg (show j≠65 by omega),if_neg (show j≠3 by omega)]
  have reg : y.reg 4=s.mem (328*n^5+i) ∧ y.reg 65=(s.reg 65+12)%radix U n := by
    simp (config:={decide:=true}) only [y,widths,calculate,Prim.eval,Data.write,Op.eval,if_true,if_false,
      r1,r62,cur,Cut.dec (by omega : i<radix U n),Nat.mod_eq_of_lt (by omega : 328*n^5+i<radix U n),
      Nat.mod_eq_of_lt size,Nat.mod_eq_of_lt (by omega : 12<radix U n),and_self]
  have one := (sy _ (by decide)).trans r1
  rcases read with ⟨_,e⟩|⟨u,a,hu,ha,eq,len,e⟩
  · exact ⟨7,by decide,y,.seq ey (.ifFalse (by omega) .skip),sy,rfl,by rw [e];exact reg.2⟩
  have src := (sy _ (by decide)).trans r61
  have h := reg.1.trans eq
  refine ⟨10,by decide,_,.seq ey (.ifTrue (by omega) (straight_exec U X Y addWidth _ _)),?_,rfl,?_⟩
  · intro j hj
    simp only [addWidth,calculate,Prim.eval,Data.write,if_neg (show j≠4 by omega),
      if_neg (show j≠65 by omega)]
    exact sy j hj
  · have l : y.mem (326*n^5+u)=a := len
    simp (config:={decide:=true}) only [addWidth,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,h,one,src,reg.2,e,show u+1=1+u by omega,Cut.dec (by omega : u<radix U n),
      Nat.mod_eq_of_lt (by omega : 326*n^5+u<radix U n),l,
      Nat.mod_eq_of_lt (by omega : a<radix U n),Nat.mod_add_mod]
    rw [add_assoc]

theorem charge_run (r1 : s.reg 1=1) (r60 : s.reg 60=b) (r3 : s.reg 3=d)
    (r4 : s.reg 4=w) (small : s.reg 65<radix U n) :
    ∃ t≤10, ∃ z, Exec U X Y tape chargeCmd s t z ∧ StepKeep s z ∧ z.mem=s.mem ∧
      z.reg 65=(s.reg 65+charge d b w)%radix U n := by
  let a := s.write (radix U n) 65 (s.reg 65+s.reg 4)
  have ka : StepKeep s a := fun j h => if_neg (show j≠65 by omega)
  have ea : ∃ t≤3, ∃ z, Exec U X Y tape first s t z ∧ StepKeep s z ∧ z.mem=s.mem ∧
      z.reg 1=1 ∧ z.reg 3=d ∧ z.reg 4=w ∧
      z.reg 65=(s.reg 65+(if b≤d then 0 else w))%radix U n := by
    by_cases h : b≤d
    · exact ⟨1,by decide,s,.ifTrue (by omega) .skip,fun _ _ => rfl,rfl,r1,r3,r4,
        by rw [if_pos h,add_zero,Nat.mod_eq_of_lt small]⟩
    exact ⟨3,by decide,a,.ifFalse (by omega) (.prim _),ka,rfl,r1,r3,r4,
      by rw [if_neg h,←r4];rfl⟩
  obtain ⟨t,ht,z,ez,kz,mz,one,r3',r4',sum⟩ := ea
  have r60' := (kz _ (by decide)).trans r60
  have done : (s.reg 65+charge d b w)%radix U n=
      (z.reg 65+(if 0<d ∧ d≤b then w else 0))%radix U n := by
    rw [sum,Nat.mod_add_mod,charge,add_assoc]
  rw [done]
  by_cases p : 1≤d
  · by_cases le : d≤b
    · refine ⟨t+3,by omega,_,.seq ez (.ifTrue (by omega) (.ifTrue (by omega) (.prim (.bin 65 .add 65 4)))),
        fun j h => Eq.trans (if_neg (show j≠65 by omega)) (kz _ h),mz,?_⟩
      rw [if_pos ⟨p,le⟩,←r4'];rfl
    exact ⟨t+3,by omega,z,.seq ez (.ifTrue (by omega) (.ifFalse (by omega) .skip)),kz,mz,
      by rw [if_neg (by omega),add_zero,sum,Nat.mod_mod]⟩
  exact ⟨t+2,by omega,z,.seq ez (.ifFalse (by omega) .skip),kz,mz,
    by rw [if_neg (by omega),add_zero,sum,Nat.mod_mod]⟩

set_option maxHeartbeats 950000 in
theorem weight_run (sp : Space n W (radix U n)) (hi : i<n^2)
    (hd : d<n^2) (hw : w≤26*n^2)
    (r1 : s.reg 1=1) (r60 : s.reg 60=b) (r63 : s.reg 63=243*n^5) (r64 : s.reg 64=230*n^5)
    (cur : s.reg 68=1+i) (id : s.mem (243*n^5+i)=d) (wt : s.mem (230*n^5+i)=w)
    (small : s.reg 65<radix U n) :
    ∃ t≤25, ∃ z, Exec U X Y tape weightCmd s t z ∧ StepKeep s z ∧ z.mem=s.mem ∧
      z.reg 65=(s.reg 65+charge d b w)%radix U n := by
  obtain ⟨_,_,_,_,_,_,_⟩ := sp
  let y := calculate U X Y tape s load
  have ey : Exec U X Y tape (straight load) s 5 y := straight_exec U X Y load _ _
  have sy : Stable s y 21 := by
    intro j hj
    simp only [y,load,calculate,Prim.eval,Data.write,if_neg (show j≠4 by omega),
      if_neg (show j≠2 by omega),if_neg (show j≠3 by omega)]
  have reg : y.reg 3=d ∧ y.reg 4=w := by
    simp (config:={decide:=true}) only [y,load,calculate,Prim.eval,Data.write,Op.eval,if_true,if_false,
      r1,r63,r64,cur,Cut.dec (by omega : i<radix U n),Nat.mod_eq_of_lt (by omega : 243*n^5+i<radix U n),
      Nat.mod_eq_of_lt (by omega : 230*n^5+i<radix U n),id,wt,
      Nat.mod_eq_of_lt (by omega : w<radix U n),Nat.mod_eq_of_lt (by omega : d<radix U n),and_self]
  obtain ⟨u,hu,z,ez,sz,mz,val⟩ := charge_run U X Y (dropTape tape 5)
    ((sy _ (by decide)).trans r1) ((sy _ (by decide)).trans r60) reg.1 reg.2 small
  exact ⟨5+u,by omega,z,.seq ey ez,fun j h => (sz _ h).trans (sy _ (by omega)),mz,val⟩

end XYSort.RAM.Restore.Local.Step
end

-- Solutions.LocalShiftBoth
section
namespace XYSort.RAM.Restore.Local.Step
open MS Blocks Finset
variable {n W b N d : ℕ} {s z : Data} {C : Finset ℕ} {r w : ℕ → ℕ}
structure Regs (n N b d : ℕ) (s : Data) : Prop where
  base : Base n s
  block : s.reg 60=b
  width : s.reg 61=326*n^5
  ptr : s.reg 62=328*n^5
  ids : s.reg 63=243*n^5
  weights : s.reg 64=230*n^5
  out : s.reg 66=d
  len : s.reg 172=N

theorem Regs.move (h : Regs n N b d s) (k : Keep s z) : Regs n N b d z :=
  ⟨k.base h.base,(k _ (by decide)).trans h.block,(k _ (by decide)).trans h.width,
    (k _ (by decide)).trans h.ptr,(k _ (by decide)).trans h.ids,(k _ (by decide)).trans h.weights,
    (k _ (by decide)).trans h.out,(k _ (by decide)).trans h.len⟩

variable (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n))
set_option maxHeartbeats 1500000 in
theorem both_run (sp : Space n W (radix U n)) (src : Source s n N C r w)
    (reg : Regs n N b d s) (hb : b≤C.card) (start : s.reg 65=(b*(100*ell n))%radix U n) :
    ∃ t≤672*n+6, ∃ z, Exec U X Y tape both s t z ∧ Keep s z ∧ z.mem=s.mem ∧
      z.reg 65=shift (ell n) r (blockWeight N C w) b := by
  have h₁ := hb.trans src.cut
  have h₂ := src.len
  have h₃ := sp.low
  have bound : 1+N<radix U n := by obtain ⟨_,_,_,_,_,_,_⟩ := sp;omega
  obtain ⟨t,ht,v,ev,sv,mv,acc⟩ := fold_run U X Y tape 60 widthCmd r reg.base reg.block
    (by decide) (by omega) start (by
      intro i hi a τ ka ma idx _
      have ra := reg.move ka
      have read : Width a n i (r i) := (src.move sp (fun j _ => congrFun ma j)).widths _
        (hi.trans_le hb)
      exact width_run U X Y τ sp (by omega : i<n^2) ra.base.2.1 ra.width ra.ptr idx read)
  have rv := reg.move sv
  obtain ⟨u,hu,z,ez,sz,mz,val⟩ := fold_run U X Y (dropTape tape t) 172 weightCmd
    (row C w b) rv.base rv.len (by decide) bound acc (by
      intro i hi a τ ka ma idx small
      have ra := rv.move ka
      have read : Source a n N C r w := src.move sp (fun j _ => congrFun (ma.trans mv) j)
      have le : w i≤26*n^2 :=
        (single_le_sum (f:=w) (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)).trans src.total
      have lt : i<n^2 := by omega
      exact weight_run U X Y τ sp lt ((Cut.number_bound _ _).trans_lt lt) le
        ra.base.2.1 ra.block ra.ids ra.weights idx (read.ids i hi) (read.weights i hi) small)
  rw [Nat.mod_eq_of_lt (src.bound sp hb),formula] at val
  exact ⟨t+u,by omega,z,.seq ev ez,sv.trans sz,mz.trans mv,val⟩

theorem write_run (sp : Space n W (radix U n)) (src : Source s n N C r w)
    (reg : Regs n N b d s) (hb : b≤C.card) (start : s.reg 65=(b*(100*ell n))%radix U n) :
    ∃ t≤672*n+7, ∃ z, Exec U X Y tape write s t z ∧ Stable s z 68 ∧
      ∀ i, z.mem i=if i=d then shift (ell n) r (blockWeight N C w) b else s.mem i := by
  obtain ⟨t,ht,v,ev,sv,mv,val⟩ := both_run U X Y tape sp src reg hb start
  refine ⟨t+1,by omega,_,.seq ev (.prim (.store 66 65)),
    fun j hj => sv j (by omega),?_⟩
  intro i
  change (if i=v.reg 66 then v.reg 65 else v.mem i)=_
  rw [(reg.move sv).out,val,mv]

end XYSort.RAM.Restore.Local.Step
end

-- Solutions.LocalShiftHead
section
namespace XYSort.RAM.Restore.Local.Step
open MS Blocks Finset
variable {n W j a N u : ℕ} {s z : Data} {C : Finset ℕ} {r w : ℕ → ℕ} {mode : Bool}
def baseAt (n : ℕ) (mode : Bool) := (if mode then 332 else 333)*n^5

variable (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n))
set_option maxHeartbeats 1400000 in
theorem prepare_run (sp : Space n W (radix U n)) (head : Head s n W j u a mode)
    (hj : j<n^2) (ha : a<n^2) (id : s.mem (243*n^5+a)=blockNo C a)
    (cur : s.reg 69=1+j) (count : s.reg 172=N) (log : s.reg 168=ell n) :
    ∃ z, Exec U X Y tape (straight (prepare mode)) s 17 z ∧ Stable s z 68 ∧ z.mem=s.mem ∧
      Regs n N (blockNo C a) (baseAt n mode+j) z ∧
      z.reg 65=(blockNo C a*(100*ell n))%radix U n := by
  obtain ⟨_,_,_,_,_,_,_⟩ := sp
  have word (x : ℕ) (h : x≤2500) : x<radix U n := by omega
  have addr (x : ℕ) (h : x≤333) : x*n^5<radix U n :=
    (Nat.mul_le_mul_right (n^5) h).trans_lt (by omega)
  have base : (if mode then 332 else 333)≤333 := by split <;> decide
  have addr' : (if mode then 332 else 333)*n^5+j<radix U n := by split <;> omega
  have := Cut.number_bound C a
  refine ⟨_,straight_exec U X Y (prepare mode) tape s,?_,rfl,
    ⟨head.base,?_,?_,?_,?_,?_,?_,count⟩,?_⟩
  · intro i hi
    simp only [prepare,calculate,Prim.eval,Data.write,
      if_neg (show i≠4 by omega),
      if_neg (show i≠60 by omega),
      if_neg (show i≠61 by omega),
      if_neg (show i≠62 by omega),
      if_neg (show i≠63 by omega),
      if_neg (show i≠64 by omega),
      if_neg (show i≠65 by omega),
      if_neg (show i≠66 by omega)]
  all_goals
    simp (config:={decide:=true}) only [prepare,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,cur,count,log,head.pow,head.base.2.1,head.bin,id,Cut.dec (by omega : j<radix U n),
      Nat.mod_eq_of_lt (by omega : 243*n^5+a<radix U n),Nat.mod_eq_of_lt (by omega : blockNo C a<radix U n),
      Nat.mod_eq_of_lt (word 243 (by decide)),Nat.mod_eq_of_lt (addr 243 (by decide)),
      Nat.mod_eq_of_lt (word 326 (by decide)),Nat.mod_eq_of_lt (addr 326 (by decide)),
      Nat.mod_eq_of_lt (word 328 (by decide)),Nat.mod_eq_of_lt (addr 328 (by decide)),
      Nat.mod_eq_of_lt (word 230 (by decide)),Nat.mod_eq_of_lt (addr 230 (by decide)),
      Nat.mod_eq_of_lt (word 100 (by decide)),Nat.mul_mod_mod,baseAt,
      Nat.mod_eq_of_lt (word _ (base.trans (by decide))),Nat.mod_eq_of_lt (addr _ base),
      Nat.mod_eq_of_lt addr']

theorem one_run (sp : Space n W (radix U n)) (base : Base n s)
    (src : Source s n N C r w) (count : s.reg 172=N) (log : s.reg 168=ell n)
    (hj : j<n^2) (ha : a<N)
    (idx : s.reg 69=1+j) (bits : s.reg 80=W)
    (loc : ∃ u<n^2, IndexAt s n mode j u a) :
    ∃ t≤672*n+46, ∃ z, Exec U X Y tape (one mode) s t z ∧ Stable s z 68 ∧
      ∀ i, z.mem i=if i=baseAt n mode+j then binShift (ell n) N C r w a else s.mem i := by
  obtain ⟨u,hu,read⟩ := loc
  have lim := sp.low
  have hn := src.len
  have le : a<n^2 := by omega
  obtain ⟨t,ht,v,ev,sv,mv,head⟩ := index_run U X Y tape sp base hj hu le read idx bits
  let τ := dropTape tape t
  obtain ⟨b,eb,sb,mb,reg,start⟩ := prepare_run U X Y τ sp head hj le
    ((congrFun mv _).trans (src.ids a ha)) ((sv _ (by decide)).trans idx)
    ((sv _ (by decide)).trans count) ((sv _ (by decide)).trans log)
  have mem := mb.trans mv
  obtain ⟨k,hk,z,ez,sz,out⟩ := write_run U X Y (dropTape τ 17) sp
    (src.move (z:=b) sp (fun _ _ => congrFun mem _)) reg (blockNo_le _ _) start
  exact ⟨t+(17+k),by omega,z,.seq ev (.seq eb ez),fun j h => (sz _ h).trans
    ((sb _ h).trans (sv _ h)),fun i => by rw [out,mem];rfl⟩

end XYSort.RAM.Restore.Local.Step
end

-- Solutions.LocalShiftScan
section
namespace XYSort.RAM.Restore.Local.Step
open MS Blocks Finset
variable {n W j a N m Q u : ℕ} {s z : Data} {C : Finset ℕ} {r w : ℕ → ℕ} {mode : Bool}
theorem index_move (sp : Space n W Q) (hj : j<n^2) (old : Before s z n)
    (loc : ∃ u<n^2, IndexAt s n mode j u a) :
    ∃ u<n^2, IndexAt z n mode j u a := by
  obtain ⟨u,hu,entry⟩ := loc
  obtain ⟨_,_,_,_,_,_,_⟩ := sp
  refine ⟨u,hu,?_⟩
  cases mode
  · exact ⟨entry.1,(old _ (by omega)).trans entry.2⟩
  obtain ⟨t,ht,ev,rank,bin⟩ := entry
  exact ⟨t,ht,(old _ (by unfold PJ.listBase;omega)).trans ev,(old _ (by omega)).trans rank,
    (old _ (by omega)).trans bin⟩

variable (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n))
set_option maxHeartbeats 1400000 in
theorem scan_run (sp : Space n W (radix U n)) (base : Base n s)
    (src : Source s n N C r w) (count : s.reg 172=N) (log : s.reg 168=ell n)
    (mode : Bool) (vals : Fin m → ℕ) (len : m≤12*n)
    (read : ∀ i : Fin m, ∃ a<N, (∃ u<n^2, IndexAt s n mode i.val u a) ∧
      binShift (ell n) N C r w a=vals i)
    (bits : s.reg 80=W) (num : s.reg (if mode then 81 else 82)=m) :
    ∃ u≤10000*n^2, ∃ z, Exec U X Y tape (scan mode) s u z ∧ Stable s z 79 ∧
      MS.Frame s z (baseAt n mode) m ∧ ∀ i, z.mem (baseAt n mode+i.val)=vals i := by
  let out := baseAt n mode
  let J (k : ℕ) (mem : ℕ → ℕ) := MS.Frame s ⟨s.reg,mem⟩ out m ∧
    ∀ i : Fin m, i.val<k → mem (out+i.val)=vals i
  have lim : m≤n^2 := by have := sp.low;omega
  have b : 332*n^5≤out := by unfold out baseAt;split <;> omega
  have big : 1+m<radix U n := by obtain ⟨_,_,_,_,_,_,_⟩ := sp;omega
  have init : J 0 s.mem := ⟨fun _ _ => rfl,fun i h => by omega⟩
  obtain ⟨t,ht,z,ez,sz,res⟩ := GCols.loop_run (j:=69) U X Y tape (fun j => 79<j)
    (one mode) (fun _ : Fin m => 672*n+46) base num
    (by split <;> decide) (by decide) (by split <;> decide) (by decide) (by split <;> decide)
    big J init (by
      intro i a tau sa idx prev
      have old : Before s a n := fun _ h => prev.1 _ (Or.inl (by omega))
      have hi := i.isLt.trans_le lim
      obtain ⟨b,hb,loc,hval⟩ := read i
      obtain ⟨u,hu,v,ev,sv,mv⟩ := one_run U X Y tau sp (sa.base base) (src.move sp old)
        ((sa _ (by decide)).trans count) ((sa _ (by decide)).trans log) hi hb idx
        ((sa _ (by decide)).trans bits) (index_move sp hi old loc)
      have wr : ∀ j, v.mem j=if j=out+i.val then vals i else a.mem j := by rw [←hval];exact mv
      refine ⟨u,hu,v,ev,fun j hj => sv _ (by omega),(sv _ (by decide)).trans idx,?_,?_⟩
      · intro j hj
        exact (wr j).trans ((if_neg (by omega)).trans (prev.1 _ hj))
      · intro l hl
        rw [wr]
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hl) with h|h
        · rw [if_neg (by omega)];exact prev.2 _ h
        rw [Fin.ext h,if_pos rfl])
  refine ⟨t,?_,z,ez,fun j hj => sz _ (by omega),res.1,fun i => res.2 i i.isLt⟩
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at ht
  have lo := sp.low
  have hn := sp.large
  have bound := Nat.mul_le_mul_right (672*n+46) len
  rw [show 12*n*(672*n+46)=8064*n^2+552*n by ring] at bound
  omega

end XYSort.RAM.Restore.Local.Step
end

-- Solutions.LocalExecute
section
namespace XYSort.RAM.Restore.Local
open MS FP Blocks Finset Cut.Columns
open scoped Classical
variable {n W r q : ℕ} {s : Data}
variable {M l : ℕ} {G J good : Finset (Fin M)} {δ : Fin M → ℝ}
    {L : Bins.Layout (Bins.enumTimes G) δ}
    {rep : ∀ b, ℕ → Fin (L.sizes b) → Fin (L.sizes b)}
    {α : Fin M → Fin M → ℚ} {u : J → ℕ}
    {R : RowPartition ((Bins.plan L α u rep r).kept n (Hpar n) good)
      ((Bins.plan L α u rep r).block (Hpar n)) l}
    {e : Order (Bins.plan L α u rep r) n}
    {x : ∀ i : Fin l, Fin ((Bins.plan L α u rep r).cols (Hpar n) digitRounds (R.id i)).card → ℤ}
    {w : Fin l → ℕ}
local notation "B" => (Bins.plan L α u rep r)
local notation "D" => (GCols.guide n L e)
variable {g : Fin M → Fin q → ℤ} {c : Fin M → G → ℤ} {rank : J → ℕ}
theorem gap_index (w : Fin l → ℕ) (loc : GCols.Located n s D) (lim : G.card≤n^2)
    (i : Fin G.card) : ∃ a<L.N, (∃ t<n^2, IndexAt s n false i.val t a) ∧
      atBin R w a=gapShift R w i := by
  obtain ⟨⟨b,j⟩,rfl⟩ := L.at_rank i
  let h := L.rank b j
  let X : Listed L.sizes := ⟨b,j⟩
  have eq : (B).e.symm (G.orderIsoOfFin rfl h)=X := (B).e.symm_apply_eq.mpr rfl
  refine ⟨L.idx h,L.lt h,⟨h.val,h.isLt.trans_le lim,rfl,loc.bins h⟩,?_⟩
  unfold gapShift atBin
  erw [eq]
  have id : L.idx h=b.val := L.at_bin b j
  rw [id];rfl

set_option maxHeartbeats 2400000 in
theorem execute (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n))
    (hn : 50000≤n) (hf : 70≤U.factor) (hm : M≤n^2) (hl : l≤n^2) (hq : q≤2*n)
    (hp : J.card≤2*n) (hg : G.card≤12*n)
    (pos : 2≤W) (ww : W≤n) (width : ∀ i, w i≤W)
    (a : Stored s R e x w) (site : PCols.Site n s B e rank) (loc : GCols.Located n s D)
    (ok : Valid B n (Hpar n) (digitDepth n) digitRounds good Subtype.val g c)
    (base : Base n s) (r80 : s.reg 80=W) (r81 : s.reg 81=J.card) (r82 : s.reg 82=G.card)
    (count : s.reg 172=L.N) (log : s.reg 168=ell n)
    (weights : ∀ j<L.N, s.mem (230*n^5+j)=(B).W j) :
    ∃ t≤10000000*n^2, ∃ z, Exec U X Y tape full s t z ∧ Stable s z 79 ∧
      MS.Frame s z (329*n^5) (5*n^5) ∧
      (∀ j, Code z W (330*n^5+j.val*W) (pivot R e x j)) ∧
      (∀ j, Code z W (331*n^5+j.val*W) (gap R e x j)) ∧
      (∀ j, z.mem (332*n^5+j.val)=pivotShift R w j) ∧
      ∀ j, z.mem (333*n^5+j.val)=gapShift R w j := by
  have sp := space U hn hf pos ww
  have sq := sp.low
  have mid := sp.mid
  have high := sp.high
  have le : G.card≤n^2 := by omega
  have src := Step.source a site ok (by omega) hl hq (L.size.trans hg)
    (fun i => (width i).trans ww) weights
  obtain ⟨t,ht,v,ev,sv,fv,piv,gapv⟩ := run U X Y tape hn hf hm hl hp hg pos ww width
    a site loc ok base r80 r81 r82
  have old : Before s v n := fun j h => fv _ (Or.inl h)
  have idx (i : Fin (B).P.card) : ∃ b<L.N, (∃ t<n^2, IndexAt v n true i.val t b) ∧
      atBin R w b=pivotShift R w i := by
    let u := (B).P.orderIsoOfFin rfl i
    have hb := ok.rowBin _ (ok.basis.subset u.property)
    have hi : i.val<J.card := i.isLt
    refine ⟨(B).bin u.val,hb,Step.index_move sp (by omega : i.val<n^2) old ?_,rfl⟩
    exact ⟨rank u,site.num _,u.val.val,u.val.isLt.trans_le hm,site.piv.list i,site.pos u,site.bins _⟩
  let tau := dropTape tape t
  obtain ⟨k,hk,y,ey,sy,fy,vs⟩ := Step.scan_run U X Y tau sp (PJ.base_keep base sv)
    (src.move sp old) ((sv _ (by decide)).trans count) ((sv _ (by decide)).trans log)
    true (pivotShift R w) (by change J.card≤12*n;omega) idx
    ((sv _ (by decide)).trans r80) ((sv _ (by decide)).trans r81)
  change MS.Frame v y (332*n^5) J.card at fy
  have old' : Before s y n := fun j h => (fy _ (Or.inl (by omega))).trans (old _ h)
  have entries (i : Fin G.card) : ∃ b<L.N, (∃ t<n^2, IndexAt y n false i.val t b) ∧
      atBin R w b=gapShift R w i := by
    obtain ⟨b,hb,read,eq⟩ := gap_index (R:=R) w loc le i
    exact ⟨b,hb,Step.index_move sp (i.isLt.trans_le le) old' read,eq⟩
  have keep : Stable s y 79 := fun j h => (sy _ h).trans (sv _ h)
  obtain ⟨u,hu,z,ez,sz,fz,gs⟩ := Step.scan_run U X Y (dropTape tau k) sp
    (PJ.base_keep base keep) (src.move sp old') ((keep _ (by decide)).trans count)
    ((keep _ (by decide)).trans log) false (gapShift R w) hg entries
    ((keep _ (by decide)).trans r80) ((keep _ (by decide)).trans r82)
  change MS.Frame y z (333*n^5) G.card at fz
  have mem : MS.Frame v z (332*n^5) (2*n^5) :=
    fun i h => (fz _ (by omega)).trans (fy _ (by omega))
  refine ⟨t+(k+u),by omega,z,.seq ev (.seq ey ez),
    fun j h => (sz _ h).trans (keep _ h),?_,?_,?_,?_,gs⟩
  · intro i h; rw [mem _ (by omega),fv _ (by omega)]
  · intro j
    have hj : j.val<J.card := j.isLt
    have bound := (output_range sp true (by omega : j.val<n^2)).2
    change 330*n^5+j.val*W+W≤330*n^5+n^4 at bound
    exact code_move (piv j) mem (Or.inl (by omega))
  · intro j
    have bound := (output_range sp false (j.isLt.trans_le le)).2
    change 331*n^5+j.val*W+W≤331*n^5+n^4 at bound
    exact code_move (gapv j) mem (Or.inl (by omega))
  · intro j
    have hj : j.val<J.card := j.isLt
    exact (fz _ (Or.inl (by omega))).trans (vs j)

end XYSort.RAM.Restore.Local
end

-- Solutions.RestoreComplete
section
namespace XYSort.RAM.Restore
open MS Endpt Request Gap Gap.OpMap Cross Signed Blocks PCols Finset Cut.Columns
open scoped Classical
noncomputable section
variable {n M K l r H B : ℕ} {s : Data} {tag : Fin M → Fin (matchingCount n)}
  {P Q : Fin M → IndexPair n} {D : HeavyData n M K} {T : RoundTape n} {hp : 0<n}
  {F good J : Finset (Fin M)} {δ : Fin M → ℝ} {L : Bins.Layout (Bins.enumTimes F) δ}
  {α : Fin M → Fin M → ℚ} {u : J → ℕ}
  {rep : ∀ b, ℕ → Fin (L.sizes b) → Fin (L.sizes b)}
  {R : RowPartition ((Bins.plan L α u rep r).kept n (Hpar n) good)
      ((Bins.plan L α u rep r).block (Hpar n)) l}
  {e : Order (Bins.plan L α u rep r) n}
  {x : ∀ i : Fin l, Fin ((Bins.plan L α u rep r).cols (Hpar n) digitRounds (R.id i)).card → ℤ}
  {w : Fin l → ℕ} {rank : J → ℕ}
local notation "q₀" => (Finset.card (sources D T))
local notation "g₀" => matrixRows tag P Q D T hp
local notation "c₀" => compactGaps P Q (transforms tag P Q D T hp) F
local notation "A₀" => (Bins.plan L α u rep r)
local notation "H₀" => physical n A₀ c₀ R e
local notation "C₀" => (cfg H n B)
theorem Local.Stored.same {a : Data} (h : Local.Stored s R e x w) (eq : a.mem=s.mem) :
    Local.Stored a R e x w := by
  refine ⟨?_,fun i => (congrFun eq _).trans (h.width i),fun i => (congrFun eq _).trans (h.find i),
    fun b hb absent => (congrFun eq _).trans (h.empty b hb absent),h.fits,h.pos⟩
  intro i
  dsimp only
  rw [eq]
  obtain ⟨low,high,code⟩ := h.ptr i
  exact ⟨low,high,fun j t ht => (congrFun eq _).trans (code j t ht)⟩

theorem loc_same {a : Data} (h : GCols.Located n s (GCols.guide n L e)) (eq : a.mem=s.mem) :
    GCols.Located n a (GCols.guide n L e) :=
  ⟨fun i => (congrFun eq _).trans (h.bins i),h.bin,
   fun i => (congrFun eq _).trans (h.id i),h.block,
   fun i => (congrFun eq _).trans (h.record i),
   fun i t ht => (congrFun eq _).trans (h.ptr i t ht),
   fun i t ht => (congrFun eq _).trans (h.num i t ht),h.col⟩

set_option maxHeartbeats 3000000 in
theorem complete_run (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n))
    (big : Large H n) (hf : 70≤U.factor) (fac : Fast.factor H≤U.factor+1)
    (src : q₀≤sourceLimit n) (gap : F.card≤12*n) (hm : M≤n^2) (hl : l≤n^2)
    (height : ratioHeight n q₀+2≤B) (limit : B≤n^3)
    (args : Launch s n q₀ J.card F.card B L.N)
    (code : Dual.Compiled s tag P Q (Dual.fullMap tag P Q D T hp (Bins.enumTimes F)))
    (mass : ∀ i, Forest.mass (transforms tag P Q D T hp i) ≤ n^4)
    (valid : Valid A₀ n (Hpar n) (digitDepth n) digitRounds good Subtype.val g₀ c₀)
    (hcount : q₀+Fintype.card F<n^50)
    (hg : ∀ t ∈ good, Forest.mass (g₀ t)≤n^4)
    (hc : ∀ t ∈ good, Forest.mass (c₀ t)≤n^4)
    (hs : ∀ t ∈ good, ∀ i : F, c₀ t i≠0 → i.val≤t)
    (loss : M-good.card≤2*groupLoss n (matchingCount n))
    (budget : ∑ i,w i≤111000000*n*ell n)
    (le : (∑ i, ((H₀).errors x i).card)≤M/Hpar n)
    (bits : ∀ i, (w i : ℝ)≤(n:ℝ)^(53/100:ℝ))
    (mat : FP.Rect s B (312*n^5) (J.card*B) B (kernel g₀ J))
    (det : FP.Code s B (300*n^5+J.card*B) (den g₀ J))
    (store : Local.Stored s R e x w) (site : PCols.Site n s A₀ e rank)
    (loc : GCols.Located n s (GCols.guide n L e))
    (weights : ∀ j<L.N, s.mem (230*n^5+j)=(A₀).W j) :
    ∃ t≤5200020000000*n^2, ∃ z, Exec U X Y tape (complete H) s t z ∧ Produced P Q s z := by
  refine assemble_run (A:=A₀) (R:=R) (e:=e) (x:=x) (w:=w) (B:=B) (s:=s) (P:=P)
    (Q:=Q) (tag:=tag) (D:=D) (T:=T) (hp:=hp) (H:=H) (n:=n) (good:=good) (F:=F)
    U X Y tape big hf fac src gap height limit args code mass valid hcount hg hc hs loss budget le
    bits mat det store.fits Local.full ?_
  intro τ a ma hn hq hj pos ww width ba a80 a81 a82 a172 a168
  exact Local.execute (L:=L) (r:=r) (u:=u) (α:=α) (rep:=rep) (R:=R) (e:=e) (x:=x) (w:=w)
    (rank:=rank) (n:=n) (good:=good) (G:=F) (g:=g₀) (c:=c₀)
    U X Y τ hn hf hm hl hq hj gap pos ww width (store.same ma)
    (site.move (by omega) hm (fun i _ _ => congrFun ma i) (fun i _ _ => congrFun ma i))
    (loc_same loc ma) valid ba a80 a81 a82 a172 a168 (fun j hj => (congrFun ma _).trans (weights j hj))

end
end XYSort.RAM.Restore
end

-- Solutions.AfterBlocks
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
open Cut Cut.Columns
local notation "A₀" => (selectedPlan tag P Q D T hp G J α L)
local notation "F₀" => (goodRows tag P Q D T hp)
local notation "C₀" => (compactGaps P Q (transforms tag P Q D T hp) (G∪J))
variable {l : ℕ} {rowsPart : RowPartition (((selectedPlan tag P Q D T hp G J α L)).kept n (Hpar n) (goodRows tag P Q D T hp)) (((selectedPlan tag P Q D T hp G J α L)).block (Hpar n)) l}
    {e : Order (selectedPlan tag P Q D T hp G J α L) n} {y : (physical n (selectedPlan tag P Q D T hp G J α L) (compactGaps P Q (transforms tag P Q D T hp) (G∪J)) rowsPart e).Tape n}
local notation "D₀" => (physical n A₀ C₀ rowsPart e)
local notation "g₀" => (matrixRows tag P Q D T hp)
local notation "q₀" => (Finset.card (sources D T))
set_option quotPrecheck false in
local notation "r₀" => (fun j : J => Fin.val (Cut.Columns.pidx (show J⊆G∪J from subset_union_right) j))
local notation "m₀" => (PCols.model n A₀ C₀ rowsPart e y r₀)
local notation "f₀" => (G∪J)
local notation "dbl₀" => (Dual.fullMap tag P Q D T hp (Bins.enumTimes f₀))
local notation "view₀" => (GCols.model (α:=α) (w:=formWeights tag P Q D T hp J)
  (rep:=reps n L) (r:=chosenPeriod n L (formWeights tag P Q D T hp J) F₀)
  n L C₀ rowsPart e y tag P Q dbl₀)
local notation "wid₀" => (fullWidth S H n q₀ J.card)
local notation "live₀" => (fun i => AllBlocks.active A₀ n (rowsPart.id i))
local notation "ker₀" => (PCols.kernel g₀ J)
local notation "den₀" => (PCols.den g₀ J)
variable {h : Sampled S H s v tag P Q D T hp G J α L rowsPart e y}
theorem fromRestored {out res : Data} (hn : 5000≤n)
    (low : AllBlocks.Low n z out) (prod : Restore.Produced P Q out res) :
    Delivered P Q z res := by
  obtain ⟨_,a,b,nonneg,inj,bound,loss,keep,base,r50,r43,arr,_⟩ := prod
  refine ⟨a,b,nonneg,inj,bound,loss,?_,base,r50,r43,arr⟩
  intro i hi
  have := sampleLength_le (show 2≤n by omega)
  obtain ⟨h1,h2,h3,h4,_⟩ := cap_powers hn
  exact (keep i hi).trans (low _ (by omega))

theorem Post.savedKernel (p : Post h z) {out : Data}
    (hn : 5000≤n) (low : AllBlocks.Low n z out) :
    FP.Rect out wid₀ (312*n^5) (J.card*wid₀) wid₀ ker₀ ∧
    FP.Code out wid₀ (300*n^5+J.card*wid₀) den₀ ∧ wid₀≤n^3 := by
  obtain ⟨h1,h2,h3,h4,_⟩ := cap_powers hn
  have size := p.areas
  have room := p.room
  rw [Nat.succ_mul] at room
  refine ⟨PCols.rect_move _ _ p.kernel ?_,?_,by omega⟩
  · intro i _ hi;exact low _ (by omega)
  · intro j hj
    exact (low _ (by omega)).trans (p.denominator j hj)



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
open Cut Cut.Columns
local notation "A₀" => (selectedPlan tag P Q D T hp G J α L)
local notation "F₀" => (goodRows tag P Q D T hp)
local notation "C₀" => (compactGaps P Q (transforms tag P Q D T hp) (G∪J))
variable {l : ℕ} {rowsPart : RowPartition (((selectedPlan tag P Q D T hp G J α L)).kept n (Hpar n) (goodRows tag P Q D T hp)) (((selectedPlan tag P Q D T hp G J α L)).block (Hpar n)) l}
    {e : Order (selectedPlan tag P Q D T hp G J α L) n} {y : (physical n (selectedPlan tag P Q D T hp G J α L) (compactGaps P Q (transforms tag P Q D T hp) (G∪J)) rowsPart e).Tape n}
local notation "D₀" => (physical n A₀ C₀ rowsPart e)
local notation "g₀" => (matrixRows tag P Q D T hp)
local notation "q₀" => (Finset.card (sources D T))
set_option quotPrecheck false in
local notation "r₀" => (fun j : J => Fin.val (Cut.Columns.pidx (show J⊆G∪J from subset_union_right) j))
local notation "m₀" => (PCols.model n A₀ C₀ rowsPart e y r₀)
local notation "f₀" => (G∪J)
local notation "dbl₀" => (Dual.fullMap tag P Q D T hp (Bins.enumTimes f₀))
local notation "view₀" => (GCols.model (α:=α) (w:=formWeights tag P Q D T hp J)
  (rep:=reps n L) (r:=chosenPeriod n L (formWeights tag P Q D T hp J) F₀)
  n L C₀ rowsPart e y tag P Q dbl₀)
local notation "wid₀" => (fullWidth S H n q₀ J.card)
local notation "live₀" => (fun i => AllBlocks.active A₀ n (rowsPart.id i))
local notation "ker₀" => (PCols.kernel g₀ J)
local notation "den₀" => (PCols.den g₀ J)
variable {h : Sampled S H s v tag P Q D T hp G J α L rowsPart e y}
set_option maxHeartbeats 2800000 in
theorem solution (p : Post h z) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n))
    (ph : Supported S H n U) (big : Restore.Large H n) (fac : Fast.factor H≤U.factor+1)
    (hm : M≤n^2) {out : Data} {x : (D₀).Assignment} {w : Fin l → ℕ}
    (low : AllBlocks.Low n z out)
    (fin : AllBlocks.Final n q₀ J.card (f₀).card wid₀ (A₀).N out)
    (tab : AllBlocks.Table n D₀ rowsPart.id out x w)
    (meet : (D₀).meets n x y) :
    ∃ t≤5200020000000*n^2, ∃ res, Exec U X Y tape (Restore.complete H) out t res ∧
      Delivered P Q z res := by
  have hn := ph.toPhase.big
  have dim := p.sys.inputCount.le.trans ph.few
  have gaps := p.sys.gapCount
  obtain ⟨sq,cube,step,high,_⟩ := cap_powers hn
  obtain ⟨mat,det,lim⟩ := p.savedKernel hn low
  have sp : GCols.Space n (f₀).card q₀ (n^10) (radix U n) :=
    GCols.space U hn ph.toPhase.factor (by omega)
  have args : Restore.Launch out n q₀ J.card (f₀).card wid₀ L.N :=
    ⟨fin.base,fin.dim,fin.piv,fin.gaps,fin.wide,fin.log,fin.bins⟩
  have code : Dual.Compiled out tag P Q dbl₀ :=
    p.files.map.move (by omega) (fun j _ hj => low _ (by omega))
  have site : PCols.Site n out A₀ e r₀ :=
    p.site.move hn hm (fun j _ hj => low _ (by omega)) (fun j _ hj => low _ (by omega))
  have loc : GCols.Located n out (GCols.guide n L e) :=
    p.files.loc.move sp (fun j _ hj => low _ (by omega))
  have weights (j : ℕ) (hj : j<L.N) : out.mem (230*n^5+j)=(A₀).W j := by
    have bn : L.N≤14*n := p.span
    exact (low _ (by omega)).trans (p.weights j hj)
  have store : Restore.Local.Stored out rowsPart e x w := by
    refine ⟨tab.ptrs,tab.width,tab.find,?_,tab.fits,tab.pos⟩
    intro b hb absent
    have := (hb.trans ((A₀).cuts_card _)).trans p.span
    exact tab.empty b (by omega) absent
  obtain ⟨t,ht,res,exec,prod⟩ := Restore.complete_run
    (tag:=tag) (P:=P) (Q:=Q) (T:=T) (D:=D) (hp:=hp) (F:=f₀) (good:=F₀)
    (J:=J) (L:=L) (α:=α) (u:=formWeights tag P Q D T hp J) (rep:=reps n L)
    (r:=chosenPeriod n L (formWeights tag P Q D T hp J) F₀) (R:=rowsPart) (e:=e)
    (x:=x) (w:=w) (rank:=r₀) U X Y tape big ph.toPhase.factor fac p.sys.inputCount.le gaps hm
    h.bounds.num p.width lim args code p.sys.formulaMass p.val p.sys.size
    (fun i hi => (Nat.le_add_right _ _).trans (p.mass i hi))
    (fun i hi => (Nat.le_add_left _ _).trans (p.mass i hi))
    p.sys.causal p.sys.loss tab.total (h.gen x meet) tab.each mat det store site loc weights
  exact ⟨t,ht,res,exec,fromRestored hn low prod⟩
end
end
