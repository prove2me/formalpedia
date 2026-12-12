-- Prove2me | solution 1 for PvsNP.Correlation.adaptive_affine_tests_with_lp_leaves
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-12T07:02:45.185025+00:00
-- url     : https://prove2.me/submissions/4859ed77-788c-47aa-adac-cf96d0d41299

import Mathlib
set_option autoImplicit false

/-!
# Adaptive affine tests with LP leaves for correlation optimization

Shifted copies eliminate one entire batch of tests at a time. The
remaining optimization is exact near the origin in the smaller cost
space. Exposing a vertex there gives one feasible point of the final
linear program which realizes that vertex's evaluation throughout the
neighborhood. The disjoint-pair cover and its counting bound follow
Kaibel and Weltge, arXiv:1307.3543. All steps are proved in this file.
-/

noncomputable section
namespace PvsNP.GapIndependentSlack
abbrev Bits (n : ℕ) := Fin n → Bool
abbrev Point (n : ℕ) := Fin n → Fin n → ℝ

abbrev Row (n : ℕ) := { a : Bits n // ∃ i, a i = true }

variable {n : ℕ}

def bit (b : Bool) : ℝ := if b then 1 else 0

def codes (a : Bits n) : Fin n → ℝ := fun i => bit (a i)

def overlap (x : Fin n → ℝ) (b : Bits n) : ℝ := ∑ i, x i * codes b i

def vertex (b : Bits n) : Point n := fun i j => codes b i * codes b j

/-- Pair with the normal 2 diag(a) - aaᵀ. -/
def objective (a : Bits n) : Point n →ₗ[ℝ] ℝ where
  toFun X := 2 * (∑ i, codes a i * X i i) -
    ∑ i, ∑ j, codes a i * codes a j * X i j
  map_add' X Y := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
  map_smul' r X := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    simp only [mul_left_comm _ r, ← Finset.mul_sum, ← mul_sub]

lemma ordinary_slack (a b : Bits n) :
    1 - objective a (vertex b) = (1 - overlap (codes a) b)^2 := by
  change 1 - (2 * (∑ i, codes a i * vertex b i i) -
    ∑ i, ∑ j, codes a i * codes a j * vertex b i j) = _
  have diag : (∑ i, codes a i * vertex b i i) = overlap (codes a) b := by
    apply Finset.sum_congr rfl
    intro i _
    cases h : b i <;> simp [vertex,codes,bit,h]
  have bil : (∑ i, ∑ j, codes a i * codes a j * vertex b i j) =
      overlap (codes a) b * overlap (codes a) b := by
    unfold overlap
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    unfold vertex
    ring
  rw [diag,bil]
  ring

theorem ordinary_support (a : Row n) :
    (∀ b, objective a.val (vertex b) ≤ 1) ∧ ∃ b, objective a.val (vertex b) = 1 := by
  constructor
  · intro b
    exact sub_nonneg.mp ((ordinary_slack a.val b).symm ▸ sq_nonneg (1 - overlap (codes a.val) b) :
      0 ≤ 1 - objective a.val (vertex b))
  · obtain ⟨i,hi⟩ := a.property
    let b : Bits n := fun j => decide (j = i)
    have h : overlap (codes a.val) b = 1 := by
      simp [overlap,codes,bit,b,hi, mul_ite]
    refine ⟨b,?_⟩
    have eq := ordinary_slack a.val b
    rw [h] at eq
    linarith

end PvsNP.GapIndependentSlack
end

noncomputable section
namespace PvsNP.GapIndependentMask
theorem dominate {ι : Type} [Finite ι] (u v : ι → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ i, u i ≠ 0 → |v i| < C * |u i| := by
  obtain ⟨A,bd⟩ := (Set.finite_range fun i => |v i| / |u i|).bddAbove
  refine ⟨max 0 A + 1, by positivity, fun i nz => ?_⟩
  apply (div_lt_iff₀ (abs_pos.mpr nz)).mp
  exact lt_of_le_of_lt ((bd (Set.mem_range_self i)).trans (le_max_right _ _))
    (lt_add_one _)

end PvsNP.GapIndependentMask
end

noncomputable section
namespace PvsNP.GapIndependentCover
open GapIndependentSlack
/-- A disjoint pair is encoded by its ternary word. One puts the coordinate
in the left set, two puts it in the right, zero puts it in neither. -/
abbrev Pair (m : ℕ) := Fin m → Fin 3
variable {m h r s : ℕ}

def left (x : Pair m) : Bits m := fun i => decide (x i = 1)
def right (x : Pair m) : Bits m := fun i => decide (x i = 2)

def crossings (x y : Pair m) : ℝ := overlap (codes (left x)) (right y)

lemma crossings_self (x : Pair m) : crossings x x = 0 := by
  unfold crossings overlap
  apply Finset.sum_eq_zero
  intro i _
  by_cases h : x i = 1 <;> simp [codes,bit,left,right,h]

def put (a : Fin 3) (x : Pair m) : Pair (m+1) :=
  Fin.cons (α := fun _ => Fin 3) a x

lemma crossings_put (a b : Fin 3) (x y : Pair m) :
    crossings (put a x) (put b y) = (if a = 1 ∧ b = 2 then 1 else 0) + crossings x y := by
  unfold crossings overlap
  rw [Fin.sum_univ_succ]
  simp [put,left,right,codes,bit,ite_and]
  split_ifs <;> rfl

def Valid (P : Pair m → Prop) : Prop :=
  ∀ x y, P x → P y → crossings x y ≠ 1

open scoped Classical in
def count (P : Pair m → Prop) : ℕ := ∑ x, if P x then 1 else 0

private lemma split_count (P : Pair (m+1) → Prop) :
    count P = count (fun x => P (put 0 x)) + count (fun x => P (put 1 x)) +
      count (fun x => P (put 2 x)) := by
  classical
  let e : Fin 3 × Pair m ≃ Pair (m+1) := Fin.consEquiv (fun _ => Fin 3)
  have eq := Fintype.sum_equiv e (fun p => if P (put p.1 p.2) then 1 else 0)
    (fun y => if P y then (1:ℕ) else 0) (fun _ => rfl)
  unfold count
  rw [← eq,Fintype.sum_prod_type,Fin.sum_univ_three]

theorem valid_count (P : Pair m → Prop) (ok : Valid P) : count P ≤ 2^m := by
  classical
  induction m with
  | zero =>
    unfold count
    rw [Fintype.sum_unique]
    split <;> norm_num
  | succ m ih =>
    let A := fun x : Pair m => P (put 0 x)
    let B := fun x : Pair m => P (put 1 x)
    let C := fun x : Pair m => P (put 2 x)
    have apart (x : Pair m) (hb : B x) (hc : C x) : False := by
      exact ok _ _ hb hc (by simp [crossings_put,crossings_self])
    have first : Valid (fun x => A x ∨ B x) := by
      intro x y hx hy
      rcases hx with hx|hx <;> rcases hy with hy|hy <;>
        simpa only [crossings_put,show (0 : Fin 3) ≠ 1 by decide,
          show (0 : Fin 3) ≠ 2 by decide,show (1 : Fin 3) ≠ 2 by decide,
          false_and,and_false,if_false,zero_add] using ok _ _ hx hy
    have second : Valid (fun x => A x ∨ C x) := by
      intro x y hx hy
      rcases hx with hx|hx <;> rcases hy with hy|hy <;>
        simpa [crossings_put] using ok _ _ hx hy
    calc
      count P = count A + count B + count C := split_count P
      _ ≤ count (fun x => A x ∨ B x) + count (fun x => A x ∨ C x) := by
        unfold count
        simp only [← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro x _
        by_cases a : A x <;> by_cases b : B x <;> by_cases c : C x <;>
          first | exact (apart x b c).elim | simp [a,b,c]
      _ ≤ 2^m + 2^m := add_le_add (ih _ first) (ih _ second)
      _ = 2^(m+1) := by rw [pow_succ,mul_two]

/-- A covering must contain at least (3/2)^m sets. -/
theorem cover_bound (P : Fin s → Pair m → Prop)
    (ok : ∀ i, Valid (P i)) (covers : ∀ x, ∃ i, P i x) :
    3^m ≤ s * 2^m := by
  classical
  calc
    3^m = ∑ _x : Pair m, (1:ℕ) := by simp [Pair]
    _ ≤ ∑ x : Pair m, ∑ i : Fin s, if P i x then (1:ℕ) else 0 := by
      apply Finset.sum_le_sum
      intro x _
      obtain ⟨i,hi⟩ := covers x
      have h := Finset.single_le_sum (f := fun j => if P j x then (1:ℕ) else 0)
        (s := Finset.univ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      simpa [hi] using h
    _ = ∑ i : Fin s, count (P i) := Finset.sum_comm
    _ ≤ ∑ _i : Fin s, 2^m := Finset.sum_le_sum (fun i _ => valid_count _ (ok i))
    _ = _ := by simp

def marked (x : Pair m) : Row (m+1) :=
  ⟨Fin.cons (α := fun _ => Bool) true (left x),0,Fin.cons_zero _ _⟩

def payload (y : Pair m) : Bits (m+1) :=
  Fin.cons (α := fun _ => Bool) false (right y)

end PvsNP.GapIndependentCover
end

noncomputable section
namespace PvsNP.GapIndependentLift
open GapIndependentSlack GapIndependentMask GapIndependentCover
open scoped Pointwise

variable {m h r s : ℕ}
variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- Only the s scalar inequalities are counted. The equation may be vector-valued. -/
structure System (E F : Type) [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (s : ℕ) where
  form : Fin s → E →ₗ[ℝ] ℝ
  rhs : Fin s → ℝ
  eqn : E →ₗ[ℝ] F
  target : F

def feasible (S : System E F s) : Set E :=
  {x | S.eqn x = S.target ∧ ∀ i, S.form i x ≤ S.rhs i}

private lemma common_point (S : System E F s) (f : E →ₗ[ℝ] ℝ) (t : ℝ)
    (attained : ∃ x ∈ feasible S, f x = t) (I : Finset (Fin s)) :
    ∃ y ∈ feasible S, f y = t ∧ ∀ i ∈ I,
      (∃ z ∈ feasible S, f z = t ∧ S.form i z < S.rhs i) → S.form i y < S.rhs i := by
  induction I using Finset.induction with
  | empty =>
    obtain ⟨x,hx,eq⟩ := attained
    exact ⟨x,hx,eq,by simp⟩
  | @insert i I _ ih =>
    obtain ⟨y,hy,ty,good⟩ := ih
    by_cases strict : ∃ z ∈ feasible S, f z = t ∧ S.form i z < S.rhs i
    · obtain ⟨z,hz,tz,less⟩ := strict
      let w := (1/2 : ℝ) • (y + z)
      have mid (g : E →ₗ[ℝ] ℝ) : g w = (g y + g z) / 2 := by
        simp only [w,map_smul,map_add,smul_eq_mul]
        ring
      have hw : w ∈ feasible S := by
        constructor
        · simp only [w,map_smul,map_add,hy.1,hz.1]
          module
        · intro j
          rw [mid]
          linarith [hy.2 j,hz.2 j]
      refine ⟨w,hw,by rw [mid,ty,tz]; ring,?_⟩
      intro j hj exists'
      rw [mid]
      rcases Finset.mem_insert.mp hj with rfl | old
      · linarith [hy.2 j]
      · linarith [good j old exists',hz.2 j]
    · refine ⟨y,hy,ty,?_⟩
      intro j hj exists'
      rcases Finset.mem_insert.mp hj with rfl | old
      · exact (strict exists').elim
      · exact good j old exists'

/-- A point below the optimum leaves slack in some inequality tight on
the whole maximizing face. -/
theorem separating_inequality (S : System E F s) (f : E →ₗ[ℝ] ℝ) (t : ℝ)
    (valid : ∀ z ∈ feasible S, f z ≤ t)
    (attained : ∃ z ∈ feasible S, f z = t) (x : E) (hx : x ∈ feasible S) (below : f x < t) :
    ∃ i, S.form i x < S.rhs i ∧ ∀ z ∈ feasible S, f z = t → S.form i z = S.rhs i := by
  obtain ⟨y,hy,ty,strict⟩ := common_point S f t attained Finset.univ
  by_contra none
  have transfer (i) (eq : S.form i y = S.rhs i) : S.form i x = S.rhs i := by
    by_contra ne
    apply none
    refine ⟨i,lt_of_le_of_ne (hx.2 i) ne,?_⟩
    intro z hz tz
    by_contra slack
    exact (strict i (Finset.mem_univ _) ⟨z,hz,tz,lt_of_le_of_ne (hz.2 i) slack⟩).ne eq
  obtain ⟨C,pos,big⟩ := dominate (fun i => S.rhs i - S.form i y)
    (fun i => S.form i y - S.form i x)
  let w := y + (1/C : ℝ) • (y - x)
  have step (g : E →ₗ[ℝ] ℝ) : g w = g y + (g y - g x) / C := by
    simp only [w,map_add,map_sub,map_smul,smul_eq_mul,div_eq_mul_inv,one_mul]
    ring
  have hw : w ∈ feasible S := by
    constructor
    · simp only [w,map_add,map_sub,map_smul,hy.1,hx.1,sub_self,smul_zero,add_zero]
    · intro i
      rw [step]
      by_cases equal : S.form i y = S.rhs i
      · rw [equal,transfer i equal,sub_self,zero_div,add_zero]
      have p := sub_pos.mpr (lt_of_le_of_ne (hy.2 i) equal)
      have bound := big i p.ne'
      rw [abs_of_pos p,mul_comm C] at bound
      exact add_le_of_le_sub_left ((div_le_iff₀ pos).mpr
        ((le_abs_self _).trans bound.le))
  have hi := valid w hw
  rw [step,ty] at hi
  exact (lt_add_of_pos_right t (div_pos (sub_pos.mpr below) pos)).not_ge hi

end PvsNP.GapIndependentLift
end

noncomputable section
namespace PvsNP.GapRelu
open GapIndependentSlack GapIndependentMask

abbrev Score (n : ℕ) := Point n →ₗ[ℝ] ℝ
variable {n m h w : ℕ}

def Supports (F : Score n) (v : ℝ) : Prop :=
  (∀ b, F (vertex b) ≤ v) ∧ ∃ b, F (vertex b) = v

def Projects (L : Score n) (π : Point n →ₗ[ℝ] Point m) : Prop :=
  (∀ x, L (vertex x) ≤ 0 ∧ ∃ b, π (vertex x) = vertex b) ∧
  (∀ b, ∃ x, L (vertex x) = 0 ∧ π (vertex x) = vertex b)

def slice (L : Score n) (π : Point n →ₗ[ℝ] Point m) (t : ℝ) (G : Score m) : Score n :=
  t • L + G.comp π

lemma slice_apply (L : Score n) (π : Point n →ₗ[ℝ] Point m) (t : ℝ)
    (G : Score m) (x : Point n) : slice L π t G x = t * L x + G (π x) := rfl

lemma descend {L : Score n} {π : Point n →ₗ[ℝ] Point m} (proj : Projects L π)
    {t v : ℝ} (pos : 0 < t) {G : Score m} (ok : Supports (slice L π t G) v) :
    Supports G v := by
  have bd (b : Bits m) : G (vertex b) ≤ v := by
    obtain ⟨x,z,e⟩ := proj.2 b
    simpa only [slice_apply,z,e,mul_zero,zero_add] using ok.1 x
  obtain ⟨x,eq⟩ := ok.2
  obtain ⟨np,b,e⟩ := proj.1 x
  rw [slice_apply,e] at eq
  exact ⟨bd,b,le_antisymm (bd b) (by linarith [mul_nonpos_of_nonneg_of_nonpos pos.le np])⟩

abbrev Box (n : ℕ) := Finset (Point n × ℝ)
def InBox (U : Box n) (F : Score n) : Prop := ∀ u ∈ U, F u.1 < u.2

lemma small (U : Box n) (zero : InBox U 0) (L : Score n)
    (c a : Fin w → ℝ) : ∃ t : ℝ, 0 < t ∧ InBox U (t • L) ∧
      ∀ i, c i + t * a i = 0 → a i = 0 := by
  let u : (↥U ⊕ Fin w) → ℝ := Sum.elim (fun p => p.val.2) c
  let v : (↥U ⊕ Fin w) → ℝ := Sum.elim (fun p => L p.val.1) a
  obtain ⟨C,pos,big⟩ := dominate u v
  refine ⟨C⁻¹,inv_pos.mpr pos,?_,?_⟩
  · intro p hp
    have bp : 0 < p.2 := zero p hp
    have lt : |L p.1| < C * |p.2| := big (.inl ⟨p,hp⟩) bp.ne'
    rw [abs_of_pos bp] at lt
    exact (inv_mul_lt_iff₀ pos).mpr ((le_abs_self _).trans_lt lt)
  · intro i e
    have eq : a i = -(C * c i) := by
      have q : C⁻¹ * a i = - c i := by linarith
      simpa [← mul_assoc, pos.ne'] using congrArg (fun x => C * x) q
    by_cases z : c i = 0
    · simp [eq,z]
    have lt : |a i| < C * |c i| := big (.inr i) z
    rw [eq,abs_neg,abs_mul,abs_of_pos pos] at lt
    exact (lt_irrefl _ lt).elim

end PvsNP.GapRelu
end

noncomputable section
namespace PvsNP.GapShift
open GapIndependentSlack GapIndependentMask GapRelu

variable {m n q h w : ℕ}

def Anchored (x : Bits m → Bits n) (L : Score n) : Prop :=
  (∀ b, L (vertex b) ≤ 0) ∧ ∀ a, L (vertex (x a)) = 0

def Stuck (x : Bits m → Bits n) (p : Point n) : Prop :=
  ∀ L, Anchored x L → L p = 0

def cell (i j : Fin n) : Score n where
  toFun p := p i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma same_row {x : Bits m → Bits n} {p : Point n} (st : Stuck x p)
    (i j k : Fin n) (eq : ∀ a, x a i = x a j) : p i k = p j k := by
  let L := 2 • cell i j - cell i i - cell j j
  let T := cell i k - cell j k
  have ok : Anchored x L ∧ Anchored x (L + T) := by
    have a (b : Bits n) : L (vertex b) ≤ 0 ∧ (L+T) (vertex b) ≤ 0 := by
      cases hi : b i <;> cases hj : b j <;> cases hk : b k <;>
        norm_num [L,T,cell,vertex,codes,bit,hi,hj,hk,two_smul]
    have b (z : Bits m) :
        L (vertex (x z)) = 0 ∧ (L+T) (vertex (x z)) = 0 := by
      cases hj : x z j <;> norm_num [L,T,cell,vertex,codes,bit,eq,hj,two_smul]
    exact ⟨⟨fun y => (a y).1,fun z => (b z).1⟩,⟨fun y => (a y).2,fun z => (b z).2⟩⟩
  have e := st _ ok.2
  rw [LinearMap.add_apply,st _ ok.1,zero_add] at e
  exact sub_eq_zero.mp e

lemma zero_row {x : Bits m → Bits n} {p : Point n} (st : Stuck x p)
    (i k : Fin n) (eq : ∀ a, x a i = false) : p i k = 0 := by
  have good : Anchored x (-cell i k) := by
    constructor
    · intro b
      cases hi : b i <;> cases hk : b k <;> norm_num [cell,vertex,codes,bit,hi,hk]
    · intro a
      simp [cell,vertex,codes,bit,eq]
  simpa [cell] using st _ good

abbrev Slot (m q h : ℕ) := Fin m ⊕ Fin h × Fin (m+q)
abbrev Key (q h : ℕ) := Fin h → Fin q

def shifted (a : Fin q) (u : Fin (m+q)) (b : Bits m) : Bool :=
  if hp : a.val ≤ u.val ∧ u.val < a.val + m then b ⟨u.val-a.val,by omega⟩ else false

def code (K : Key q h) (b : Bits m) : Slot m q h → Bool
  | .inl i => b i
  | .inr (j,u) => shifted (K j) u b

def put (e : Slot m q h ↪ Fin n) (K : Key q h) (b : Bits m) : Bits n :=
  Function.extend e (code K b) (fun _ => false)

lemma put_at (e : Slot m q h ↪ Fin n) (K : Key q h) (b : Bits m) (i : Slot m q h) :
    put e K b (e i) = code K b i := e.injective.extend_apply _ _ _

def readout (e : Slot m q h ↪ Fin n) : Point n →ₗ[ℝ] Point m where
  toFun p i j := p (e (.inl i)) (e (.inl j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma inject_shift (e : Slot m q h ↪ Fin n) (K N : Key q h) (p : Point n)
    (one : Stuck (put e K) p) (two : Stuck (put e N) p)
    (nz : readout e p ≠ 0) (j : Fin h) : (N j).val ≤ (K j).val := by
  classical
  by_contra! lt
  have existsRow : ∃ i k : Fin m, p (e (.inl i)) (e (.inl k)) ≠ 0 := by
    by_contra! bad
    apply nz
    ext i k
    exact bad i k
  let rows := Finset.univ.filter (fun i : Fin m => ∃ k : Fin m, p (e (.inl i)) (e (.inl k)) ≠ 0)
  have nr : rows.Nonempty := by
    obtain ⟨i,hi⟩ := existsRow
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  let i := rows.min' nr
  obtain ⟨k,hk⟩ := (Finset.mem_filter.mp (Finset.min'_mem rows nr)).2
  let u : Fin (m+q) := ⟨(K j).val + i.val,by omega⟩
  let pos := e (.inr (j,u))
  have eq (a) : put e K a pos = put e K a (e (.inl i)) := by
    rw [put_at,put_at]
    simp [code,shifted,u]
  have ne : p pos (e (.inl k)) ≠ 0 := (same_row one _ _ _ eq).trans_ne hk
  by_cases valid : (N j).val ≤ u.val ∧ u.val < (N j).val + m
  · let r : Fin m := ⟨u.val-(N j).val,by omega⟩
    have back (a) : put e N a pos = put e N a (e (.inl r)) := by
      rw [put_at,put_at]
      simp [code,shifted,valid,r]
    have mem : r ∈ rows := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,k,?_⟩
      exact (same_row two _ _ _ back).symm.trans_ne ne
    have le : i ≤ r := Finset.min'_le rows _ mem
    have le' : i.val ≤ u.val-(N j).val := le
    have : u.val = (K j).val+i.val := rfl
    omega
  · apply ne
    apply zero_row two
    intro a
    rw [put_at]
    simp [code,shifted,valid]

lemma combine (x : Bits m → Bits n) (p : Fin w → Point n)
    (π : Point n →ₗ[ℝ] Point m) (ok : ∀ i, Stuck x (p i) → π (p i) = 0)
    (s : Finset (Fin w)) :
    ∃ L, Anchored x L ∧ ∀ i ∈ s, L (p i) = 0 → π (p i) = 0 := by
  induction s using Finset.induction with
  | empty => exact ⟨0,⟨fun _ => le_rfl, fun _ => rfl⟩,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨L,good,old⟩ := ih
    by_cases new : π (p i) ≠ 0 ∧ L (p i) = 0
    · have bad : ¬Stuck x (p i) := fun st => new.1 (ok _ st)
      unfold Stuck at bad
      push Not at bad
      obtain ⟨T,gt,ne⟩ := bad
      obtain ⟨C,pos,large⟩ := dominate (fun j => L (p j)) (fun j => T (p j))
      refine ⟨C • L + T,⟨?_,?_⟩,?_⟩
      · exact fun y => add_nonpos (mul_nonpos_of_nonneg_of_nonpos pos.le (good.1 y)) (gt.1 y)
      · intro y
        simp only [LinearMap.add_apply,LinearMap.smul_apply,good.2,gt.2,smul_zero,add_zero]
      intro j hj eq
      change C * L (p j) + T (p j) = 0 at eq
      rcases Finset.mem_insert.mp hj with rfl|mem
      · exact (ne (by simpa [new.2] using eq)).elim
      · apply old j mem
        by_contra nz
        have lt := large j nz
        rw [show T (p j) = -(C*L (p j)) by linarith,abs_neg,abs_mul,abs_of_pos pos] at lt
        exact lt_irrefl _ lt
    · refine ⟨L,good,fun j hj eq => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl|mem
      · exact by_contra fun ne => new ⟨ne,eq⟩
      · exact old j mem eq

theorem shifted_project (room : m+h*(m+q) ≤ n) (few : w < q^h) (p : Fin w → Point n) :
    ∃ (L : Score n) (π : Point n →ₗ[ℝ] Point m),
      Projects L π ∧ ∀ i, L (p i) = 0 → π (p i) = 0 := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Slot m q h) ≤ Fintype.card (Fin n) by simpa [Slot] using room)
  have key : ∃ K : Key q h, ∀ i, Stuck (put e K) (p i) → readout e (p i) = 0 := by
    by_contra! bad
    choose f st nz using bad
    have inj : Function.Injective f := by
      intro K N eq
      have other := st N
      rw [← eq] at other
      exact funext fun j => Fin.ext (le_antisymm
        (inject_shift e N K _ other (st K) (nz K) j)
        (inject_shift e K N _ (st K) other (nz K) j))
    have card := Fintype.card_le_of_injective f inj
    simp [Key] at card
    omega
  obtain ⟨K,ok⟩ := key
  obtain ⟨L,good,avoid⟩ := combine _ _ _ ok Finset.univ
  refine ⟨L,readout e,⟨fun x => ⟨good.1 x,fun i => x (e (.inl i)),rfl⟩,?_⟩,
    fun i => avoid i (Finset.mem_univ _)⟩
  intro b
  refine ⟨put e K b,good.2 b,?_⟩
  ext i j
  simp [readout,vertex,codes,put_at,code]

def report (v : ℝ) : Bool := decide (0 < v)

lemma stable (U : Box n) (L : Score n) (π : Point n →ₗ[ℝ] Point m)
    (t : ℝ) (inside : InBox U (t • L)) (z : Fin w → ℝ) (p : Fin w → Point m)
    (fixed : ∀ i, z i = 0 → p i = 0) :
    ∃ V : Box m, InBox V 0 ∧ ∀ G, InBox V G →
      InBox U (slice L π t G) ∧
      ∀ i, report (z i + G (p i)) = report (z i) := by
  classical
  let f := fun q : Point n × ℝ => (π q.1,q.2 - t * L q.1)
  let g := fun i : Fin w => if 0 < z i then (-p i,z i) else (p i,-z i)
  let s := Finset.univ.filter fun i => z i ≠ 0
  refine ⟨U.image f ∪ s.image g,?_,?_⟩
  · intro q hq
    change (0 : ℝ) < q.2
    rcases Finset.mem_union.mp hq with hq|hq
    · obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hq
      exact sub_pos.mpr (inside a ha)
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hq
      rcases lt_or_gt_of_ne (Finset.mem_filter.mp hi).2 with l|r
      · simpa [g,not_lt.mpr l.le] using l
      · simp [g,r]
  · intro G ok
    constructor
    · intro q hq
      have bd : G (π q.1) < q.2 - t * L q.1 :=
        ok _ (Finset.mem_union_left _ (Finset.mem_image_of_mem f hq))
      rw [slice_apply]
      linarith
    · intro i
      by_cases eq : z i = 0
      · simp [fixed i eq,eq]
      have hi : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq⟩
      have bd := ok _ (Finset.mem_union_right _ (Finset.mem_image_of_mem g hi))
      by_cases hz : 0 < z i
      · simp only [g,hz,if_true,map_neg] at bd
        simp [report,hz,show 0 < z i + G (p i) by linarith]
      · simp only [g,hz,if_false] at bd
        simp [report,hz,show ¬0 < z i + G (p i) by linarith]

end PvsNP.GapShift
end

noncomputable section
namespace PvsNP.GapRelu
open GapIndependentSlack GapIndependentMask GapIndependentCover GapIndependentLift
variable {n m d h w s : ℕ}

def expose (b : Bits n) : Score n where
  toFun x := ∑ i, if b i then x i i else -x i i
  map_add' x y := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.add_apply]
    split <;> ring
  map_smul' r x := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    split <;> ring

theorem strict {a b : Bits n} (ne : a ≠ b) :
    expose b (vertex a) < expose b (vertex b) := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp ne
  simp only [expose,LinearMap.coe_mk,AddHom.coe_mk]
  refine Finset.sum_lt_sum (fun i _ => ?_) ⟨j,Finset.mem_univ _,?_⟩
  · cases ha : a i <;> cases hb : b i <;> norm_num [vertex,codes,bit,ha,hb]
  · cases ha : a j <;> cases hb : b j <;>
      first | exact (hj (ha.trans hb.symm)).elim | norm_num [vertex,codes,bit,ha,hb]

theorem around (U : Box n) (zero : InBox U 0) (b : Bits n) :
    ∃ H : Score n, InBox U H ∧ ∀ D : Score n, ∃ t : ℝ, 0 < t ∧
      InBox U (H + t • D) ∧ ∀ a, (H+t • D) (vertex a) ≤ (H+t • D) (vertex b) := by
  classical
  let e : Fin 0 → ℝ := fun _ => 0
  obtain ⟨r,pos,yes,_⟩ := small U zero (expose b) e e
  let H := r • expose b
  refine ⟨H,yes,fun D => ?_⟩
  let f := fun a : Bits n => (vertex a - vertex b,H (vertex b) - H (vertex a))
  let g := fun q : Point n × ℝ => (q.1,q.2 - H q.1)
  let V : Box n := U.image g ∪ (Finset.univ.erase b).image f
  have ok : InBox V 0 := by
    intro q hq
    change (0 : ℝ) < q.2
    rcases Finset.mem_union.mp hq with hq|hq
    · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hq
      exact sub_pos.mpr (yes x hx)
    · obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hq
      exact sub_pos.mpr (mul_lt_mul_of_pos_left (strict (Finset.mem_erase.mp ha).1) pos)
  obtain ⟨t,ht,inside,_⟩ := small V ok D e e
  refine ⟨t,ht,?_,?_⟩
  · intro q hq
    have lt : (t • D) q.1 < q.2 - H q.1 :=
      inside _ (Finset.mem_union_left _ (Finset.mem_image_of_mem g hq))
    rw [LinearMap.add_apply]
    linarith
  · intro a
    by_cases eq : a = b
    · rw [eq]
    have ha := Finset.mem_erase.mpr ⟨eq,Finset.mem_univ a⟩
    have lt : (t • D) (vertex a - vertex b) < H (vertex b) - H (vertex a) :=
      inside _ (Finset.mem_union_right _ (Finset.mem_image_of_mem f ha))
    rw [map_sub] at lt
    simp only [LinearMap.add_apply]
    linarith

variable {E B : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup B] [Module ℝ B]

def Opt (S : System E B s) (l : E →ₗ[ℝ] ℝ) (a v : ℝ) : Prop :=
  (∀ y ∈ feasible S, l y + a ≤ v) ∧ ∃ y ∈ feasible S, l y + a = v

lemma pinned {U : Box n} (zero : InBox U 0) (S : System E B s)
    (l : Score n → E →ₗ[ℝ] ℝ) (a v : Score n → ℝ)
    (ok : ∀ F, InBox U F → Supports F (v F) ∧ Opt S (l F) (a F) (v F))
    (lin : ∀ y ∈ feasible S, ∃ (c : ℝ) (p : Point n),
      ∀ F, InBox U F → l F y + a F = c + F p) (b : Bits n) :
    ∃ y ∈ feasible S, ∀ G, InBox U G → l G y + a G = G (vertex b) := by
  obtain ⟨H,hin,perturb⟩ := around U zero b
  obtain ⟨y,hy,eq⟩ := (ok H hin).2.2
  obtain ⟨c,p,ev⟩ := lin y hy
  rw [ev H hin] at eq
  have hi := (ok H hin).1.1 b
  refine ⟨y,hy,fun G gin => ?_⟩
  rw [ev G gin]
  have side (D : Score n) : D p ≤ D (vertex b) := by
    obtain ⟨t,pos,inside,top⟩ := perturb D
    obtain ⟨x,hx⟩ := (ok _ inside).1.2
    have bd := (ok _ inside).2.1 y hy
    rw [ev _ inside,← hx] at bd
    have lt := bd.trans (top x)
    simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul] at lt
    exact le_of_mul_le_mul_left (by linarith : t * D p ≤ t * D (vertex b)) pos
  have rev : ∀ D : Score n, D (vertex b) ≤ D p := fun D => by simpa using side (-D)
  linarith [side H,rev H,side G,rev G,(ok _ hin).1.1 b,
    show v H ≤ H (vertex b) from by
      obtain ⟨t,_,_,top⟩ := perturb 0
      obtain ⟨x,hx⟩ := (ok _ hin).1.2
      rw [← hx]
      simpa using top x]

lemma basic_bound {U : Box (m+1)} (zero : InBox U 0) (S : System E B s)
    (l : Score (m+1) → E →ₗ[ℝ] ℝ) (a v : Score (m+1) → ℝ)
    (ok : ∀ F, InBox U F → Supports F (v F) ∧ Opt S (l F) (a F) (v F))
    (lin : ∀ y ∈ feasible S, ∃ (c : ℝ) (p : Point (m+1)),
      ∀ F, InBox U F → l F y + a F = c + F p) :
    3^m ≤ s * 2^m := by
  choose y fy eval using fun b : Pair m => pinned zero S l a v ok lin (payload b)
  have scale (x : Pair m) : ∃ t : ℝ, 0 < t ∧ InBox U (t • objective (marked x).val) := by
    let e : Fin 0 → ℝ := fun _ => 0
    obtain ⟨t,pos,inside,_⟩ := small U zero (objective (marked x).val) e e
    exact ⟨t,pos,inside⟩
  choose t pos inside using scale
  let A := fun x => t x • objective (marked x).val
  have value (x : Pair m) : v (A x) = t x := by
    obtain ⟨top,b,hit⟩ := ordinary_support (marked x)
    obtain ⟨bound,c,att⟩ := (ok _ (inside x)).1
    apply le_antisymm
    · rw [← att]
      exact mul_le_of_le_one_right (pos x).le (top c)
    · simpa [A,hit] using bound b
  have gap (x z : Pair m) :
      v (A x) - a (A x) - l (A x) (y z) = t x * (1-crossings x z)^2 := by
    have ev := eval z _ (inside x)
    change l (A x) (y z) + a (A x) = t x * objective (marked x).val (vertex (payload z)) at ev
    have same : overlap (codes (marked x).val) (payload z) = crossings x z := by
      unfold crossings overlap
      rw [Fin.sum_univ_succ]
      simp [marked,payload,codes,bit]
    rw [value,← same,← ordinary_slack]
    linarith
  let R := fun (i : Fin s) (x : Pair m) =>
    S.form i (y x) < S.rhs i ∧ ∀ u ∈ feasible S,
      l (A x) u = v (A x) - a (A x) → S.form i u = S.rhs i
  apply cover_bound R
  · intro i x z hx hz hit
    apply hz.1.ne
    apply hx.2 _ (fy z)
    have eq := gap x z
    rw [hit,sub_self] at eq
    linarith
  · intro x
    have low := gap x x
    rw [crossings_self] at low
    obtain ⟨bound,u,hu,e⟩ := (ok _ (inside x)).2
    obtain ⟨i,sl,tight⟩ := separating_inequality S (l (A x)) (v (A x)-a (A x))
      (fun z hz => le_sub_iff_add_le.mpr (bound z hz))
      ⟨u,hu,eq_sub_iff_add_eq.mpr e⟩ (y x) (fy x) (by linarith [pos x])
    exact ⟨i,sl,tight⟩

end PvsNP.GapRelu
end

noncomputable section
namespace PvsNP.GapBatches
open GapIndependentSlack GapIndependentMask GapIndependentLift GapRelu GapShift

variable {m n r q h w s d : ℕ}
variable {E B : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup B] [Module ℝ B]

def Leaf (E B : Type) [AddCommGroup E] [Module ℝ E] [AddCommGroup B] [Module ℝ B]
    (s : ℕ) (P : Set (Score n)) : Prop :=
  ∃ (S : System E B s) (l : Score n → E →ₗ[ℝ] ℝ) (a v : Score n → ℝ),
    (∀ y ∈ feasible S, ∃ (c : ℝ) (p : Point n), ∀ X ∈ P, l X y + a X = c + X p) ∧
    ∀ X ∈ P, Supports X (v X) ∧ Opt S (l X) (a X) (v X)

def Children (w : ℕ) (T : ℕ → Set (Score n) → Prop) : Prop :=
  ∀ j P, T (j+1) P → ∃ (c : Fin w → ℝ) (p : Fin w → Point n),
    ∀ b : Fin w → Bool, T j {X | X ∈ P ∧ ∀ i, report (c i + X (p i)) = b i}

structure Copy (P : Set (Score n)) (r : ℕ) where
  C : Score n
  D : Point n →ₗ[ℝ] Point r
  U : Box r
  zero : InBox U 0
  mem : ∀ G, InBox U G → C + G.comp D ∈ P
  exact_val : ∀ G, InBox U G → ∀ v, Supports (C + G.comp D) v → Supports G v

lemma cut {P : Set (Score n)} (A : Copy P r)
    (c : Fin w → ℝ) (p : Fin w → Point n)
    (room : m+h*(m+q) ≤ r) (few : w < q^h) :
    ∃ b : Fin w → Bool, Nonempty (Copy {X | X ∈ P ∧ ∀ i, report (c i + X (p i)) = b i} m) := by
  obtain ⟨L,π,proj,no⟩ := shifted_project room few (fun i => A.D (p i))
  let u := fun i => c i + A.C (p i)
  obtain ⟨t,pos,orig,avoid⟩ := small A.U A.zero L u (fun i => L (A.D (p i)))
  let z := fun i => u i + t*L (A.D (p i))
  obtain ⟨W,zero,bounds⟩ := stable A.U L π t orig z (fun i => π (A.D (p i)))
    (fun i eq => no i (avoid i eq))
  have eq (G : Score m) :
      (A.C + (t • L).comp A.D) + G.comp (π.comp A.D) =
      A.C + (slice L π t G).comp A.D := by
    ext a
    simp only [LinearMap.add_apply,LinearMap.comp_apply,slice_apply,LinearMap.smul_apply,
      smul_eq_mul,add_assoc]
  refine ⟨fun i => report (z i),⟨A.C + (t • L).comp A.D,π.comp A.D,W,zero,?_,?_⟩⟩
  · intro G hG
    rw [eq]
    obtain ⟨inside,frozen⟩ := bounds G hG
    refine ⟨A.mem _ inside,fun i => ?_⟩
    simpa only [LinearMap.add_apply,LinearMap.comp_apply,slice_apply,z,u,add_assoc] using frozen i
  · intro G hG v hval
    rw [eq] at hval
    exact descend proj pos (A.exact_val _ (bounds G hG).1 v hval)

lemma leaf_bound {P : Set (Score n)} (A : Copy P (m+1)) (leaf : Leaf E B s P) :
    3^m ≤ s * 2^m := by
  obtain ⟨S,l,a,v,lin,ok⟩ := leaf
  let φ := fun G : Score (m+1) => A.C + G.comp A.D
  refine basic_bound A.zero S (l ∘ φ) (a ∘ φ) (v ∘ φ) ?_ ?_
  · intro G hG
    obtain ⟨one,two⟩ := ok _ (A.mem G hG)
    exact ⟨A.exact_val G hG _ one,two⟩
  · intro y hy
    obtain ⟨c,p,ev⟩ := lin _ hy
    refine ⟨c+A.C p,A.D p,fun G hG => ?_⟩
    simp only [Function.comp_apply,φ,ev _ (A.mem G hG),LinearMap.add_apply,
      LinearMap.comp_apply,add_assoc]

theorem reduce (T : ℕ → Set (Score n) → Prop) (branch : Children w T)
    (leaf : ∀ P, T 0 P → Leaf E B s P) (few : w < q^h) (base : q ≤ m+1)
    {P : Set (Score n)} (node : T d P) (A : Copy P r)
    (room : (m+1)*(1+2*h)^d ≤ r) :
    3^m ≤ s * 2^m := by
  induction d generalizing r P with
  | zero =>
    have dim : m+1 + 0*((m+1)+1) ≤ r := by simpa using room
    obtain ⟨_,⟨small⟩⟩ := cut A (fun _ : Fin 0 => 0) (fun _ => 0) dim (by decide)
    obtain ⟨S,l,a,v,lin,ok⟩ := leaf _ node
    exact leaf_bound small (E := E) (B := B)
      ⟨S,l,a,v,fun y hy => by
        obtain ⟨c,p,ev⟩ := lin y hy
        exact ⟨c,p,fun X hx => ev X hx.1⟩,fun X hx => ok X hx.1⟩
  | succ d ih =>
    obtain ⟨c,p,next⟩ := branch _ _ node
    let k := (m+1)*(1+2*h)^d
    have big : q ≤ k := base.trans (Nat.le_mul_of_pos_right _ (by positivity))
    have dim : k+h*(k+q) ≤ r := by
      rw [pow_succ,← mul_assoc] at room
      change k*(1+2*h) ≤ r at room
      nlinarith
    obtain ⟨b,⟨small⟩⟩ := cut A c p dim few
    exact ih (next b) small le_rfl

theorem batch_lower (T : ℕ → Set (Score n) → Prop) (start : T d Set.univ)
    (branch : Children w T) (leaf : ∀ P, T 0 P → Leaf E B s P)
    (few : w < q^h) (base : q ≤ m+1) (room : (m+1)*(1+2*h)^d ≤ n) :
    3^m ≤ s * 2^m := by
  apply reduce T branch leaf few base start _ room
  exact ⟨0,LinearMap.id,∅,by simp [InBox],fun _ _ => Set.mem_univ _,by simp⟩

end PvsNP.GapBatches
end

theorem solution
    (E B : Type) [AddCommGroup E] [Module ℝ E] [AddCommGroup B] [Module ℝ B]
    (m n d w h s : ℕ) (few : w < (m+1)^h) (room : (m+1)*(1+2*h)^d ≤ n) :
    let Point := Fin n → Fin n → ℝ
    let Score := Point →ₗ[ℝ] ℝ
    let vertex := fun (b : Fin n → Bool) (i j : Fin n) =>
      (if b i then (1:ℝ) else 0) * (if b j then (1:ℝ) else 0)
    ∀ T : ℕ → Set Score → Prop,
    T d Set.univ →
    (∀ j P, T (j+1) P → ∃ (c : Fin w → ℝ) (p : Fin w → Point),
      ∀ b : Fin w → Bool, T j {X | X ∈ P ∧ ∀ i, decide (0 < c i + X (p i)) = b i}) →
    (∀ P, T 0 P →
      ∃ (form : Fin s → E →ₗ[ℝ] ℝ) (rhs : Fin s → ℝ) (eqn : E →ₗ[ℝ] B) (target : B)
        (l : Score → E →ₗ[ℝ] ℝ) (a v : Score → ℝ),
      let Y := {y : E | eqn y = target ∧ ∀ i, form i y ≤ rhs i}
      (∀ y ∈ Y, ∃ (c : ℝ) (p : Point), ∀ X ∈ P, l X y + a X = c + X p) ∧
      ∀ X ∈ P, ((∀ b, X (vertex b) ≤ v X) ∧ (∃ b, X (vertex b) = v X)) ∧
        (∀ y ∈ Y, l X y + a X ≤ v X) ∧ (∃ y ∈ Y, l X y + a X = v X)) →
    3^m ≤ s * 2^m := by
  intro Point Score vertex T start branch leaf
  refine PvsNP.GapBatches.batch_lower (E := E) (B := B) T start branch ?_ few le_rfl room
  intro P mem
  obtain ⟨form,rhs,eqn,target,l,a,v,lin,ok⟩ := leaf P mem
  exact ⟨⟨form,rhs,eqn,target⟩,l,a,v,lin,ok⟩
