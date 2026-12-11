-- Prove2me | solution 1 for MFInterchange.lemma_C_2
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-11T02:33:18.063036+00:00
-- url     : https://prove2.me/submissions/0410cb04-59de-419f-8b7d-34f25cf131c0

import Definitions.hex_db.hex_94.Def_MFInterchange_FreeEnergy

open MFInterchange QAlgorithms.Schur Finset Matrix
namespace InterchangePort

noncomputable def numberedCell {d n : ℕ} (lam : Omega d n) (i : Fin n) : ℕ × ℕ :=
  ((cellNumbering lam).symm i).val

private theorem row_swap {d n : ℕ} (lam : Omega d n) {i j : Fin n}
    (h : (numberedCell lam i).1 = (numberedCell lam j).1) (k : Fin n) :
    (numberedCell lam (Equiv.swap i j k)).1 = (numberedCell lam k).1 := by
  by_cases hi : k = i
  · simpa [hi] using h.symm
  by_cases hj : k = j
  · simpa [hj] using h
  rw [Equiv.swap_apply_of_ne_of_ne hi hj]

private theorem col_swap {d n : ℕ} (lam : Omega d n) {i j : Fin n}
    (h : (numberedCell lam i).2 = (numberedCell lam j).2) (k : Fin n) :
    (numberedCell lam (Equiv.swap i j k)).2 = (numberedCell lam k).2 := by
  by_cases hi : k = i
  · simpa [hi] using h.symm
  by_cases hj : k = j
  · simpa [hj] using h
  rw [Equiv.swap_apply_of_ne_of_ne hi hj]

variable {I : Type*} [Fintype I] [DecidableEq I] {d n : ℕ}

noncomputable def rowSum (lam : Omega d n) (ρ : Equiv.Perm (Fin n) →* Matrix I I ℂ) :=
  ∑ a ∈ rowPermutations lam, ρ a

noncomputable def colSum (lam : Omega d n) (ρ : Equiv.Perm (Fin n) →* Matrix I I ℂ) :=
  ∑ b ∈ columnPermutations lam, ((((Equiv.Perm.sign b : ℤˣ) : ℤ) : ℂ)) • ρ b

theorem row_swap_absorbed (lam : Omega d n) (ρ : Equiv.Perm (Fin n) →* Matrix I I ℂ) {i j : Fin n}
    (h : (numberedCell lam i).1 = (numberedCell lam j).1) :
    rowSum lam ρ * ρ (Equiv.swap i j) = rowSum lam ρ := by
  classical
  let s := Equiv.swap i j
  rw [rowSum, Finset.sum_mul]
  simp_rw [← map_mul]
  apply Finset.sum_equiv (Equiv.mulRight s)
  · intro a
    simp only [rowPermutations, mem_filter, mem_univ, true_and, Equiv.coe_mulRight, Equiv.Perm.mul_apply]
    change (∀ k, (numberedCell lam (a k)).1 = (numberedCell lam k).1) ↔
      ∀ k, (numberedCell lam (a (s k))).1 = (numberedCell lam k).1
    constructor
    · exact fun ha k => (ha (s k)).trans (row_swap lam h k)
    · intro ha k
      simpa [s,row_swap lam h] using ha (s k)
  · exact fun _ _ => rfl

theorem col_swap_negated (lam : Omega d n) (ρ : Equiv.Perm (Fin n) →* Matrix I I ℂ) {i j : Fin n}
    (hne : i ≠ j) (h : (numberedCell lam i).2 = (numberedCell lam j).2) :
    ρ (Equiv.swap i j) * colSum lam ρ = -colSum lam ρ := by
  classical
  let s := Equiv.swap i j
  rw [colSum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  simp_rw [Matrix.mul_smul, ← map_mul]
  apply Finset.sum_equiv (Equiv.mulLeft s)
  · intro b
    simp only [columnPermutations,mem_filter,mem_univ,true_and,Equiv.coe_mulLeft,Equiv.Perm.mul_apply]
    change (∀ k, (numberedCell lam (b k)).2 = (numberedCell lam k).2) ↔
      ∀ k, (numberedCell lam (s (b k))).2 = (numberedCell lam k).2
    simp only [s,col_swap lam h]
  · intro b _
    simp [s,Equiv.Perm.sign_mul,Equiv.Perm.sign_swap hne]

/-- A mixed transposition has a row and a column swap conjugate through it.
The intervening cell exists by downward closure of the Young diagram. -/
private theorem mixed_swap_row_le (lam : Omega d n) (ρ : Equiv.Perm (Fin n) →* Matrix I I ℂ)
    {x y : Fin n} (hr : (numberedCell lam x).1 < (numberedCell lam y).1)
    (hc : (numberedCell lam x).2 ≠ (numberedCell lam y).2) :
    rowSum lam ρ * ρ (Equiv.swap x y) * colSum lam ρ = 0 := by
  classical
  let c := ((numberedCell lam x).1,(numberedCell lam y).2)
  have hm : c ∈ lam.val.cells := lam.val.isLowerSet (show c ≤ numberedCell lam y from ⟨hr.le,le_rfl⟩)
    ((cellNumbering lam).symm y).property
  let z := cellNumbering lam ⟨c,hm⟩
  have hz : numberedCell lam z = c := by simp [z,numberedCell]
  have hzx : z ≠ x := by
    intro he
    exact hc (by simpa only [he] using congrArg Prod.snd hz)
  have hzy : z ≠ y := by
    intro he
    exact hr.ne (by simpa only [he] using (congrArg Prod.fst hz).symm)
  have hrz : (numberedCell lam x).1 = (numberedCell lam z).1 := (congrArg Prod.fst hz).symm
  have hcz : (numberedCell lam y).2 = (numberedCell lam z).2 := (congrArg Prod.snd hz).symm
  have hab : Equiv.swap x y * Equiv.swap y z = Equiv.swap x z * Equiv.swap x y := by
    rw [Equiv.mul_swap_eq_swap_mul, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hzx hzy]
  let T := ρ (Equiv.swap x y)
  have eh : rowSum lam ρ * T * colSum lam ρ = -(rowSum lam ρ * T * colSum lam ρ) := calc
    _ = (rowSum lam ρ * ρ (Equiv.swap x z)) * T * colSum lam ρ := by rw [row_swap_absorbed lam ρ hrz]
    _ = rowSum lam ρ * T * (ρ (Equiv.swap y z) * colSum lam ρ) := by
      simp only [T,mul_assoc]
      rw [← mul_assoc (ρ (Equiv.swap x z)),← map_mul,← hab,map_mul,mul_assoc]
    _ = _ := by rw [col_swap_negated lam ρ hzy.symm hcz,mul_neg]
  ext a b
  exact CharZero.eq_neg_self_iff.mp (congrFun₂ eh a b)

theorem young_swap_sandwich (lam : Omega d n) (ρ : Equiv.Perm (Fin n) →* Matrix I I ℂ)
    {x y : Fin n} (hne : x ≠ y) :
    rowSum lam ρ * ρ (Equiv.swap x y) * colSum lam ρ =
      (if (numberedCell lam x).1 = (numberedCell lam y).1 then rowSum lam ρ * colSum lam ρ
       else if (numberedCell lam x).2 = (numberedCell lam y).2 then -(rowSum lam ρ * colSum lam ρ)
       else 0) := by
  split_ifs with hr hc
  · rw [row_swap_absorbed lam ρ hr]
  · rw [mul_assoc,col_swap_negated lam ρ hne hc, mul_neg]
  · rcases lt_or_gt_of_ne hr with h|h
    · exact mixed_swap_row_le lam ρ h hc
    · rw [Equiv.swap_comm]
      exact mixed_swap_row_le lam ρ h (Ne.symm hc)

end InterchangePort

open MFInterchange QAlgorithms.Schur Finset
namespace InterchangePort

def orderedPairs (n : ℕ) : Finset (Fin n × Fin n) := univ.filter fun p => p.1 < p.2

/-- PaperLib's transposition-pair fiber count, with the mission's fixed numbering. -/
private theorem count_pairs {n N : ℕ} (f : Fin n → ℕ) (hN : ∀ i, f i < N) :
    ((orderedPairs n).filter fun p => f p.1 = f p.2).card =
      ∑ i ∈ range N, ((univ.filter fun x => f x = i).card).choose 2 := by
  rw [card_eq_sum_card_fiberwise (fun p _ => mem_range.mpr (hN p.1))]
  refine sum_congr rfl fun i _ => ?_
  let S : Finset (Fin n) := univ.filter fun x => f x = i
  have he : (((orderedPairs n).filter fun p => f p.1 = f p.2).filter fun p => f p.1 = i)
      = (S ×ˢ S).filter fun p => p.1 < p.2 := by
    ext ⟨x,y⟩
    simp only [orderedPairs,S,mem_filter, mem_univ,mem_product,true_and]
    exact ⟨fun ⟨⟨hlt,h⟩,hi⟩ => ⟨⟨hi,h.symm.trans hi⟩,hlt⟩,
      fun ⟨⟨hx,hy⟩,hlt⟩ => ⟨⟨hlt,hx.trans hy.symm⟩,hx⟩⟩
  rw [he, card_product_filter_lt]

private theorem coord_fiber_card {d n : ℕ} (lam : Omega d n) (f : ℕ × ℕ → ℕ) (a : ℕ) :
    ((univ : Finset (Fin n)).filter fun i => f (numberedCell lam i) = a).card =
      (lam.val.cells.filter fun c => f c = a).card := by
  apply Finset.card_bij (fun i _ => numberedCell lam i)
  · intro i hi
    exact mem_filter.mpr ⟨((cellNumbering lam).symm i).property,(mem_filter.mp hi).2⟩
  · intro i _ j _ h
    exact (cellNumbering lam).symm.injective (Subtype.ext h)
  · intro c hc
    let i := cellNumbering lam ⟨c,(mem_filter.mp hc).1⟩
    have hi : numberedCell lam i = c := by simp [i,numberedCell]
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi ▸ (mem_filter.mp hc).2⟩,hi⟩

private theorem choose_two_sum (k : ℕ) : k.choose 2 = ∑ j ∈ range k, j := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.choose_succ_succ, Nat.choose_one_right, ih, sum_range_succ, Nat.add_comm]

theorem row_col_pair_count {d n : ℕ} (lam : Omega d n) :
    (((orderedPairs n).filter fun p => (numberedCell lam p.1).1 = (numberedCell lam p.2).1).card : ℤ) -
      (((orderedPairs n).filter fun p => (numberedCell lam p.1).2 = (numberedCell lam p.2).2).card : ℤ)
      = contentSum lam := by
  classical
  let D := lam.val
  have hr (c : ℕ × ℕ) (hm : c ∈ D.cells) : c.1 < D.colLen 0 :=
    (YoungDiagram.mem_iff_lt_colLen.mp hm).trans_le (D.colLen_anti 0 _ c.2.zero_le)
  have hc (c : ℕ × ℕ) (hm : c ∈ D.cells) : c.2 < D.rowLen 0 :=
    (YoungDiagram.mem_iff_lt_rowLen.mp hm).trans_le (D.rowLen_anti 0 _ c.1.zero_le)
  have hmr (i : Fin n) : numberedCell lam i ∈ D.cells := ((cellNumbering lam).symm i).property
  rw [count_pairs (fun i => (numberedCell lam i).1) (fun i => hr _ (hmr i)),
    count_pairs (fun i => (numberedCell lam i).2) (fun i => hc _ (hmr i))]
  simp_rw [coord_fiber_card lam Prod.fst, coord_fiber_card lam Prod.snd]
  have rsum : (∑ i ∈ range (D.colLen 0), (D.row i).card.choose 2) = ∑ c ∈ D.cells, c.2 := by
    rw [← sum_fiberwise_of_maps_to (fun c hm => mem_range.mpr (hr c hm)) (fun c => c.2)]
    refine sum_congr rfl fun i _ => ?_
    change (D.row i).card.choose 2 = ∑ c ∈ D.row i, c.2
    simp [YoungDiagram.row_eq_prod, choose_two_sum]
  have csum : (∑ j ∈ range (D.rowLen 0), (D.col j).card.choose 2) = ∑ c ∈ D.cells, c.1 := by
    rw [← sum_fiberwise_of_maps_to (fun c hm => mem_range.mpr (hc c hm)) (fun c => c.1)]
    refine sum_congr rfl fun j _ => ?_
    change (D.col j).card.choose 2 = ∑ c ∈ D.col j, c.1
    simp [YoungDiagram.col_eq_prod, choose_two_sum]
  change ((∑ i ∈ range (D.colLen 0), (D.row i).card.choose 2 : ℕ) : ℤ) -
    ((∑ j ∈ range (D.rowLen 0), (D.col j).card.choose 2 : ℕ) : ℤ) = _
  rw [rsum,csum]
  simp [contentSum,D,Finset.sum_sub_distrib]

end InterchangePort

open MFInterchange QAlgorithms.Schur Finset Matrix
namespace InterchangePort

noncomputable def allSwaps (n : ℕ) : Finset (Equiv.Perm (Fin n)) := by
  classical exact univ.filter Equiv.Perm.IsSwap

theorem sum_swaps_eq_pairs {n : ℕ} {A : Type*} [AddCommMonoid A] (f : Equiv.Perm (Fin n) → A) :
    ∑ t ∈ allSwaps n, f t = ∑ p ∈ orderedPairs n, f (Equiv.swap p.1 p.2) := by
  classical
  symm
  apply Finset.sum_bij (fun p _ => Equiv.swap p.1 p.2)
  · intro p hp
    exact mem_filter.mpr ⟨mem_univ _, Equiv.Perm.swap_isSwap_iff.mpr ((mem_filter.mp hp).2.ne)⟩
  · rintro ⟨a,b⟩ hp ⟨c,d⟩ hq he
    have hab : a < b := (mem_filter.mp hp).2
    have hcd : c < d := (mem_filter.mp hq).2
    have hs := congrArg Equiv.Perm.support he
    change (Equiv.swap a b).support = (Equiv.swap c d).support at hs
    rw [Equiv.Perm.support_swap hab.ne, Equiv.Perm.support_swap hcd.ne] at hs
    have ha : a = c ∨ a = d := by
      have e : a ∈ ({a,b} : Finset _) := by simp
      rwa [hs,mem_insert,mem_singleton] at e
    have hb : b = c ∨ b = d := by
      have e : b ∈ ({a,b} : Finset _) := by simp
      rwa [hs,mem_insert,mem_singleton] at e
    rcases ha with ha|ha <;> rcases hb with hb|hb <;> simp_all <;> omega
  · intro t ht
    obtain ⟨a,b,hne,he⟩ := (mem_filter.mp ht).2
    rcases lt_or_gt_of_ne hne with h|h
    · exact ⟨(a,b),mem_filter.mpr ⟨mem_univ _,h⟩,he.symm⟩
    · exact ⟨(b,a),mem_filter.mpr ⟨mem_univ _,h⟩,(Equiv.swap_comm _ _).trans he.symm⟩
  · exact fun _ _ => rfl

variable {I : Type*} [Fintype I] [DecidableEq I] {d n : ℕ}

theorem transpositions_central (ρ : Equiv.Perm (Fin n) →* Matrix I I ℂ) (g : Equiv.Perm (Fin n)) :
    Commute (∑ t ∈ allSwaps n, ρ t) (ρ g) := by
  classical
  change _ * _ = _ * _
  symm
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_equiv (MulAut.conj g).toEquiv
  · intro t
    simp [allSwaps,Equiv.Perm.isSwap_iff_cycleType, MulAut.conj_apply, Equiv.Perm.cycleType_conj]
  · intro t _
    simp [MulAut.conj_apply, ← map_mul,mul_assoc]

theorem transposition_young_sum (lam : Omega d n) (ρ : Equiv.Perm (Fin n) →* Matrix I I ℂ) :
    (∑ t ∈ allSwaps n, ρ t) * (rowSum lam ρ * colSum lam ρ) =
      (contentSum lam : ℂ) • (rowSum lam ρ * colSum lam ρ) := by
  classical
  let A := rowSum lam ρ
  let B := colSum lam ρ
  let r := fun p : Fin n × Fin n => (numberedCell lam p.1).1 = (numberedCell lam p.2).1
  let c := fun p : Fin n × Fin n => (numberedCell lam p.1).2 = (numberedCell lam p.2).2
  let S := ∑ t ∈ allSwaps n, ρ t
  have hA : Commute S A := by
    apply Commute.sum_right
    exact fun a _ => transpositions_central ρ a
  have hterm (p : Fin n × Fin n) (hp : p ∈ orderedPairs n) :
      A * ρ (Equiv.swap p.1 p.2) * B =
        (if r p then A*B else 0) - (if c p then A*B else 0) := by
    have hne : p.1 ≠ p.2 := (mem_filter.mp hp).2.ne
    rw [show A * ρ (Equiv.swap p.1 p.2) * B = _ from young_swap_sandwich lam ρ hne]
    change (if r p then A*B else if c p then - (A*B) else 0) = _
    by_cases hr : r p <;> by_cases hc : c p <;> simp [hr,hc]
    exact False.elim (hne ((cellNumbering lam).symm.injective (Subtype.ext (Prod.ext hr hc))))
  change S * (A*B) = _
  rw [← mul_assoc,hA.eq]
  change A * (∑ t ∈ allSwaps n, ρ t) * B = _
  rw [sum_swaps_eq_pairs, Finset.mul_sum, Finset.sum_mul, Finset.sum_congr rfl hterm,
    Finset.sum_sub_distrib]
  rw [← Finset.sum_filter r (fun _ => A*B), ← Finset.sum_filter c (fun _ => A*B)]
  simp only [Finset.sum_const]
  change ((orderedPairs n).filter r).card • (A*B) - ((orderedPairs n).filter c).card • (A*B) = _
  rw [← Nat.cast_smul_eq_nsmul ℂ, ← Nat.cast_smul_eq_nsmul ℂ, ← sub_smul]
  exact congrArg (· • (A*B)) (by exact_mod_cast row_col_pair_count lam : _ = (contentSum lam : ℂ))

end InterchangePort

open MFInterchange QAlgorithms QAlgorithms.Schur Finset Matrix
namespace InterchangePort

noncomputable def regularRep (n : ℕ) : Equiv.Perm (Fin n) →*
    Matrix (Equiv.Perm (Fin n)) (Equiv.Perm (Fin n)) ℂ where
  toFun := leftRegular
  map_one' := by ext i j; simp [leftRegular,Matrix.one_apply]
  map_mul' g h := by
    ext i j
    simp only [Matrix.mul_apply,leftRegular,Matrix.of_apply,mul_ite,mul_one,mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true,mul_assoc]

private theorem young_column {d n : ℕ} (lam : Omega d n) (i h : Equiv.Perm (Fin n)) :
    youngRightOperator lam i h =
      (regularRep n h * (rowSum lam (regularRep n) * colSum lam (regularRep n))) i 1 := by
  classical
  let ρ := regularRep n
  have expand : ρ h * (rowSum lam ρ * colSum lam ρ) =
      ∑ a ∈ rowPermutations lam, ∑ b ∈ columnPermutations lam,
        ((((Equiv.Perm.sign b : ℤˣ) : ℤ) : ℂ)) • ρ (h*a*b) := by
    rw [rowSum,colSum,← mul_assoc,Finset.mul_sum (rowPermutations lam) (fun a => ρ a) (ρ h),Finset.sum_mul]
    simp_rw [Finset.mul_sum, Matrix.mul_smul, map_mul]
  rw [show regularRep n h * _ = _ from expand]
  simp [youngRightOperator, Matrix.sum_apply,ρ,regularRep,leftRegular,mul_ite]

theorem central_young_operator {d n : ℕ} (lam : Omega d n) :
    (∑ t ∈ allSwaps n, leftRegular t) * youngRightOperator lam =
      (contentSum lam : ℂ) • youngRightOperator lam := by
  classical
  let ρ := regularRep n
  let S := ∑ t ∈ allSwaps n, ρ t
  let Y := rowSum lam ρ * colSum lam ρ
  have hs : S*Y = (contentSum lam : ℂ) • Y := transposition_young_sum lam ρ
  ext i h
  change (S * youngRightOperator lam) i h = (contentSum lam : ℂ) * _
  rw [Matrix.mul_apply]
  simp_rw [young_column lam]
  change (S * (ρ h * Y)) i 1 = (contentSum lam : ℂ) * ((ρ h * Y) i 1)
  rw [← mul_assoc,(transpositions_central ρ h).eq, mul_assoc,hs,Matrix.mul_smul]
  rfl

theorem central_specht_projection {d n : ℕ} (lam : Omega d n) :
    (∑ t ∈ allSwaps n, leftRegular t) * spechtProjection lam =
      (contentSum lam : ℂ) • spechtProjection lam := by
  classical
  let S := ∑ t ∈ allSwaps n, leftRegular t
  let W := spechtSpace lam
  have col (i h : Equiv.Perm (Fin n)) : spechtProjection lam i h = (W.starProjection (ket h)) i := by
    simp [spechtProjection,W,ket,EuclideanSpace.inner_single_left]
  ext i h
  have hm := W.starProjection_apply_mem (ket h)
  obtain ⟨v,hv⟩ := hm
  have hv' : youngRightOperator lam *ᵥ WithLp.ofLp v = WithLp.ofLp (W.starProjection (ket h)) :=
    congrArg WithLp.ofLp hv
  change (∑ j, S i j * spechtProjection lam j h) = (contentSum lam : ℂ) * _
  simp_rw [col]
  change (S *ᵥ WithLp.ofLp (W.starProjection (ket h))) i = (contentSum lam : ℂ) * _
  rw [← hv', Matrix.mulVec_mulVec, show S * youngRightOperator lam = _ from central_young_operator lam,
    Matrix.smul_mulVec]
  change (contentSum lam : ℂ) * (youngRightOperator lam *ᵥ WithLp.ofLp v) i = _
  rw [hv']

end InterchangePort

open Finset Matrix
namespace InterchangePort

/-- A right convolution eigenfunction on a finite group gives the same scalar for
the character-weighted operator in any other representation of that group. -/
theorem sum_rep_mul_character_operator {G A : Type*} [Group G] [Fintype G]
    [Ring A] [Algebra ℂ A] (ρ : G →* A) (T : Finset G) (χ : G → ℂ) (ω : ℂ)
    (he : ∀ x, ∑ t ∈ T, χ (x*t) = ω*χ x) :
    (∑ t ∈ T, ρ t) * (∑ g : G, χ g⁻¹ • ρ g) = ω • (∑ g : G, χ g⁻¹ • ρ g) := by
  classical
  have changevar (t : G) :
      (∑ g : G, χ g⁻¹ • ρ (t*g)) = ∑ g : G, χ (g⁻¹*t) • ρ g := by
    simpa [mul_assoc] using Equiv.sum_comp (Equiv.mulLeft t) (fun g : G => χ (g⁻¹*t) • ρ g)
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, Algebra.mul_smul_comm, ← map_mul, changevar]
  rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← Finset.sum_smul, he, smul_smul]

/-- It suffices to know the scalar on the range projection in the finite
regular representation. This includes traces computed on its entire ambient space. -/
theorem regular_trace_convolution {G I : Type*} [Group G] [Fintype I] [DecidableEq I]
    (ρ : G →* Matrix I I ℂ) (T : Finset G) (P : Matrix I I ℂ) (ω : ℂ)
    (he : (∑ t ∈ T, ρ t) * P = ω • P) (x : G) :
    ∑ t ∈ T, (ρ (x*t) * P).trace = ω * (ρ x * P).trace := by
  calc
    _ = (ρ x * ((∑ t ∈ T, ρ t) * P)).trace := by
      simp only [Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum, map_mul, Matrix.mul_assoc]
    _ = _ := by rw [he, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

end InterchangePort

open Finset Matrix MFInterchange
namespace InterchangePort

private theorem row_twice (i k : ℕ) :
    2 * ∑ j ∈ range k, ((j : ℝ) - i) = (k : ℝ)^2 - (2 * i + 1) * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, Nat.cast_succ]
    linarith only [ih, (by ring : ((k : ℝ) + 1)^2 - (2 * i + 1) * (k + 1) =
      ((k : ℝ)^2 - (2 * i + 1) * k) + 2 * (k - i))]

theorem energy_content {d n : ℕ} (lam : Omega d n) :
    energy lam = -(1 / (n : ℝ)) * (contentSum lam : ℝ) := by
  classical
  have hmap : ∀ a ∈ lam.val.cells, a.1 ∈ range d := by
    rintro ⟨i,j⟩ hm
    exact mem_range.mpr ((YoungDiagram.mem_iff_lt_colLen.mp hm).trans_le
      ((lam.val.colLen_anti 0 j (Nat.zero_le _)).trans lam.property.2))
  have hsum : 2 * (contentSum lam : ℝ) =
      ∑ i : Fin d, ((rows lam i : ℝ)^2 - (2 * (i : ℕ) + 1) * rows lam i) := by
    unfold contentSum
    push_cast
    rw [← sum_fiberwise_of_maps_to hmap, mul_sum]
    change _ = ∑ i : Fin d, ((lam.val.rowLen i.val : ℝ)^2 -
      (2 * (i.val : ℝ) + 1) * (lam.val.rowLen i.val : ℝ))
    rw [Fin.sum_univ_eq_sum_range (fun j => (lam.val.rowLen j : ℝ)^2 -
      (2 * (j : ℝ) + 1) * (lam.val.rowLen j : ℝ))]
    apply sum_congr rfl
    intro i hi
    change 2 * ∑ c ∈ lam.val.row i, ((c.2 : ℝ) - c.1) = _
    rw [YoungDiagram.row_eq_prod, sum_product]
    simpa [rows] using row_twice i (lam.val.rowLen i)
  rw [sum_sub_distrib] at hsum
  unfold energy
  rw [show -(∑ i : Fin d, (rows lam i : ℝ)^2) +
      ∑ i : Fin d, (2 * ((i : ℕ) : ℝ) + 1) * rows lam i = -(2 * (contentSum lam : ℝ)) by linarith]
  ring
end InterchangePort
open MFInterchange Matrix Finset
namespace InterchangePort
variable {n d : ℕ}
theorem tensorPow_mul (g h : Matrix (Fin d) (Fin d) ℂ) : tensorPow n g * tensorPow n h = tensorPow n (g*h) := by
  ext x y
  simp only [Matrix.mul_apply,tensorPow,Matrix.of_apply,← Finset.prod_mul_distrib,
    Finset.prod_univ_sum,Fintype.piFinset_univ]

theorem tensorPow_adjoint (g : Matrix (Fin d) (Fin d) ℂ) : (tensorPow n g)ᴴ = tensorPow n gᴴ := by
  ext x y
  simp [tensorPow, Matrix.conjTranspose_apply]

theorem tensorPow_one : tensorPow n (1 : Matrix (Fin d) (Fin d) ℂ) = 1 := by
  ext x y
  by_cases h : x = y
  · simp [h,tensorPow,Matrix.one_apply]
  · obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! hn
      exact h (funext hn)
    simp only [tensorPow,Matrix.of_apply,Matrix.one_apply,if_neg h]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hi]

theorem tensorPow_unitary (g : Matrix (Fin d) (Fin d) ℂ) (hg : g ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    tensorPow n g ∈ Matrix.unitaryGroup (Fin n → Fin d) ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  change tensorPow n g * (tensorPow n g)ᴴ = 1
  rw [tensorPow_adjoint, tensorPow_mul, (show g * gᴴ = 1 from hg.2), tensorPow_one]

theorem perm_left (π : Equiv.Perm (Fin n)) (X : Op d n) (x y : Fin n → Fin d) :
    (P d π * X) x y = X (x ∘ π) y := by
  classical
  have key (w : Fin n → Fin d) : x = w ∘ π.symm ↔ w = x ∘ π := by
    constructor
    · rintro rfl; ext; simp
    · rintro rfl; ext; simp
  simp only [Matrix.mul_apply, P, QAlgorithms.Schur.tensorPermutation, Matrix.of_apply, key,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem perm_unitary (π : Equiv.Perm (Fin n)) : P d π ∈ Matrix.unitaryGroup (Fin n → Fin d) ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  change P d π * (P d π)ᴴ = 1
  ext x y
  have h (z : Fin n → Fin d) : (z ∘ π) ∘ π.symm = z := by ext; simp
  rw [perm_left, Matrix.conjTranspose_apply]
  by_cases he : x = y <;> simp [P, QAlgorithms.Schur.tensorPermutation, h, Matrix.one_apply, he, eq_comm]

end InterchangePort

open MFInterchange QAlgorithms.Schur Finset Matrix
namespace InterchangePort
variable {d n : ℕ}

private theorem perm_mul (π τ : Equiv.Perm (Fin n)) : P d π * P d τ = P d (π*τ) := by
  ext x y
  rw [perm_left]
  simp only [P, QAlgorithms.Schur.tensorPermutation, Matrix.of_apply]
  congr 1
  apply propext
  constructor
  · intro h
    funext j
    change x j = y (τ.symm (π.symm j))
    simpa [Function.comp_apply] using congrFun h (π.symm j)
  · intro h
    funext j
    have hh := congrFun h (π j)
    change x (π j) = y (τ.symm (π.symm (π j))) at hh
    simpa using hh

private noncomputable def tensorRep (d n : ℕ) : Equiv.Perm (Fin n) →* Op d n where
  toFun := P d
  map_one' := by ext; rfl
  map_mul' g h := (perm_mul g h).symm

theorem physical_content_scalar (lam : Omega d n) :
    Ham d n * Pi lam = (energy lam : ℂ) • Pi lam := by
  classical
  let ρ := tensorRep d n
  let T := allSwaps n
  have hchar (x : Equiv.Perm (Fin n)) :
      ∑ t ∈ T, spechtCharacter lam (x * t) = (contentSum lam : ℂ) * spechtCharacter lam x :=
    regular_trace_convolution (regularRep n) T (spechtProjection lam) _ (central_specht_projection lam) x
  have hphys := sum_rep_mul_character_operator ρ T (spechtCharacter lam) _ hchar
  have ham : Ham d n = -((n : ℂ)⁻¹) • ∑ t ∈ T, ρ t := by
    rw [sum_swaps_eq_pairs]
    simp only [Ham,orderedPairs,Finset.sum_filter,Fintype.sum_prod_type]
    rfl
  rw [ham,Pi,isotypicProjector,Matrix.smul_mul,Matrix.mul_smul]
  change _ • (_ • ((∑ t ∈ T, ρ t) * ∑ g, spechtCharacter lam g⁻¹ • ρ g)) = _
  rw [hphys,energy_content, smul_smul, smul_smul, smul_smul]
  push_cast
  apply congrArg (· • (∑ g, spechtCharacter lam g⁻¹ • ρ g))
  ring

end InterchangePort

open MFInterchange
theorem solution (d n : ℕ) (hd : 2 ≤ d) (hn : 2 ≤ n) (lam : Omega d n) :
    Ham d n * Pi lam = (energy lam : ℂ) • Pi lam := InterchangePort.physical_content_scalar lam
