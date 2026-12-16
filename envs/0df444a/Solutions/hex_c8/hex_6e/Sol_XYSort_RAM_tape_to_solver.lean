-- Prove2me | solution 1 for XYSort.RAM.tape_to_solver
-- status  : ACCEPTED   (prove)
-- author  : @orz
-- created : 2026-12-16T10:03:19.693731+00:00
-- url     : https://prove2.me/submissions/5dd49d63-0f1c-4265-a5f9-b8c65c1caf51

import Definitions.hex_5f.hex_c9.Def_XYSortInterfaces
import Theorems.hex_30.hex_17.Thm_XYSort_sample_to_buckets

-- Solutions.WordSample
section
namespace XYSort
open Finset
namespace WordDraw
variable {ι : Type} [Fintype ι] [DecidableEq ι] {B : ℕ}
variable (k : ι → ℕ) (hk : ∀ i, 0 < k i)
/-- One fresh radix-B word per coordinate. The coordinate is accepted only
in the initial whole number of equal-length blocks. -/
def accept (w : ι → Fin B) : Prop :=
  ∀ i, (w i).val < B / k i * k i

def accepted (B : ℕ) (k : ι → ℕ) (hk : ∀ i, 0 < k i)
    (event : Finset (∀ i, Fin (k i))) : Finset (ι → Fin B) :=
  univ.filter fun w => (∀ i, (w i).val < B / k i * k i) ∧ draw k hk w ∈ event

def failures (B : ℕ) (k : ι → ℕ) (hk : ∀ i, 0 < k i)
    (event : Finset (∀ i, Fin (k i))) : Finset (ι → Fin B) :=
  univ.filter fun w => ¬(∀ i, (w i).val < B / k i * k i) ∨ draw k hk w ∈ event

omit [Fintype ι] [DecidableEq ι] in
private theorem combine_lt (v : ∀ i, Fin (k i)) (q : ∀ i, Fin (B / k i)) (i : ι) :
    (v i).val + (q i).val * k i < B / k i * k i := by
  have h := Nat.mul_le_mul_right (k i) (show (q i).val+1 ≤ B / k i from (q i).isLt)
  rw [Nat.succ_mul] at h
  omega

def combine (B : ℕ) (k : ι → ℕ) (v : ∀ i, Fin (k i)) (q : ∀ i, Fin (B / k i))
    (i : ι) : Fin B :=
  ⟨(v i).val + (q i).val * k i, (combine_lt k v q i).trans_le (Nat.div_mul_le_self B _)⟩

omit [Fintype ι] [DecidableEq ι] in
theorem draw_combine (v : ∀ i, Fin (k i)) (q : ∀ i, Fin (B / k i)) :
    draw k hk (combine B k v q) = v := by
  funext i
  apply Fin.ext
  exact (Nat.add_mul_mod_self_right _ _ _).trans (Nat.mod_eq_of_lt (v i).isLt)

omit [Fintype ι] [DecidableEq ι] in
include hk in
private theorem div_combine (v : ∀ i, Fin (k i)) (q : ∀ i, Fin (B / k i)) (i : ι) :
    (combine B k v q i).val / k i = (q i).val := by
  change ((v i).val + (q i).val * k i) / k i = (q i).val
  rw [Nat.add_mul_div_right _ _ (hk i),Nat.div_eq_of_lt (v i).isLt,zero_add]

/-- Every successful output has exactly the same number of preimages.
Thus conditioning all words on acceptance gives the product of the
independent uniform draws even with different coordinate sizes. -/
theorem accepted_count (B : ℕ) (k : ι → ℕ) (hk : ∀ i, 0 < k i)
    (event : Finset (∀ i, Fin (k i))) :
    (accepted B k hk event).card = event.card * Fintype.card (∀ i, Fin (B / k i)) := by
  let C := event ×ˢ (univ : Finset (∀ i, Fin (B / k i)))
  have count : C.card = event.card * Fintype.card (∀ i, Fin (B / k i)) := by
    unfold C; rw [card_product,card_univ]
  rw [← count]
  symm
  refine card_bij (fun p _ => combine B k p.1 p.2) ?_ ?_ ?_
  · intro p hp
    exact mem_filter.mpr ⟨mem_univ _,combine_lt k p.1 p.2,
      by rw [draw_combine]; exact (mem_product.mp hp).1⟩
  · rintro ⟨v,q⟩ _ ⟨v',q'⟩ _ he
    change combine B k v q = combine B k v' q' at he
    apply Prod.ext
    · exact (draw_combine k hk v q).symm.trans
        ((congrArg (draw k hk) he).trans (draw_combine k hk v' q'))
    · funext i
      apply Fin.ext
      exact (div_combine k hk v q i).symm.trans
        ((congrArg (fun w => (w i).val / k i) he).trans (div_combine k hk v' q' i))
  · intro w hw
    obtain ⟨ha,hv⟩ := (mem_filter.mp hw).2
    let q : ∀ i, Fin (B / k i) := fun i =>
      ⟨(w i).val / k i,(Nat.div_lt_iff_lt_mul (hk i)).mpr (ha i)⟩
    refine ⟨(draw k hk w,q),mem_product.mpr ⟨hv,mem_univ _⟩,?_⟩
    exact funext fun i => Fin.ext (Nat.mod_add_div' (w i).val (k i))

def miss (B : ℕ) (k : ι → ℕ) (i : ι) : Finset (ι → Fin B) :=
  univ.filter fun w => B / k i * k i ≤ (w i).val

/-- Swapping a fresh word into coordinate i and saving its offset in
the leftover block shows that the chance of that rejection is at most kᵢ/B. -/
theorem miss_count (B : ℕ) (k : ι → ℕ) (hk : ∀ i, 0 < k i) (i : ι) :
    (miss B k i).card * B ≤ k i * Fintype.card (ι → Fin B) := by
  let T := miss B k i ×ˢ (univ : Finset (Fin B))
  let U := range (k i) ×ˢ (univ : Finset (ι → Fin B))
  let p := B / k i * k i
  let f (z : (ι → Fin B) × Fin B) := ((z.1 i).val - p,Function.update z.1 i z.2)
  have h : T.card ≤ U.card := by
    apply card_le_card_of_injOn f
    · intro z hz
      have upper : B < p + k i := Nat.lt_div_mul_add (hk i)
      have good : (z.1 i).val - p < k i := by have := hk i; omega
      exact mem_product.mpr ⟨mem_range.mpr good,mem_univ _⟩
    · rintro ⟨x,b⟩ hx ⟨y,c⟩ hy he
      have hi : p ≤ (x i).val := (mem_filter.mp (mem_product.mp hx).1).2
      have hj : p ≤ (y i).val := (mem_filter.mp (mem_product.mp hy).1).2
      have sub : (x i).val - p = (y i).val - p := congrArg Prod.fst he
      have eq : Function.update x i b = Function.update y i c := congrArg Prod.snd he
      apply Prod.ext
      · funext j
        by_cases e : j = i
        · subst j; exact Fin.ext (show (x i).val = (y i).val by omega)
        · simpa [e] using congrFun eq j
      · simpa using congrFun eq i
  simpa only [T,U,card_product,card_univ,Fintype.card_fin,card_range] using h

theorem accepted_fraction (B : ℕ) (k : ι → ℕ) (hk : ∀ i, 0 < k i)
    (event : Finset (∀ i, Fin (k i))) :
    (accepted B k hk event).card * Fintype.card (∀ i, Fin (k i)) ≤
      event.card * Fintype.card (ι → Fin B) := by
  rw [accepted_count,mul_assoc]
  apply Nat.mul_le_mul_left
  simp only [Fintype.card_pi,Fintype.card_fin,← prod_mul_distrib]
  exact prod_le_prod (fun _ _ => Nat.zero_le _) (fun i _ => Nat.div_mul_le_self B (k i))

/-- A single union bound pays for all rejections and the original event
on independent draws, with no factor from conditioning. -/
theorem probability (B : ℕ) (k : ι → ℕ) (hk : ∀ i, 0 < k i) (hb : 0 < B)
    (bad : Finset (∀ i, Fin (k i))) :
    ((failures B k hk bad).card:ℝ) / Fintype.card (ι → Fin B) ≤
      (bad.card:ℝ) / Fintype.card (∀ i, Fin (k i)) + ∑ i, (k i:ℝ)/B := by
  let T := accepted B k hk bad
  let U := univ.biUnion (miss B k)
  have sub : failures B k hk bad ⊆ T ∪ U := by
    intro w hw
    by_cases h : accept k w
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h,((mem_filter.mp hw).2.resolve_left
        (not_not.mpr h))⟩)
    · unfold accept at h
      obtain ⟨i,hi⟩ := not_forall.mp h
      exact mem_union_right _ (mem_biUnion.mpr
        ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,le_of_not_gt hi⟩⟩)
  have base : (0:ℝ) < B := Nat.cast_pos.mpr hb
  have words : (0:ℝ) < Fintype.card (ι → Fin B) := by
    rw [Fintype.card_fun,Fintype.card_fin]; positivity
  have outputs : (0:ℝ) < Fintype.card (∀ i, Fin (k i)) := by
    rw [Fintype.card_pi]
    exact Nat.cast_pos.mpr (prod_pos (fun i _ => by simpa using hk i))
  have hc : ((failures B k hk bad).card:ℝ) ≤ (T.card:ℝ) + ∑ i, ((miss B k i).card:ℝ) := by
    exact_mod_cast (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left card_biUnion_le T.card))
  apply (div_le_div_of_nonneg_right hc words.le).trans
  rw [add_div]
  apply add_le_add
  · apply (div_le_div_iff₀ words outputs).mpr
    exact_mod_cast accepted_fraction B k hk bad
  · simp_rw [div_eq_mul_inv,sum_mul]
    apply sum_le_sum
    intro i _
    rw [← div_eq_mul_inv,← div_eq_mul_inv]
    apply (div_le_div_iff₀ words base).mpr
    exact_mod_cast miss_count B k hk i

end WordDraw
def wordFailures {m k : ℕ} [NeZero k] (B : ℕ) (bad : Finset (Fin m → Fin k)) :
    Finset (Fin m → Fin B) :=
  WordDraw.failures B (fun _ => k) (fun _ => NeZero.pos k) bad

theorem mem_wordFailures {m k B : ℕ} [NeZero k] (bad : Finset (Fin m → Fin k))
    (w : Fin m → Fin B) :
    w ∈ wordFailures B bad ↔
      (∃ i, B / k * k ≤ (w i).val) ∨ wordSample k w ∈ bad := by
  simp [wordFailures,WordDraw.failures,wordSample]

theorem word_sample {m k B : ℕ} [NeZero k] (fit : k ≤ B) (bad : Finset (Fin m → Fin k)) :
    ((wordFailures B bad).card:ℝ) / Fintype.card (Fin m → Fin B) ≤
      (bad.card:ℝ) / Fintype.card (Fin m → Fin k) + (m:ℝ)*k/B := by
  have h := WordDraw.probability B (fun _ : Fin m => k) (fun _ => NeZero.pos k)
    ((NeZero.pos k).trans_le fit) bad
  simpa only [wordFailures,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_div_assoc] using h

end XYSort
end

-- Solutions.Pivots
section
namespace XYSort
open Finset Module
variable {m q : ℕ}
namespace PivotBasis
variable {g : Fin m → Fin q → ℚ} {good P : Finset (Fin m)} {α : Fin m → Fin m → ℚ}
/-- Select as many columns as pivot rows and invert this square submatrix.
All the earlier row expansions still hold after the column restriction. -/
theorem square_columns (h : PivotBasis g good P α) :
    ∃ C : Finset (Fin q), C.card = P.card ∧
      ∃ T : (P → ℚ) ≃ₗ[ℚ] (C → ℚ),
        (∀ (v : P → ℚ) (j : P), ∑ i : C, g j i * T v i = v j) ∧
        (∀ (v : P → ℚ) (t : Fin m), t ∈ good →
          ∑ i : C, g t i * T v i = ∑ j : P, α t j * v j) := by
  classical
  let col (i : Fin q) (j : P) := g j i
  obtain ⟨S,_,_,hspan,hli⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty ℚ col) (Set.empty_subset Set.univ)
  let C := S.toFinset
  have hc : (↑C : Set (Fin q)) = S := Set.coe_toFinset S
  have hi : LinearIndependent ℚ (fun i : C => col i) := by
    change LinearIndepOn ℚ col ↑C
    rwa [hc]
  have hs : ⊤ ≤ Submodule.span ℚ (Set.range fun i : C => col i) := by
    have hS : Set.range (fun i : C => col i) = col '' S := by
      rw [← hc]
      exact (Set.image_eq_range col ↑C).symm
    rw [hS]
    intro v _
    obtain ⟨u,hu⟩ := h.realize (fun j => if hj : j ∈ P then v ⟨j,hj⟩ else 0)
    have eq : ∑ i, u i • col i = v := by
      ext j
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,col]
      simp_rw [mul_comm (u _)]
      rw [hu _ j.property,dif_pos j.property]
    rw [← eq]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (hspan ⟨i,Set.mem_univ _,rfl⟩)
  let b := Basis.mk hi hs
  have he (v : P → ℚ) (j : P) : ∑ i : C, g j i * b.equivFun v i = v j := by
    simpa [b,Basis.mk_apply,Finset.sum_apply,col,mul_comm] using congrFun (b.sum_equivFun v) j
  refine ⟨C,?_,b.equivFun,he,?_⟩
  · simpa [Module.finrank_pi] using (Module.finrank_eq_card_basis b).symm
  intro v t ht
  have eq (i : C) : g t i = ∑ j : P, α t j * g j i := by
    rw [sum_coe_sort P (fun j => α t j * g j i)]
    simpa [Finset.sum_apply] using congrFun (h.expansion _ ht).symm i
  simp_rw [eq, sum_mul, mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  rw [← mul_sum,he v j]

end PivotBasis
end XYSort
end

-- Solutions.OrderParameters
section
namespace XYSort
open Filter
theorem eventually_polylog (C j : ℕ) (hc : 0 < C) :
    ∀ᶠ n : ℕ in atTop, C * (ell n)^j ≤ n := by
  have lim := tendsto_pow_const_div_const_pow_of_one_lt j (show (1:ℝ) < 2 by norm_num)
  obtain ⟨k,hk⟩ := eventually_atTop.mp (lim.eventually
    (gt_mem_nhds (by positivity : (0:ℝ) < 1/(4*(C:ℝ)))))
  filter_upwards [eventually_ge_atTop (2^k)] with n hn
  have hn' : 0 < n := lt_of_lt_of_le (by positivity) hn
  have he : k ≤ ell n := by
    rw [← Nat.clog_pow 2 k (by decide)]
    exact Nat.clog_mono_right 2 (by omega)
  have h := hk (ell n) he
  change (ell n:ℝ)^j / (2:ℝ)^(ell n) < 1/(4*(C:ℝ)) at h
  rw [div_lt_div_iff₀ (by positivity) (by positivity),one_mul] at h
  have hh : (ell n)^j * (4*C) < 2^(ell n) := by exact_mod_cast h
  have ht : 1 < 2*n := by omega
  have hpow : 2^(ell n) < 2*n*2 := by
    have h0 : 0 < ell n := Nat.clog_pos (by decide) ht
    have q : ell n = (ell n).pred+1 := (Nat.succ_pred_eq_of_pos h0).symm
    rw [q,pow_succ]
    exact Nat.mul_lt_mul_of_pos_right (Nat.pow_pred_clog_lt_self (by decide) ht) (by decide)
  have eq : (ell n)^j * (4*C) = 4 * (C * (ell n)^j) := by ring
  omega

end XYSort
end

-- Solutions.Shifts
section
namespace XYSort.Blocks
open Finset
open scoped Classical
variable {n ℓ N i j b : ℕ} {r V W : ℕ → ℕ} {C : Finset ℕ}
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

end Plan
namespace Valid
end Valid
end XYSort.Blocks
namespace XYSort.Blocks.Plan
end XYSort.Blocks.Plan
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
theorem lightR_range {n : ℕ} (hn : 0 < n) : n ≤ (lightR n)^2 ∧
    (lightR n - 1)^2 < n ∧ (lightR n)^2 ≤ 4*n := by
  have hu := Nat.lt_succ_sqrt' (n-1)
  rw [Nat.succ_eq_add_one] at hu
  have hl := Nat.sqrt_le' (n-1)
  unfold lightR
  refine ⟨by omega,?_,?_⟩
  · rw [Nat.add_sub_cancel]
    omega
  · nlinarith [Nat.sub_add_cancel hn, Nat.zero_le ((n-1).sqrt),
      Nat.mul_self_le_mul_self (show (n-1).sqrt ≤ (n-1).sqrt + 1 by omega)]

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

-- Solutions.RealOrder
section
namespace XYSort
open Finset Filter
variable {n : ℕ}
theorem trueRank_lt_iff (X Y : Fin n → ℝ) (p q : Cell n) :
    trueRank X Y p < trueRank X Y q ↔ X p.1 + Y p.2 < X q.1 + Y q.2 ∨
    (X p.1 + Y p.2 = X q.1 + Y q.2 ∧
      (p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2))) := by
  simp only [trueRank_order,key,Prod.Lex.toLex_lt_toLex]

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

-- Solutions.TapePrefix
section
namespace XYSort
open Finset
/-- Each accepted prefix can be followed by any suffix. -/
theorem tapePrefix_card {B m k : ℕ} (h : m ≤ m+k) (A : Finset (Fin m → Fin B)) :
    (univ.filter fun w => tapePrefix (B := B) h w ∈ A).card =
      A.card * Fintype.card (Fin k → Fin B) := by
  rw [← card_univ,← card_product]
  apply card_equiv (Fin.appendEquiv m k).symm
  intro w
  simp only [mem_filter,mem_univ,true_and,mem_product,and_true]
  rfl

/-- A uniform random tape of length t restricts to a uniform tape of
every smaller length. The event need only depend on the prefix. -/
theorem prefix_fraction {B m t : ℕ} (hb : 0 < B) (h : m ≤ t)
    (A : Finset (Fin m → Fin B)) :
    ((univ.filter fun w => tapePrefix (B := B) h w ∈ A).card : ℝ) /
      Fintype.card (Fin t → Fin B) = (A.card : ℝ) / Fintype.card (Fin m → Fin B) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  have : Nonempty (Fin k → Fin B) := ⟨fun _ => ⟨0,hb⟩⟩
  have pos : 0 < (Fintype.card (Fin k → Fin B) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [tapePrefix_card h A, Fintype.card_congr (Fin.appendEquiv (α := Fin B) m k).symm,
    Fintype.card_prod, Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ pos.ne']

/-- Reading any distinct slots of a uniform tape gives the same distribution
as a fresh tape of the corresponding length, even for nonconsecutive slots. -/
theorem slots_fraction {B m t : ℕ} (hb : 0 < B) (slots : Fin m → Fin t)
    (hi : Function.Injective slots) (A : Finset (Fin m → Fin B)) :
    ((univ.filter fun w : Fin t → Fin B => (w ∘ slots) ∈ A).card : ℝ) /
      Fintype.card (Fin t → Fin B) = (A.card : ℝ) / Fintype.card (Fin m → Fin B) := by
  have h : m ≤ t := by simpa using Fintype.card_le_of_injective slots hi
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair (Fin.castLE h) slots
    (Fin.castLEEmb h).injective hi
  have same : (univ.filter fun w : Fin t → Fin B => (w ∘ slots) ∈ A).card =
      (univ.filter fun w => tapePrefix (B := B) h w ∈ A).card := by
    let e : Equiv.Perm (Fin t → Fin B) := Equiv.arrowCongr σ.symm (Equiv.refl _)
    apply card_equiv e
    intro w
    have spec : tapePrefix h (e w) = w ∘ slots := by
      funext i
      change w (σ (Fin.castLE h i)) = w (slots i)
      rw [hσ]
    simp only [mem_filter,mem_univ,spec]
  rw [same]
  exact prefix_fraction hb h A

end XYSort
end

-- Solutions.JointSlots
section
namespace XYSort
open Finset
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {B t s : ℕ}
/-- The index set of the requested slots need not itself be an interval. -/
theorem indexed_slots (hb : 0 < B) (f : I → Fin t) (hf : Function.Injective f)
    (A : Finset (I → Fin B)) :
    ((univ.filter fun w : Fin t → Fin B => w ∘ f ∈ A).card : ℝ) /
      Fintype.card (Fin t → Fin B) = (A.card : ℝ) / Fintype.card (I → Fin B) := by
  let e := Fintype.equivFin I
  let move := e.arrowCongr (Equiv.refl (Fin B))
  have h := slots_fraction hb (f ∘ e.symm) (hf.comp e.symm.injective) (A.map move.toEmbedding)
  have back (w : Fin t → Fin B) : move.symm (w ∘ (f ∘ e.symm)) = w ∘ f := by
    funext i
    change w (f (e.symm (e i))) = _
    rw [e.symm_apply_apply]
    rfl
  simp only [mem_map_equiv,back,card_map,← Fintype.card_congr move] at h
  exact h

/-- Two injectively indexed, disjoint families of positions on the same
uniform tape have the full product law. -/
theorem joint_indexed_slots (hb : 0 < B) (f : I → Fin t) (g : J → Fin t)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (disjoint : ∀ i j, f i ≠ g j) (A : Finset ((I → Fin B) × (J → Fin B))) :
    ((univ.filter fun w : Fin t → Fin B => (w ∘ f,w ∘ g) ∈ A).card : ℝ) /
      Fintype.card (Fin t → Fin B) =
      (A.card : ℝ) / Fintype.card ((I → Fin B) × (J → Fin B)) := by
  have inj : Function.Injective (Sum.elim f g) := by
    rintro (i|j) (i'|j') h
    · exact congrArg Sum.inl (hf h)
    · exact (disjoint i j' h).elim
    · exact (disjoint i' j h.symm).elim
    · exact congrArg Sum.inr (hg h)
  let e := Equiv.sumArrowEquivProdArrow I J (Fin B)
  have h := indexed_slots hb (Sum.elim f g) inj (A.map e.symm.toEmbedding)
  simp only [mem_map_equiv,Equiv.symm_symm,card_map,Fintype.card_congr e] at h
  exact h

theorem joint_slots (hb : 0 < B) (f : I → Fin t) (g : Fin s → Fin t)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (disjoint : ∀ i j, f i ≠ g j) (A : Finset ((I → Fin B) × (Fin s → Fin B))) :
    ((univ.filter fun w : Fin t → Fin B => (w ∘ f,w ∘ g) ∈ A).card : ℝ) /
      Fintype.card (Fin t → Fin B) =
      (A.card : ℝ) / Fintype.card ((I → Fin B) × (Fin s → Fin B)) :=
  joint_indexed_slots hb f g hf hg disjoint A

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

/-- The radix pays for both polynomial factors and the desired inverse
power in a bound on the accumulated sampling error. -/
theorem radix_overhead_general {a b c : ℕ} (hP : a+b+c ≤ P.factor+1) (hn : 0 < n)
    (hm : m ≤ n^a) (hk : k ≤ n^b) :
    (m:ℝ)*k / radix P n ≤ 1 / (n:ℝ)^c := by
  have h : m*k*n^c ≤ radix P n := by
    calc
      _ ≤ n^a*n^b*n^c := Nat.mul_le_mul_right _ (Nat.mul_le_mul hm hk)
      _ = n^(a+b+c) := by rw [Nat.pow_add,Nat.pow_add]
      _ ≤ _ := (radix_power_lt P n hP).le
  apply (div_le_div_iff₀ (Nat.cast_pos.mpr (radix_pos P n)) (by positivity)).mpr
  rw [one_mul]
  exact_mod_cast h

theorem radix_overhead (hP : 15 ≤ P.factor) (hn : 2 ≤ n)
    (hm : m ≤ n^5) (hk : k ≤ n^5) :
    (m:ℝ)*k / radix P n ≤ 1 / (n:ℝ)^6 :=
  radix_overhead_general P (by omega) (by omega) hm hk

end XYSort
end

-- Solutions.RunFrom
section
namespace XYSort
variable {n : ℕ} (P : Program) (X Y : Fin n → ℝ)
noncomputable def runFrom (s : State) (tape : ℕ → Fin (radix P n)) : ℕ → State
  | 0 => s
  | t+1 => step P X Y (runFrom s tape t) (tape t)

theorem runFrom_add (s : State) (tape : ℕ → Fin (radix P n)) (a b : ℕ) :
    runFrom P X Y s tape (a+b) =
    runFrom P X Y (runFrom P X Y s tape a) (fun i => tape (a+i)) b := by
  induction b with
  | zero => rfl
  | succ b ih => rw [← Nat.add_assoc,runFrom,ih,runFrom]

theorem runFrom_one (s : State) (tape : ℕ → Fin (radix P n)) :
    runFrom P X Y s tape 1 = step P X Y s (tape 0) := rfl

theorem runFrom_start (tape : ℕ → Fin (radix P n)) (t : ℕ) :
    runFrom P X Y (start n) tape t = run P X Y tape t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [runFrom,ih,run]

end XYSort
end

-- Solutions.Structured
section
namespace XYSort.RAM
def initial (n : ℕ) : Data := ⟨(start n).reg,(start n).mem⟩

namespace Cmd
@[simp] theorem length_code (c : Cmd) (pc : ℕ) : (c.code pc).length = c.size := by
  induction c generalizing pc with
  | skip => rfl
  | prim => rfl
  | seq a b ih jh => simp [code,size,ih,jh]
  | ifLE x y yes no ih jh => simp [code,size,ih,jh]; omega
  | whileLE x y body ih => simp [code,size,ih]; omega

end Cmd
variable {P : Program} {pc n t u x y label : ℕ} {X Y : Fin n → ℝ}
  {tape : ℕ → Fin (radix P n)} {s m z : Data} {c : Cmd}
namespace Segment
theorem cons {op : Instr} {L : List Instr} (h : Segment P pc (op :: L)) :
    P.code[pc]? = some op ∧ Segment P (pc+1) L := by
  refine ⟨h 0 op rfl,?_⟩
  intro i a hi
  rw [Nat.add_assoc, Nat.add_comm 1]
  exact h (i+1) a hi

theorem append {A B : List Instr} (h : Segment P pc (A ++ B)) :
    Segment P pc A ∧ Segment P (pc+A.length) B := by
  constructor
  · intro i op hi
    have lt : i < A.length := by
      by_contra! he
      rw [List.getElem?_eq_none he] at hi
      contradiction
    exact h _ _ ((List.getElem?_append_left lt).trans hi)
  · intro i op hi
    rw [Nat.add_assoc]
    apply h
    rw [List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left,hi]

theorem append_code {B : List Instr} (h : Segment P pc (c.code pc ++ B)) :
    Segment P pc (c.code pc) ∧ Segment P (pc+c.size) B := by
  simpa only [Cmd.length_code] using h.append

end Segment
theorem instruction_at {op : Instr} (h : P.code[pc]? = some op) (s : Data) :
    instruction P (s.atPC pc) = op := by
  simp [instruction, Data.atPC, h]

theorem step_prim {p : Prim} (h : P.code[pc]? = some p.instr)
    (coin : Fin (radix P n)) :
    step P X Y (s.atPC pc) coin = (p.eval P X Y s coin).atPC (pc+1) := by
  unfold step
  rw [instruction_at h]
  cases p <;> rfl

theorem step_le (h : P.code[pc]? = some (.branchLE x y label))
    (hle : s.reg x ≤ s.reg y) (coin : Fin (radix P n)) :
    step P X Y (s.atPC pc) coin = s.atPC label := by
  unfold step
  rw [instruction_at h]
  simp [Data.atPC,hle]

theorem step_gt (h : P.code[pc]? = some (.branchLE x y label))
    (hgt : ¬ s.reg x ≤ s.reg y) (coin : Fin (radix P n)) :
    step P X Y (s.atPC pc) coin = s.atPC (pc+1) := by
  unfold step
  rw [instruction_at h]
  simp [Data.atPC,hgt]

theorem step_jump (h : P.code[pc]? = some (.branchLE 0 0 label))
    (coin : Fin (radix P n)) : step P X Y (s.atPC pc) coin = s.atPC label :=
  step_le h le_rfl coin

theorem runFrom_split (P : Program) (X Y : Fin n → ℝ) (u : State)
    (tape : ℕ → Fin (radix P n)) (a b : ℕ) :
    runFrom P X Y u tape (a+b) =
      runFrom P X Y (runFrom P X Y u tape a) (dropTape tape a) b :=
  runFrom_add P X Y u tape a b

/-- Compiled commands work in any surrounding code, with exactly the
same state changes, tape positions and elapsed time as the derivation. -/
theorem Exec.runFrom_eq (h : Exec P X Y tape c s t z) (seg : Segment P pc (c.code pc)) :
    runFrom P X Y (s.atPC pc) tape t = z.atPC (pc+c.size) := by
  induction h generalizing pc with
  | skip => rfl
  | prim p =>
    rw [Cmd.code] at seg
    exact step_prim seg.cons.1 _
  | seq ha hb iha ihb =>
    rw [Cmd.code] at seg
    obtain ⟨sa,sb⟩ := seg.append_code
    rw [runFrom_split,iha sa,ihb sb,Cmd.size,Nat.add_assoc]
  | @ifTrue tape x y yes no s z t hle hyes ih =>
    rw [Cmd.code] at seg
    obtain ⟨test,rest⟩ := seg.cons
    have syes := rest.append_code.2.cons.2
    rw [runFrom_split,runFrom_one,step_le test hle,ih syes,Cmd.size]
    simp only [Nat.add_assoc]
  | @ifFalse tape x y yes no s z t hgt hno ih =>
    rw [Cmd.code] at seg
    obtain ⟨test,rest⟩ := seg.cons
    obtain ⟨sno,tail⟩ := rest.append_code
    rw [runFrom,runFrom_split,runFrom_one,step_gt test hgt,ih sno,
      step_jump tail.cons.1,Cmd.size]
    simp only [Nat.add_assoc]
  | whileFalse hgt =>
    rw [Cmd.code] at seg
    obtain ⟨test,rest⟩ := seg.cons
    rw [show 2 = 1+1 by rfl,runFrom,runFrom_one,step_gt test hgt,
      step_jump rest.cons.1,Cmd.size]
    simp only [Nat.add_assoc]
  | @whileTrue tape x y body s m z t u hle hbody hloop ihbody ihloop =>
    have full := seg
    rw [Cmd.code] at seg
    obtain ⟨test,rest⟩ := seg.cons
    obtain ⟨inside,tail⟩ := rest.cons.2.append_code
    rw [runFrom_split,runFrom,runFrom_split,runFrom_one,step_le test hle,ihbody inside,
      step_jump tail.cons.1,ihloop full]

end XYSort.RAM
end

-- Solutions.FillWords
section
namespace XYSort.RAM
variable {n : ℕ} (P : Program) (X Y : Fin n → ℝ)
  (tape : ℕ → Fin (radix P n)) (s : Data) {a m : ℕ}
private def afterWord (s : Data) (B w : ℕ) : Data :=
  ((s.write B 4 w).store 1 4).write B 1 (s.reg 1 + s.reg 3)

private theorem exec_fillWord :
    Exec P X Y tape fillWord s 3 (afterWord s (radix P n) (tape 0).val) :=
  .seq (.prim (.random 4)) (.seq (.prim (.store 1 4)) (.prim (.bin 1 .add 1 3)))

/-- Each iteration takes a true guard, three instructions, and a back jump.
The false guard and exit jump cost the final two steps, including for m=0. -/
theorem exec_fillWords (ha : 0 < a) (h1 : s.reg 1 = a)
    (h2 : s.reg 2 = a+m-1) (h3 : s.reg 3 = 1) (hb : a+m < radix P n) :
    ∃ z, Exec P X Y tape fillWords s (5*m+2) z ∧ z.reg 1 = a+m ∧
      (∀ j, j ≠ 1 → j ≠ 4 → z.reg j = s.reg j) ∧
      (∀ i < m, z.mem (a+i) = (tape (5*i+1)).val) ∧
      (∀ i, i < a ∨ a+m ≤ i → z.mem i = s.mem i) := by
  induction m generalizing a s tape with
  | zero =>
    have hg : ¬ s.reg 1 ≤ s.reg 2 := by omega
    exact ⟨s,.whileFalse hg,h1,fun _ _ _ => rfl,fun _ h => (Nat.not_lt_zero _ h).elim,
      fun _ _ => rfl⟩
  | succ m ih =>
    let w := tape 1
    let r := afterWord s (radix P n) w.val
    have reg (j : ℕ) (hj : j ≠ 1) (hk : j ≠ 4) : r.reg j = s.reg j := by
      simp [r,afterWord,Data.write,Data.store,hj,hk]
    have mem (i : ℕ) : r.mem i = if i = a then w.val else s.mem i := by
      simp [r,afterWord,Data.write,Data.store,h1,Nat.mod_eq_of_lt w.isLt]
    have r1 : r.reg 1 = a+1 := by
      have hi : a+1 < radix P n := by omega
      simp [r,afterWord,Data.write,h1,h3,Nat.mod_eq_of_lt hi]
    have r2 : r.reg 2 = a+1+m-1 := by
      rw [reg 2 (by decide) (by decide),h2]
      omega
    have r3 : r.reg 3 = 1 := (reg 3 (by decide) (by decide)).trans h3
    obtain ⟨z,loop,hz,rest,inside,outside⟩ :=
      ih (dropTape tape 5) r (Nat.succ_pos a) r1 r2 r3 (by omega)
    refine ⟨z,?_,by omega,fun j hj hk => (rest j hj hk).trans (reg j hj hk),?_,?_⟩
    · have hg : s.reg 1 ≤ s.reg 2 := by omega
      rw [show 5*(m+1)+2 = 1+3+1+(5*m+2) by omega]
      exact .whileTrue hg (exec_fillWord P X Y (dropTape tape 1) s) loop
    · intro i hi
      cases i with
      | zero =>
        rw [Nat.add_zero,outside a (Or.inl (Nat.lt_succ_self _)),mem,if_pos rfl]
      | succ i =>
        rw [show a+i.succ = a+1+i by omega,inside i (by omega),dropTape,
          show 5+(5*i+1) = 5*i.succ+1 by omega]
    · intro i hi
      rw [outside i (by omega),mem,if_neg (by omega)]

end XYSort.RAM
end

-- Solutions.KeyArray
section
namespace XYSort.RAM
open Finset
variable {n t : ℕ} (P : Program) (X Y : Fin n → ℝ)
theorem exec_keyArray (hP : 15 ≤ P.factor) (tape : ℕ → Fin (radix P n)) :
    ∃ z, Exec P X Y tape keyArray (initial n) (keyTime n) z ∧ z.reg 0 = n ∧
      ∀ i < n^2, z.mem (1+i) = (tape (5*i+4)).val := by
  let B := radix P n
  have bound : 1+n^2 < B := by
    have h : (n+1)^2 ≤ (n+1)^(P.factor+1) := Nat.pow_le_pow_right (by omega) (by omega)
    exact lt_of_le_of_lt (by nlinarith [Nat.zero_le n]) (h.trans_lt (radix_lower P n))
  have one : 1 < B := by omega
  have sq : n*n < B := by rw [← pow_two]; omega
  let s := (((initial n).write B 1 1).write B 2 (n*n)).write B 3 1
  have init : Exec P X Y tape
      (.seq (.const 1 1) (.seq (.bin 2 .mul 0 0) (.const 3 1))) (initial n) 3 s :=
    .seq (.prim (.const 1 1)) (.seq (.prim (.bin 2 .mul 0 0)) (.prim (.const 3 1)))
  have h1 : s.reg 1 = 1 := by simp [s,Data.write,Nat.mod_eq_of_lt one]
  have h2 : s.reg 2 = 1+n^2-1 := by simp [s,Data.write,Nat.mod_eq_of_lt sq,pow_two,add_comm]
  have h3 : s.reg 3 = 1 := by simp [s,Data.write,Nat.mod_eq_of_lt one]
  obtain ⟨z,words,_,regs,mem,_⟩ := exec_fillWords P X Y (dropTape tape 3) s (by decide) h1 h2 h3 bound
  refine ⟨z,?_,(regs 0 (by decide) (by decide)).trans rfl,?_⟩
  · rw [show keyTime n = 3+(5*n^2+2) by unfold keyTime; omega]
    exact .seq init words
  intro i hi
  rw [mem i hi,dropTape,show 3+(5*i+1) = 5*i+4 by omega]

def keySlots (h : keyTime n ≤ t) (i : Fin (n^2)) : Fin t :=
  ⟨5*i.val+4,by unfold keyTime at h; omega⟩

theorem keySlots_inj (h : keyTime n ≤ t) : Function.Injective (keySlots h) := by
  intro i j eq
  have hz := congrArg Fin.val eq
  simp only [keySlots] at hz
  exact Fin.ext (by omega)

end XYSort.RAM
end

-- Solutions.RandomSubset
section
namespace XYSort
open Finset
variable {V : Type} [Fintype V] {B s : ℕ}
/-- When all words are distinct, their ranks are a permutation of the
integers from 0 through card V minus one. -/
theorem firstWords_card (w : V → Fin B) (hs : s ≤ Fintype.card V)
    (hw : Function.Injective w) : (firstWords s w).card = s := by
  let r := fun v => (univ.filter fun u => w u < w v).card
  have lt (u v) (h : w u < w v) : r u < r v := by
    apply card_lt_card
    refine ⟨fun x hx => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.trans h⟩,?_⟩
    intro sub
    exact lt_irrefl _ (mem_filter.mp (sub (mem_filter.mpr ⟨mem_univ u,h⟩))).2
  have inj : Function.Injective r := by
    intro u v he
    rcases lt_trichotomy (w u) (w v) with h|h|h
    · exact ((lt u v h).ne he).elim
    · exact hw h
    · exact ((lt v u h).ne he.symm).elim
  have all : univ.image r = range (Fintype.card V) := by
    refine eq_of_subset_of_card_le ?_ (by rw [card_image_of_injective _ inj,card_univ,card_range])
    intro i hi
    obtain ⟨u,_,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (card_lt_univ_of_notMem (x := u) (by simp))
  have head : (firstWords s w).image r = range s := by
    change (univ.filter (fun v => r v < s)).image r = _
    rw [← filter_image (p := fun i => i < s),all]
    ext v
    simp only [mem_filter,mem_range]
    exact ⟨And.right,fun h => ⟨h.trans_le hs,h⟩⟩
  rw [← card_image_of_injective _ inj,head,card_range]

/-- Permuting the cells permutes the selected subset by the same map. -/
theorem firstWords_map (s : ℕ) (w : V → Fin B) (e : Equiv.Perm V) :
    firstWords s (w ∘ e.symm) = (firstWords s w).map e.toEmbedding := by
  ext v
  rw [mem_map_equiv]
  simp only [firstWords,mem_filter,mem_univ,true_and,Function.comp_apply]
  have he : (univ.filter fun u => w (e.symm u) < w (e.symm v)).card =
      (univ.filter fun u => w u < w (e.symm v)).card :=
    card_equiv e.symm (fun _ => by simp)
  rw [he]

variable [DecidableEq V]
/-- Under uniform independent words, any two subsets of equal size have
the same number of collision-free tapes selecting them. -/
theorem firstWords_uniform (B s : ℕ) (U W : Finset V) (h : U.card = W.card) :
    (univ.filter (fun w : V → Fin B => Function.Injective w ∧ firstWords s w = U)).card =
      (univ.filter (fun w : V → Fin B => Function.Injective w ∧ firstWords s w = W)).card := by
  obtain ⟨e,rfl⟩ := Equiv.Perm.exists_map_finset_eq U W h
  apply card_equiv (e.arrowCongr (Equiv.refl (Fin B)))
  intro w
  simp only [mem_filter,mem_univ,true_and]
  change Function.Injective w ∧ firstWords s w = U ↔
    Function.Injective (w ∘ e.symm) ∧ firstWords s (w ∘ e.symm) = U.map e.toEmbedding
  rw [Equiv.injective_comp,firstWords_map,map_inj]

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

variable (P : Program) (X Y : Fin n → ℝ)
/-- Cell keys as actually stored by the program after its key-array segment. -/
noncomputable def keysAt {t : ℕ} (w : Words P n t) (i : Cell n) : Fin (radix P n) :=
  ⟨(run P X Y (padWords P w) (keyTime n)).mem (1+(indexCell n i).val),
    (run_fits P X Y _ _).2.1 _⟩

end XYSort.RAM
end

-- Solutions.ProductWord
section
namespace XYSort
open Finset
/-- Decode one independent word per query by reduction modulo the alphabet size. -/
noncomputable def drawQueries (Y : Type) [Fintype Y] [Nonempty Y] {B m : ℕ}
    (w : Fin m → Fin B) : Fin m → Y :=
  fun i => (Fintype.equivFin Y).symm (wordSample (Fintype.card Y) w i)

private theorem product_test_count {Z X : Type} [Fintype Z] [Fintype X]
    (P : Z × X → Prop) [DecidablePred P] :
    ((univ.filter P).card:ℝ) =
      ∑ z : Z, ((univ.filter fun x : X => P (z,x)).card:ℝ) := by
  rw [← sum_boole,Fintype.sum_prod_type]
  simp_rw [sum_boole]

variable {Z Y : Type} [Fintype Z] [DecidableEq Z] [Fintype Y] [DecidableEq Y] [Nonempty Y]
/-- Modulo reduction keeps every draw. An unwanted answer on an accepted
word tape counts against the original bad event. All other unwanted answers
are covered by the rejection bound. -/
theorem query_word {B m : ℕ} (fit : Fintype.card Y ≤ B) (bad : Finset (Fin m → Y)) :
    ((univ.filter fun w : Fin m → Fin B => drawQueries Y w ∈ bad).card:ℝ) /
      Fintype.card (Fin m → Fin B) ≤
      (bad.card:ℝ)/Fintype.card (Fin m → Y) + (m:ℝ)*Fintype.card Y/B := by
  let k := Fintype.card Y
  let e : (Fin m → Fin k) ≃ (Fin m → Y) :=
    (Equiv.refl (Fin m)).arrowCongr (Fintype.equivFin Y).symm
  let C := bad.map e.symm.toEmbedding
  have sub : (univ.filter fun w : Fin m → Fin B => drawQueries Y w ∈ bad) ⊆
      wordFailures B C := by
    intro w hw
    have h : e (wordSample k w) ∈ bad := (mem_filter.mp hw).2
    apply (mem_wordFailures C w).mpr
    exact .inr (mem_map.mpr ⟨_,h,e.symm_apply_apply _⟩)
  have upper := word_sample fit C
  have count : C.card = bad.card := card_map _
  rw [count,Fintype.card_congr e] at upper
  exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card sub))
    (Nat.cast_nonneg _)).trans upper

/-- Averaging the per-slice estimate over the first random source transfers
an arbitrary joint event to the modulo-drawn second source. -/
theorem product_word {B m : ℕ} (fit : Fintype.card Y ≤ B) (bad : Finset (Z × (Fin m → Y))) :
    ((univ.filter fun p : Z × (Fin m → Fin B) =>
      (p.1,drawQueries Y p.2) ∈ bad).card:ℝ) / Fintype.card (Z × (Fin m → Fin B)) ≤
      (bad.card:ℝ)/Fintype.card (Z × (Fin m → Y)) + (m:ℝ)*Fintype.card Y/B := by
  cases isEmpty_or_nonempty Z with
  | inl empty =>
    simp only [Fintype.card_eq_zero,Nat.cast_zero,
      div_zero,zero_add]
    positivity
  | inr inhabited =>
    let C (z : Z) := univ.filter fun y : Fin m → Y => (z,y) ∈ bad
    let T (z : Z) := univ.filter fun w : Fin m → Fin B => (z,drawQueries Y w) ∈ bad
    let ε := (m:ℝ)*Fintype.card Y/B
    have h (z : Z) : ((T z).card:ℝ)/Fintype.card (Fin m → Fin B) ≤
        ((C z).card:ℝ)/Fintype.card (Fin m → Y) + ε := by
      simpa only [T,C,mem_filter,mem_univ,true_and,ε] using query_word fit (C z)
    have total := sum_le_sum (s:=univ) (fun z _ => h z)
    have count : (bad.card:ℝ) = ∑ z : Z, ((C z).card:ℝ) := by
      have he : (univ.filter fun p => p ∈ bad) = bad := by ext; simp
      exact (congrArg (fun A => ((A : Finset _).card:ℝ)) he.symm).trans
        (product_test_count (fun p => p ∈ bad))
    have hpos : (0:ℝ) < Fintype.card Z := Nat.cast_pos.mpr Fintype.card_pos
    rw [product_test_count,count,Fintype.card_prod,Fintype.card_prod,
      Nat.cast_mul,Nat.cast_mul]
    simp only [sum_add_distrib,div_eq_mul_inv,← sum_mul,sum_const,nsmul_eq_mul,card_univ] at total
    apply (mul_le_mul_iff_of_pos_left hpos).mp
    simp only [div_eq_mul_inv,mul_add,mul_inv_rev]
    have cancel (a b : ℝ) : (Fintype.card Z:ℝ) * (a * (b⁻¹ * (Fintype.card Z:ℝ)⁻¹)) = a * b⁻¹ := by
      rw [← mul_assoc a, mul_comm (Fintype.card Z:ℝ),mul_assoc,inv_mul_cancel₀ hpos.ne',mul_one]
    rw [cancel,cancel]
    exact total

end XYSort
end

-- Solutions.ConcreteQueries
section
namespace XYSort
open Finset
variable {Z Y : Type} [Fintype Z] [DecidableEq Z] [Fintype Y] [DecidableEq Y] [Nonempty Y]
/-- The second alphabet may be decoded using any explicit equivalence.
Changing the numbering only permutes the second coordinates of the bad set. -/
theorem product_word_equiv {k B m : ℕ} [NeZero k] (e : Y ≃ Fin k)
    (fit : Fintype.card Y ≤ B) (bad : Finset (Z × (Fin m → Y))) :
    ((univ.filter fun p : Z × (Fin m → Fin B) =>
      (p.1,fun i => e.symm (wordSample k p.2 i)) ∈ bad).card:ℝ) /
      Fintype.card (Z × (Fin m → Fin B)) ≤
      (bad.card:ℝ)/Fintype.card (Z × (Fin m → Y)) + (m:ℝ)*Fintype.card Y/B := by
  have card : Fintype.card Y = k := (Fintype.card_congr e).trans (Fintype.card_fin _)
  let ρ := ((Fintype.equivFin Y).trans (finCongr card)).trans e.symm
  let σ := Equiv.prodCongr (Equiv.refl Z) ((Equiv.refl (Fin m)).arrowCongr ρ)
  let C := bad.map σ.symm.toEmbedding
  have decoded (w : Fin m → Fin B) (i : Fin m) :
      ρ (drawQueries Y w i) = e.symm (wordSample k w i) := by
    simp only [ρ,drawQueries,Equiv.trans_apply,Equiv.apply_symm_apply]
    apply congrArg e.symm
    apply Fin.ext
    change (w i).val % Fintype.card Y = (w i).val % k
    rw [card]
  have eq (p : Z × (Fin m → Fin B)) :
      σ (p.1,drawQueries Y p.2) = (p.1,fun i => e.symm (wordSample k p.2 i)) :=
    Prod.ext rfl (funext (decoded p.2))
  have sub : (univ.filter fun p : Z × (Fin m → Fin B) =>
      (p.1,fun i => e.symm (wordSample k p.2 i)) ∈ bad) ⊆
      univ.filter (fun p => (p.1,drawQueries Y p.2) ∈ C) := by
    intro p hp
    have h := (mem_filter.mp hp).2
    rw [← eq p] at h
    exact mem_filter.mpr ⟨mem_univ _,mem_map.mpr ⟨_,h,σ.symm_apply_apply _⟩⟩
  have upper := product_word fit C
  rw [show C.card = bad.card from card_map _] at upper
  exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card sub))
    (Nat.cast_nonneg _)).trans upper

theorem concrete_word {b B m : ℕ} (fit : Fintype.card (Query b) ≤ B)
    (bad : Finset (Z × (Fin m → Query b))) :
    ((univ.filter fun p : Z × (Fin m → Fin B) =>
      (p.1,decodeQueries b p.2) ∈ bad).card:ℝ) / Fintype.card (Z × (Fin m → Fin B)) ≤
      (bad.card:ℝ)/Fintype.card (Z × (Fin m → Query b)) +
        (m:ℝ)*Fintype.card (Query b)/B :=
  product_word_equiv finProdFinEquiv fit bad

end XYSort
end

-- Solutions.QuerySize
section
namespace XYSort
variable {n : ℕ}
theorem query_size (hn : 4 ≤ n) : Fintype.card (Query (scales n)) ≤ n^5 := by
  have hn' : 0 < n := by omega
  have h := sampleLength_le (show 2 ≤ n by omega)
  have hb : scales n ≤ n^2 :=
    Nat.clog_le_of_le_pow (h.trans Nat.lt_two_pow_self.le)
  have hu : 2^(scales n) ≤ 2*n^2 := by
    by_cases he : 1 < sampleLength n
    · have ht : 0 < scales n := Nat.clog_pos (by decide) he
      have e : (scales n).pred + 1 = scales n := Nat.succ_pred_eq_of_pos ht
      conv_lhs => arg 2; rw [← e]
      rw [pow_succ']
      exact Nat.mul_le_mul_left 2 ((Nat.pow_pred_clog_lt_self (by decide) he).le.trans h)
    · have hz : scales n ≤ 0 := Nat.clog_le_of_le_pow (by simp; omega)
      rw [Nat.eq_zero_of_le_zero hz,pow_zero]
      exact Nat.succ_le_of_lt (by positivity)
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  calc
    _ ≤ 2*n^2*(2*n^2) := Nat.mul_le_mul (by have := Nat.pow_pos (n:=2) hn'; omega) hu
    _ = 4*n^4 := by ring
    _ ≤ n*n^4 := Nat.mul_le_mul_right _ hn
    _ = n^5 := by ring

theorem query_overhead (P : Program) (hP : 15 ≤ P.factor) (hn : 4 ≤ n) :
    (n:ℝ)^4/radix P n +
      (sampleLength n:ℝ)*Fintype.card (Query (scales n))/radix P n ≤ 2/(n:ℝ)^6 := by
  have hn' : 2 ≤ n := by omega
  have h := radix_overhead_general P (a := 4) (b := 0) (c := 6) (n := n) (m := n^4)
    (k := 1) (by omega) (by omega) le_rfl (by simp)
  rw [Nat.cast_one,mul_one,Nat.cast_pow] at h
  have hm : sampleLength n ≤ n^5 := (sampleLength_le hn').trans
    (Nat.pow_le_pow_right (by omega) (by decide))
  exact (add_le_add h (radix_overhead P hP hn' hm (query_size hn))).trans_eq
    (by rw [← add_div]; norm_num)

end XYSort
end

-- Solutions.ConcreteQueries (evaluations)
namespace XYSort
private theorem decodeQueries_fst (b : ℕ) {B m : ℕ} (w : Fin m → Fin B) (i : Fin m) :
    (decodeQueries b w i).1.val = ((w i).val % ((b+1)*2^b)) / 2^b := rfl

private theorem decodeQueries_snd (b : ℕ) {B m : ℕ} (w : Fin m → Fin B) (i : Fin m) :
    (decodeQueries b w i).2.val = ((w i).val % ((b+1)*2^b)) % 2^b := rfl

end XYSort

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

set_option maxHeartbeats 700000 in
theorem destination_exec {b m : ℕ} (tape : ℕ → Fin (radix P n)) (s : Data)
    (w : Fin m → Fin (radix P n)) (i : Fin m) (h0 : s.reg 0 = n) (h3 : s.reg 3 = 1)
    (h5 : s.reg 5 = b) (h6 : s.reg 6 = i.val)
    (mem : s.mem (1+n^2+i.val) = (w i).val)
    (space : 1+n^2+i.val < radix P n)
    (fit : (b+1)*2^b < radix P n)
    (large : 2^b+i.val+1 < radix P n) :
    ∃ z, Exec P X Y tape (straight destinationCode) s 14 z ∧ z.mem = s.mem ∧
      (∀ j < 7, z.reg j = s.reg j) ∧ z.reg 8 = destination i (decodeQueries b w i) := by
  let B := radix P n
  let r := (w i).val % ((b+1)*2^b)
  let l := r / 2^b
  have pw : 0 < 2^b := Nat.two_pow_pos _
  have hb : b+1 < B := (Nat.le_mul_of_pos_right (b+1) pw).trans_lt fit
  have hp : 2^b < B := (Nat.le_mul_of_pos_left (2^b) (Nat.succ_pos b)).trans_lt fit
  have h₁ : n*n < B := by rw [← pow_two]; omega
  have h₂ : n*n+i.val < B := by rw [← pow_two]; omega
  have h₃ : n*n+i.val+1 < B := by rw [← pow_two]; omega
  have h₄ : s.mem (n*n+i.val+1) = (w i).val := by
    rw [show n*n+i.val+1 = 1+n^2+i.val by rw [pow_two]; omega,mem]
  have hr : r < B := (Nat.mod_lt _ (Nat.mul_pos (Nat.succ_pos b) pw)).trans fit
  have hl : l ≤ b := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul pw).mpr
    (Nat.mod_lt _ (Nat.mul_pos (Nat.succ_pos b) pw)))
  have hu : 2^l ≤ 2^b := Nat.pow_le_pow_right (by decide) hl
  have hv : r % 2^b < B := (Nat.mod_lt _ pw).trans hp
  have hx : r % 2^b % 2^l < 2^b := (Nat.mod_lt _ (Nat.two_pow_pos l)).trans_le hu
  have hw : (w i).val < B := (w i).isLt
  have hq : 2^l < B := hu.trans_lt hp
  have hll : l < B := by omega
  have hy : r % 2^b % 2^l < B := hx.trans hp
  have hz : r % 2^b % 2^l + i.val < B := by omega
  have ha : r % 2^b % 2^l + i.val + 1 < B := by omega
  refine ⟨_,straight_exec P X Y destinationCode tape s,rfl,?_,?_⟩
  · intro j hj
    simp [destinationCode,calculate,Prim.eval,Data.write,show j ≠ 7 by omega,show j ≠ 8 by omega,
      show j ≠ 9 by omega,show j ≠ 10 by omega]
  · simp only [l,r,B] at hr hll hq hv hy hz ha
    unfold B at h₁ h₂ h₃ hw hp hb
    simp (config := {decide := true}) only [destinationCode,calculate,Prim.eval,Data.write,Op.eval,
      if_false,if_true,h0,h3,h5,h6,Nat.shiftLeft_eq,one_mul,Nat.mod_eq_of_lt h₁,Nat.mod_eq_of_lt h₂,
      Nat.mod_eq_of_lt h₃,h₄,Nat.mod_eq_of_lt hw,Nat.mod_eq_of_lt hp,Nat.mod_eq_of_lt hb,
      Nat.mod_eq_of_lt fit,Nat.mod_eq_of_lt hr,Nat.mod_eq_of_lt hll,Nat.mod_eq_of_lt hq,
      Nat.mod_eq_of_lt hv,Nat.mod_eq_of_lt hy,Nat.mod_eq_of_lt hz,Nat.mod_eq_of_lt ha,
      destination,decodeQueries_fst,decodeQueries_snd]
    exact congrArg (· + 1) (Nat.add_comm _ _)

end XYSort.RAM
end

-- Solutions.ChargedSort
section
namespace XYSort.Charged
variable {α : Type*}
theorem sort_cost_clog (cmp : α → α → Bool) (xs : List α) :
    (sort cmp xs).2 ≤ xs.length * Nat.clog 2 xs.length :=
  (loop_spec cmp _ xs (Nat.le_pow_clog (by decide) _)).2

theorem sort_pairwise (cmp : α → α → Bool)
    (trans : ∀ a b c, cmp a b → cmp b c → cmp a c)
    (total : ∀ a b, cmp a b || cmp b a) (xs : List α) :
    (sort cmp xs).1.Pairwise (fun a b => cmp a b = true) := by
  rw [sort_eq]
  exact List.pairwise_mergeSort trans total _

end XYSort.Charged
end

-- Solutions.Buckets
section
namespace XYSort
open Finset
variable {n d L k : ℕ} [NeZero d]
variable {a : Cell n → ℕ} {x : Cell n → Fin d} {p q : Cell n}
@[simp] theorem mem_bucket :
    p ∈ bucket x a k ↔ x p ≠ 0 ∧ sampleRank x a p = k := by
  simp [bucket]

theorem sampleRank_le_of_le (x : Cell n → Fin d) (h : a p ≤ a q) :
    sampleRank x a p ≤ sampleRank x a q := by
  apply card_le_card
  intro v hv
  obtain ⟨_,hx,hl⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨mem_univ _,hx,hl.trans_le h⟩

theorem sampleRank_le_size (x : Cell n → Fin d) (a : Cell n → ℕ) (p : Cell n) :
    sampleRank x a p ≤ sampleSize x := by
  apply card_le_card
  intro v hv
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2.1⟩

/-- For a nonsampled entry, a sampled key precedes it exactly when the
sampled key's rank is strictly below the entry's insertion position. -/
theorem sample_before_iff {v : Cell n} (hv : x v = 0) :
    a v < a p ↔ sampleRank x a v < sampleRank x a p :=
  ⟨sampleRank_lt hv,fun h => lt_of_not_ge fun le => h.not_ge (sampleRank_le_of_le x le)⟩

theorem before_sample_iff (ha : Function.Injective a) {v : Cell n} (hp : x p ≠ 0)
    (hv : x v = 0) : a p < a v ↔ sampleRank x a p ≤ sampleRank x a v := by
  have ne : a p ≠ a v := fun h => hp ((congrArg x (ha h)).trans hv)
  exact ⟨fun h => sampleRank_le_of_le x h.le,fun h =>
    lt_of_le_of_ne (le_of_not_gt fun lt => h.not_gt (sampleRank_lt hv lt)) ne⟩

@[simp] theorem mem_rightBoundary :
    p ∈ rightBoundary x a k ↔ x p = 0 ∧ sampleRank x a p = k := by
  simp [rightBoundary]

theorem rightBoundary_card (ha : Function.Injective a) (x : Cell n → Fin d) (k : ℕ) :
    (rightBoundary x a k).card ≤ 1 := by
  apply card_le_one.mpr
  intro p hp q hq
  obtain ⟨hp,ep⟩ := mem_rightBoundary.mp hp
  obtain ⟨hq,eq⟩ := mem_rightBoundary.mp hq
  exact sampleRank_inj ha hp hq (ep.trans eq.symm)

@[simp] theorem mem_bucketPart : p ∈ bucketPart x a k ↔ sampleRank x a p = k := by
  simp only [bucketPart,List.mem_append,List.mem_mergeSort,mem_toList,mem_bucket,mem_rightBoundary]
  by_cases hp : x p = 0 <;> simp [hp]

theorem bucketPart_pairwise (ha : Function.Injective a) (x : Cell n → Fin d) (k : ℕ) :
    (bucketPart x a k).Pairwise (fun p q => a p < a q) := by
  let cmp := fun p q => decide (a p ≤ a q)
  have hle := List.pairwise_mergeSort (le := cmp)
    (by intro p q r; simp only [cmp,decide_eq_true_eq]; omega)
    (by intro p q; simp only [cmp,Bool.or_eq_true,decide_eq_true_eq]; omega)
    (bucket x a k).toList
  have nd := (List.mergeSort_perm (bucket x a k).toList cmp).nodup_iff.mpr (nodup_toList _)
  apply List.pairwise_append.mpr
  constructor
  · apply (hle.and nd).imp
    intro p q h
    exact lt_of_le_of_ne (of_decide_eq_true h.1) (fun eq => h.2 (ha eq))
  constructor
  · apply (nodup_toList _).imp_of_mem
    intro p q hp hq ne
    exact (ne (card_le_one.mp (rightBoundary_card ha x k) _ (mem_toList.mp hp) _
      (mem_toList.mp hq))).elim
  · intro p hp q hq
    obtain ⟨hp,ep⟩ := mem_bucket.mp (mem_toList.mp (List.mem_mergeSort.mp hp))
    obtain ⟨hq,eq⟩ := mem_rightBoundary.mp (mem_toList.mp hq)
    exact (before_sample_iff ha hp hq).mpr (ep.trans eq.symm).le

theorem mem_bucketOutput (x : Cell n → Fin d) (a : Cell n → ℕ) (p : Cell n) :
    p ∈ bucketOutput x a :=
  List.mem_flatMap.mpr ⟨_,List.mem_range.mpr (Nat.lt_succ_of_le (sampleRank_le_size x a p)),
    mem_bucketPart.mpr rfl⟩

theorem bucketOutput_pairwise (ha : Function.Injective a) (x : Cell n → Fin d) :
    (bucketOutput x a).Pairwise (fun p q => a p < a q) := by
  refine List.pairwise_flatMap.mpr ⟨fun k _ => bucketPart_pairwise ha x k,?_⟩
  apply List.pairwise_lt_range.imp
  intro i j h p hp q hq
  rw [← mem_bucketPart.mp hp, ← mem_bucketPart.mp hq] at h
  exact lt_of_not_ge fun le => h.not_ge (sampleRank_le_of_le x le)

theorem bucketOutput_nodup (ha : Function.Injective a) (x : Cell n → Fin d) :
    (bucketOutput x a).Nodup :=
  (bucketOutput_pairwise ha x).imp fun lt eq => lt.ne (congrArg a eq)

theorem bucketOutput_length (ha : Function.Injective a) (x : Cell n → Fin d) :
    (bucketOutput x a).length = n^2 := by
  have full : (bucketOutput x a).toFinset = univ :=
    eq_univ_of_forall fun p => List.mem_toFinset.mpr (mem_bucketOutput x a p)
  rw [← List.toFinset_card_of_nodup (bucketOutput_nodup ha x),full,card_univ]
  simp [Cell,Fintype.card_prod,pow_two]

/-- A machine that has written the concatenated list to its designated
output cells meets the mission's exact sorting specification. No spacing
or probability assumption enters the correctness proof. -/
theorem bucket_sortedOutput (X Y : Fin n → ℝ) (x : Cell n → Fin d) (s : State)
    (written : ∀ i : Fin (bucketOutput x (trueRank X Y)).length,
      s.mem (2*i.val) = ((bucketOutput x (trueRank X Y)).get i).1.val ∧
      s.mem (2*i.val+1) = ((bucketOutput x (trueRank X Y)).get i).2.val) :
    sortedOutput X Y s := by
  let l := bucketOutput x (trueRank X Y)
  have len : l.length = n^2 := bucketOutput_length (trueRank_inj X Y) x
  let order : Fin (n^2) ≃ Cell n := (Fin.castOrderIso len.symm).toEquiv.trans
    ((bucketOutput_nodup (trueRank_inj X Y) x).getEquivOfForallMemList l
      (mem_bucketOutput x (trueRank X Y)))
  refine ⟨order,fun i => written (Fin.cast len.symm i),?_⟩
  intro i j hij
  rcases hij.eq_or_lt with eq|lt
  · exact le_of_eq (congrArg (fun k => X (order k).1 + Y (order k).2) eq)
  have h : trueRank X Y (order i) < trueRank X Y (order j) :=
    List.pairwise_iff_get.mp (bucketOutput_pairwise (trueRank_inj X Y) x)
      _ _ ((Fin.cast_lt_cast len.symm).mpr lt)
  rcases (trueRank_lt_iff X Y _ _).mp h with low|tie
  · exact low.le
  · exact tie.1.le

end XYSort
end

-- Solutions.BucketSearch
section
namespace XYSort.Bucket
open Finset
/-- The predicate is true on sampled positions strictly before the desired
bucket. Buckets are numbered 0 through s for a sample of length s. -/
def Cut (P : ℕ → Bool) (s r : ℕ) : Prop :=
  r ≤ s ∧ ∀ i < s, P i = true ↔ i < r

variable {P : ℕ → Bool} {s r lo hi : ℕ}
theorem bisect_rank (cut : Cut P s r) (hl : lo ≤ r) (hr : r ≤ hi) (hu : hi ≤ s)
    {fuel : ℕ} (hw : hi-lo+1 ≤ 2^fuel) : (bisect P fuel lo hi).1 = r := by
  induction fuel generalizing lo hi with
  | zero =>
    rw [pow_zero] at hw
    change lo = r
    omega
  | succ fuel ih =>
    rw [pow_succ] at hw
    rw [bisect]
    split
    next h =>
      dsimp only
      rw [if_congr (cut.2 _ (by omega : (lo+hi)/2 < s)) rfl rfl]
      split
      · exact ih (by omega) hr hu (by omega)
      · exact ih hl (by omega) (by omega) (by omega)
    next => exact show lo = r by omega

theorem binary_rank (cut : Cut P s r) (hl : lo ≤ r) (hr : r ≤ hi) (hu : hi ≤ s) :
    (binary P lo hi).1 = r :=
  bisect_rank cut hl hr hu (Nat.le_pow_clog (by decide) _)

theorem check_iff (cut : Cut P s r) (j : ℕ) : check P s j = true ↔ j = r := by
  have hr := cut.1
  unfold check
  split
  next h =>
    simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,Bool.not_eq_true',← Bool.not_eq_true]
    by_cases hz : j = 0
    · by_cases he : j = s
      · simp [hz,show s = 0 by omega,show r = 0 by omega]
      · rw [cut.2 j (by omega)]
        omega
    · rw [cut.2 (j-1) (by omega)]
      by_cases he : j = s
      · omega
      · rw [cut.2 j (by omega)]
        omega
  next => simp [show j ≠ r by omega]

theorem attempt_sound (cut : Cut P s r) {j : ℕ}
    (h : (attempt P s lo hi).1 = some j) : j = r := by
  simp only [attempt,check_iff cut] at h
  split at h
  · rename_i e
    exact (Option.some.inj h).symm.trans e
  · contradiction

theorem attempt_complete (cut : Cut P s r) (hl : lo ≤ r) (hr : r ≤ hi) (hu : hi ≤ s) :
    (attempt P s lo hi).1 = some r := by
  simp only [attempt,check_iff cut,binary_rank cut hl hr hu,if_true]

theorem search_rank (cut : Cut P s r) (k : ℕ) (gs : List ℕ) :
    (search P s k gs).1 = some r := by
  induction gs with
  | nil => exact attempt_complete cut (Nat.zero_le _) cut.1 le_rfl
  | cons g gs ih =>
    rw [search]
    dsimp only
    split
    · exact ih
    next h =>
      cases he : (window P s k g).1 with
      | none => exact (h he).elim
      | some j => exact congrArg some (attempt_sound cut he)

variable {n d : ℕ} [NeZero d]
theorem sampleEntry_spec (x : Cell n → Fin d) (a : Cell n → ℕ) (ha : Function.Injective a)
    (i : Fin (sampleSize x)) :
    x (sampleEntry x a ha i) = 0 ∧ sampleRank x a (sampleEntry x a ha i) = i.val :=
  Classical.choose_spec (sampleRank_existsUnique ha i.isLt).exists

theorem answer_cut (x : Cell n → Fin d) (a : Cell n → ℕ) (ha : Function.Injective a)
    (p : Cell n) : Cut (answer x a ha p) (sampleSize x) (sampleRank x a p) := by
  refine ⟨sampleRank_le_size x a p,?_⟩
  intro i hi
  obtain ⟨hx,hr⟩ := sampleEntry_spec x a ha ⟨i,hi⟩
  rw [answer,dif_pos hi,decide_eq_true_eq,sample_before_iff hx,hr]

theorem findBucket_rank (x : Cell n → Fin d) (a : Cell n → ℕ) (ha : Function.Injective a)
    (L : ℕ) (p : Cell n) (G : Finset (Cell n)) :
    (findBucket x a ha L p G).1 = some (sampleRank x a p) :=
  search_rank (answer_cut x a ha p) _ _

end XYSort.Bucket
end

-- Solutions.BucketOutput
section
namespace XYSort.Bucket
open Finset
variable {n d s : ℕ} [NeZero d] {x : Cell n → Fin d} {a : Cell n → ℕ}
    {E : Fin s → Cell n}
theorem enum_size (mono : StrictMono (a ∘ E)) (all : ∀ v, x v = 0 ↔ ∃ i, E i = v) :
    s = sampleSize x := by
  have inj : Function.Injective E := fun _ _ h => mono.injective (congrArg a h)
  have he : univ.image E = univ.filter fun v => x v = 0 := by
    ext v
    simp [all]
  unfold sampleSize
  rw [← he,card_image_of_injective _ inj,card_univ,Fintype.card_fin]

theorem enum_rank (mono : StrictMono (a ∘ E)) (all : ∀ v, x v = 0 ↔ ∃ i, E i = v)
    (i : Fin s) : sampleRank x a (E i) = i.val := by
  have inj : Function.Injective E := fun _ _ h => mono.injective (congrArg a h)
  have he : (univ.filter fun v => x v = 0 ∧ a v < a (E i)) = (Iio i).image E := by
    ext v
    rw [mem_filter,mem_image]
    constructor
    · rintro ⟨_,hv,lt⟩
      obtain ⟨j,rfl⟩ := (all v).mp hv
      exact ⟨j,mem_Iio.mpr (mono.lt_iff_lt.mp lt),rfl⟩
    · rintro ⟨j,hj,rfl⟩
      exact ⟨mem_univ _,(all _).mpr ⟨j,rfl⟩,mono (mem_Iio.mp hj)⟩
  rw [sampleRank,he,card_image_of_injective _ inj,Fin.card_Iio]

/-- Answers are true exactly on sample positions below the query. -/
def enumAnswer (a : Cell n → ℕ) (E : Fin s → Cell n) (p : Cell n) (i : ℕ) : Bool :=
  if hi : i < s then decide (a (E ⟨i,hi⟩) < a p) else false

theorem enum_cut (mono : StrictMono (a ∘ E)) (all : ∀ v, x v = 0 ↔ ∃ i, E i = v)
    (p : Cell n) : Cut (enumAnswer a E p) s (sampleRank x a p) := by
  refine ⟨(sampleRank_le_size x a p).trans_eq (enum_size mono all).symm,?_⟩
  intro i hi
  have he : x (E ⟨i,hi⟩) = 0 := (all _).mpr ⟨_,rfl⟩
  rw [enumAnswer,dif_pos hi,decide_eq_true_eq,sample_before_iff he,enum_rank mono all]

/-- The two Boolean comparisons at each proposed bucket suffice even if
all the guesses used in proposing it were wrong. -/
theorem assemble_eq (ha : Function.Injective a) (mono : StrictMono (a ∘ E))
    (all : ∀ v, x v = 0 ↔ ∃ i, E i = v) (assign : Cell n → ℕ)
    (pass : ∀ p, x p ≠ 0 → check (enumAnswer a E p) s (assign p) = true) :
    assemble x a E assign = bucketOutput x a := by
  have size := enum_size mono all
  unfold assemble bucketOutput
  rw [← size]
  apply List.flatMap_congr
  intro k _
  have he : (univ.filter fun p => x p ≠ 0 ∧ assign p = k) = bucket x a k := by
    ext p
    simp only [mem_filter,mem_univ,true_and,mem_bucket]
    by_cases hp : x p = 0
    · simp [hp]
    · rw [(check_iff (enum_cut mono all p) _).mp (pass p hp)]
  rw [he,bucketPart]
  congr 1
  split
  next hk =>
    have b : E ⟨k,hk⟩ ∈ rightBoundary x a k :=
      mem_rightBoundary.mpr ⟨(all _).mpr ⟨_,rfl⟩,enum_rank mono all _⟩
    have eq := eq_singleton_iff_unique_mem.mpr
      ⟨b,fun p hp => card_le_one.mp (rightBoundary_card ha x k) _ hp _ b⟩
    rw [eq,toList_singleton]
  next hk =>
    have eq : rightBoundary x a k = ∅ := by
      apply eq_empty_of_forall_notMem
      intro p hp
      obtain ⟨hx,hr⟩ := mem_rightBoundary.mp hp
      have := sampleRank_lt_size a hx
      omega
    simp [eq]

theorem searchAssignment_pass (ha : Function.Injective a) (mono : StrictMono (a ∘ E))
    (all : ∀ v, x v = 0 ↔ ∃ i, E i = v) (L : ℕ) (G : Cell n → Finset (Cell n))
    (p : Cell n) : check (enumAnswer a E p) s (searchAssignment x a ha L G p) = true := by
  rw [check_iff (enum_cut mono all p),searchAssignment,findBucket_rank]
  rfl

end XYSort.Bucket
end

-- Solutions.ChargedFallback
section
namespace XYSort.Charged
variable {n : ℕ}
theorem sumCmp_eq (X Y : Fin n → ℝ) :
    sumCmp X Y = fun p q => decide (trueRank X Y p ≤ trueRank X Y q) := by
  funext p q
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,← not_lt,trueRank_lt_iff]
  rcases lt_trichotomy (X p.1 + Y p.2) (X q.1 + Y q.2) with h|h|h
  · simp [sumCmp,sumCode,h,h.not_gt,h.ne']
  · simp [sumCmp,sumCode,h]
    omega
  · simp [sumCmp,sumCode,h,h.not_gt,h.ne']

theorem sumSort_strict (X Y : Fin n → ℝ) (xs : List (Cell n)) (nd : xs.Nodup) :
    (sort (sumCmp X Y) xs).1.Pairwise (fun p q => trueRank X Y p < trueRank X Y q) := by
  rw [sumCmp_eq]
  let cmp (p q : Cell n) := decide (trueRank X Y p ≤ trueRank X Y q)
  have ord := sort_pairwise cmp (by intro a b c; simp only [cmp,decide_eq_true_eq]; omega)
    (by intro a b; simp only [cmp,Bool.or_eq_true,decide_eq_true_eq]; omega) xs
  apply (ord.and ((sort_perm cmp xs).nodup_iff.mpr nd)).imp
  intro p q h
  exact lt_of_le_of_ne (of_decide_eq_true h.1) ((trueRank_inj X Y).ne h.2)

end XYSort.Charged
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

-- Solutions.OutputLoop
section
namespace XYSort.RAM
def outputTime (n : ℕ) := 10*n^2+7

variable {n base i : ℕ}
theorem indexCell_div (x : Cell n) : (indexCell n x).val / n = x.1.val := by
  rw [indexCell_val,Nat.mul_comm,Nat.mul_add_div (Nat.zero_lt_of_lt x.2.isLt),
    Nat.div_eq_of_lt x.2.isLt,Nat.add_zero]

theorem indexCell_rem (x : Cell n) : (indexCell n x).val % n = x.2.val := by
  rw [indexCell_val,Nat.mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt x.2.isLt]

variable (P : Program) (X Y : Fin n → ℝ)
private theorem setup_exec (tape : ℕ → Fin (radix P n)) (s : Data)
    (pos : 0 < base) (space : base+n^2 < radix P n)
    (h0 : s.reg 0 = n) (h20 : s.reg 20 = base) :
    ∃ z, Exec P X Y tape (straight outputSetup) s 5 z ∧ z.mem = s.mem ∧
      z.reg 3 = 1 ∧ z.reg 20 = base ∧ z.reg 21 = base+n^2-1 ∧ z.reg 22 = 0 ∧
      ∀ j, j ≠ 3 → j ≠ 21 → j ≠ 22 → z.reg j = s.reg j := by
  have hone : 1 < radix P n := by omega
  have hsquare : n*n < radix P n := by rw [← pow_two]; omega
  have hsum : base+n*n < radix P n := by rwa [← pow_two]
  have hsub : (base+n*n+radix P n - 1) % radix P n = base+n^2-1 := by
    rw [← pow_two, show base+n^2+radix P n-1 = radix P n + (base+n^2-1) by omega,
      Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]
  refine ⟨_,straight_exec P X Y outputSetup tape s,rfl,?_,?_,?_,?_,?_⟩
  · simp [outputSetup,calculate,Prim.eval,Data.write,Nat.mod_eq_of_lt hone]
  · simp [outputSetup,calculate,Prim.eval,Data.write,h20]
  · simp (config := {decide := true}) only [outputSetup,calculate,Prim.eval,Data.write,Op.eval,
      if_false,if_true,h20,h0,Nat.mod_eq_of_lt hone,Nat.mod_eq_of_lt hsquare,
      Nat.mod_eq_of_lt hsum,hsub]
  · simp [outputSetup,calculate,Prim.eval,Data.write]
  · intro j h3 h21 h22
    simp [outputSetup,calculate,Prim.eval,Data.write,h3,h21,h22]

private theorem body_exec (w : ℕ → Fin (radix P n)) (s : Data) (x : Cell n)
    (space : 2*n^2 < radix P n) (hi : i < n^2)
    (h0 : s.reg 0 = n) (h3 : s.reg 3 = 1) (h22 : s.reg 22 = 2*i)
    (hread : s.mem (s.reg 20) = (indexCell n x).val) :
    ∃ z, Exec P X Y w (straight outputBody) s 7 z ∧
      (∀ j, j ≠ 22 → j ≠ 23 → j ≠ 24 → z.reg j = s.reg j) ∧
      z.reg 22 = 2*(i+1) ∧
      ∀ j, z.mem j = if j = 2*i+1 then x.2.val else
        if j = 2*i then x.1.val else s.mem j := by
  have hm : (indexCell n x).val < radix P n := (indexCell n x).isLt.trans_le (by omega)
  have hf := x.1.isLt.trans (input_fits P)
  have hs := x.2.isLt.trans (input_fits P)
  have hj : 2*i+1 < radix P n := by omega
  have hj' : 2*i+1+1 < radix P n := by omega
  refine ⟨_,straight_exec P X Y outputBody w s,?_,?_,?_⟩
  · intro j h22' h23 h24
    simp [outputBody,calculate,Prim.eval,Data.write,Data.store,h22',h23,h24]
  · simp (config := {decide := true}) only [outputBody,calculate,Prim.eval,Data.write,Data.store,
      Op.eval,if_false,if_true,h22,h3,Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt hj']
    omega
  · intro j
    simp (config := {decide := true}) only [outputBody,calculate,Prim.eval,Data.write,Data.store,
      Op.eval,if_false,if_true,h22,h3,h0,hread,Nat.mod_eq_of_lt hm,indexCell_div,indexCell_rem,
      Nat.mod_eq_of_lt hf,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hj]

def outsideOutput (j : ℕ) := j ≠ 3 ∧ (j < 20 ∨ 24 < j)

def pairWritten (z : Data) (i : ℕ) (x : Cell n) : Prop :=
  z.mem (2*i) = x.1.val ∧ z.mem (2*i+1) = x.2.val

/-- Formal postcondition for the emitting loop. The protected memory suffix
can include the next source address even when the arrays overlap. -/
theorem exec_outputLoop (tape : ℕ → Fin (radix P n)) (s : Data)
    (order : Fin (n^2) → Cell n) (pos : 0 < base) (below : n^2 ≤ base)
    (space : base+n^2 < radix P n)
    (h0 : s.reg 0 = n) (h20 : s.reg 20 = base)
    (ids : ∀ k, s.mem (base+k.val) = (indexCell n (order k)).val) :
    ∃ z, Exec P X Y tape outputLoop s (outputTime n) z ∧
      (∀ k, pairWritten z k.val (order k)) ∧
      (∀ j, 2*n^2 ≤ j → z.mem j = s.mem j) ∧
      (∀ j, outsideOutput j → z.reg j = s.reg j) ∧
      z.reg 20 = base+n^2 ∧ z.reg 22 = 2*n^2 := by
  obtain ⟨a,hinit,amem,a3,a20,a21,a22,arep⟩ := setup_exec P X Y tape s pos space h0 h20
  let I := fun (i : ℕ) (b : Data) =>
    b.reg 22 = 2*i ∧
    (∀ j, outsideOutput j → b.reg j = s.reg j) ∧
    (∀ k : Fin (n^2), k.val < i → pairWritten b k.val (order k)) ∧
    ∀ j, 2*i ≤ j → b.mem j = s.mem j
  have hI : I 0 a := by
    refine ⟨a22,?_,fun _ hk => (Nat.not_lt_zero _ hk).elim,fun j _ => congrFun amem j⟩
    intro j hj
    unfold outsideOutput at hj
    exact arep _ hj.1 (by omega) (by omega)
  have hstep (i : ℕ) (hi : i < n^2) (b : Data) (w : ℕ → Fin (radix P n))
      (b20 : b.reg 20 = base+i) (b21 : b.reg 21 = base+n^2-1) (b3 : b.reg 3 = 1)
      (inv : I i b) :
      ∃ d, Exec P X Y w (straight outputBody) b 7 d ∧
        d.reg 20 = base+i ∧ d.reg 21 = base+n^2-1 ∧ d.reg 3 = 1 ∧
        I (i+1) (d.write (radix P n) 20 (base+i+1)) := by
    obtain ⟨b22,breg,done,rest⟩ := inv
    have b0 := (breg 0 (by unfold outsideOutput; decide)).trans h0
    have hread : b.mem (b.reg 20) = (indexCell n (order ⟨i,hi⟩)).val := by
      rw [b20,rest _ (by omega)]
      exact ids ⟨i,hi⟩
    obtain ⟨d,hd,regs,next,mem⟩ :=
      body_exec P X Y w b _ (by omega) hi b0 b3 b22 hread
    refine ⟨d,hd,(regs 20 (by decide) (by decide) (by decide)).trans b20,
      (regs 21 (by decide) (by decide) (by decide)).trans b21,
      (regs 3 (by decide) (by decide) (by decide)).trans b3,?_,?_,?_,?_⟩
    · simpa [Data.write] using next
    · intro j hj
      have hkeep := breg j hj
      unfold outsideOutput at hj
      simp [Data.write, show j ≠ 20 by omega]
      exact (regs _ (by omega) (by omega) (by omega)).trans hkeep
    · intro k hk
      change pairWritten d k.val (order k)
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with he|hlt
      · have eq : k = ⟨i,hi⟩ := Fin.ext he
        subst k
        simp [pairWritten,mem]
      · obtain ⟨left,right⟩ := done k hlt
        unfold pairWritten
        rw [mem,mem,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
        exact ⟨left,right⟩
    · intro j hj
      change d.mem j = _
      rw [mem,if_neg (by omega),if_neg (by omega),rest _ (by omega)]
  obtain ⟨z,hloop,end20,_,_,end22,frame,pairs,tail⟩ :=
    exec_range P X Y (dropTape tape 5) a (straight outputBody) I 7
      (cur := 20) (last := 21) (one := 3) (by decide) (by decide)
      (by omega) space a20 a21 a3 hI hstep
  refine ⟨z,?_,fun k => pairs k k.isLt,tail,frame,end20,end22⟩
  rw [show outputTime n = 5+((7+3)*n^2+2) by unfold outputTime; omega]
  exact .seq hinit hloop

theorem emit_space (hP : 2 ≤ P.factor) : 1+n^2+n^2 < radix P n := by
  have hb : (n+1)^3 ≤ (n+1)^(P.factor+1) := Nat.pow_le_pow_right (by omega) (by omega)
  exact lt_of_le_of_lt (by nlinarith [Nat.zero_le (n^3)]) (hb.trans_lt (radix_lower P n))

theorem exec_emitCells (hP : 2 ≤ P.factor) (tape : ℕ → Fin (radix P n)) (s : Data)
    (order : Fin (n^2) → Cell n) (h0 : s.reg 0 = n)
    (ids : ∀ k, s.mem (1+n^2+k.val) = (indexCell n (order k)).val) :
    ∃ z, Exec P X Y tape emitCells s (emitTime n) z ∧
      (∀ k, pairWritten z k.val (order k)) ∧
      (∀ j, 2*n^2 ≤ j → z.mem j = s.mem j) ∧
      (∀ j, outsideOutput j → z.reg j = s.reg j) := by
  have space := emit_space (n := n) P hP
  have hone : 1 < radix P n := by omega
  have hsquare : n*n < radix P n := by rw [← pow_two]; omega
  have hbase : 1+n*n < radix P n := by rw [← pow_two]; omega
  let a := calculate P X Y tape s outputBaseCode
  have ha : Exec P X Y tape (straight outputBaseCode) s 3 a :=
    straight_exec P X Y outputBaseCode tape s
  have frame (j) (hj : outsideOutput j) : a.reg j = s.reg j := by
    unfold outsideOutput at hj
    simp [a,outputBaseCode,calculate,Prim.eval,Data.write,hj.1,show j ≠ 20 by omega]
  have a0 := (frame 0 (by unfold outsideOutput; decide)).trans h0
  have a20 : a.reg 20 = 1+n^2 := by
    simp (config := {decide := true}) only [a,outputBaseCode,calculate,Prim.eval,Data.write,
      Op.eval,if_false,if_true,h0,Nat.mod_eq_of_lt hone,Nat.mod_eq_of_lt hsquare,
      Nat.mod_eq_of_lt hbase,pow_two]
  obtain ⟨z,hz,pairs,tail,regs,_⟩ := exec_outputLoop P X Y (dropTape tape 3) a order
    (by omega) (by omega) space a0 a20 ids
  refine ⟨z,?_,pairs,tail,fun j hj => (regs _ hj).trans (frame _ hj)⟩
  rw [show emitTime n = 3 + outputTime n by unfold emitTime outputTime; omega]
  exact .seq ha hz

/-- Emit from the actual bucket list once the sorted bucket contents and
sample boundaries have been interleaved in the source array. -/
theorem exec_emit_bucket {d : ℕ} [NeZero d] (hP : 2 ≤ P.factor)
    (tape : ℕ → Fin (radix P n)) (s : Data) (x : Cell n → Fin d) (h0 : s.reg 0 = n)
    (ids : let l := bucketOutput x (trueRank X Y)
           ∀ i : Fin l.length, s.mem (1+n^2+i.val) = (indexCell n (l.get i)).val) :
    ∃ z, Exec P X Y tape emitCells s (emitTime n) z ∧ ∀ pc, sortedOutput X Y (z.atPC pc) := by
  let l := bucketOutput x (trueRank X Y)
  have len : l.length = n^2 := bucketOutput_length (trueRank_inj X Y) _
  let order := fun i : Fin (n^2) => l.get (Fin.cast len.symm i)
  obtain ⟨z,hz,written,_⟩ := exec_emitCells P X Y hP tape s order h0
    (fun i => ids (Fin.cast len.symm i))
  exact ⟨z,hz,fun pc => bucket_sortedOutput X Y x (z.atPC pc)
    (fun i => written (Fin.cast len i))⟩

end XYSort.RAM
end

-- Solutions.ActiveRows
section
namespace XYSort
open Module Finset
namespace VertexRows
variable {I E : Type} [Fintype I] [AddCommGroup E] [Module ℝ E]
/-- A linear functional separates a row outside the span of the tight rows.
Follow its negative until the first new constraint becomes tight. -/
private theorem extend (A : I → E) (S : Finset I) (φ : E →ₗ[ℝ] ℝ)
    (feasible : ∀ i, 1 ≤ φ (A i)) (tight : ∀ i ∈ S, φ (A i) = 1)
    {i : I} (outside : A i ∉ Submodule.span ℝ (A '' (S : Set I))) :
    ∃ (T : Finset I) (ψ : E →ₗ[ℝ] ℝ), S.card < T.card ∧
      (∀ i, 1 ≤ ψ (A i)) ∧ ∀ i ∈ T, ψ (A i) = 1 := by
  classical
  obtain ⟨f,hf,ker⟩ := Submodule.exists_le_ker_of_notMem outside
  let g := (f (A i))⁻¹ • f
  have vanishes (j : I) (hj : j ∈ S) : g (A j) = 0 := by
    have mem : A j ∈ Submodule.span ℝ (A '' (S : Set I)) :=
      Submodule.subset_span ⟨j,hj,rfl⟩
    have hzero := LinearMap.mem_ker.mp (ker mem)
    simp [g,hzero]
  let D := univ.filter fun j => 0 < g (A j)
  have hn : D.Nonempty := by
    refine ⟨i,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    simp [g,hf]
  let ratio := fun j => (φ (A j) - 1) / g (A j)
  obtain ⟨j,hj,hmin⟩ := D.exists_min_image ratio hn
  have hpos : 0 < g (A j) := (mem_filter.mp hj).2
  have hnew : j ∉ S := fun h => hpos.ne' (vanishes j h)
  have ht : 0 ≤ ratio j := div_nonneg (sub_nonneg.mpr (feasible j)) hpos.le
  refine ⟨insert j S,φ - ratio j • g,by rw [card_insert_of_notMem hnew]; exact Nat.lt_succ_self _,
    ?_,?_⟩
  · intro k
    rw [LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
    by_cases hk : 0 < g (A k)
    · have h : ratio j ≤ (φ (A k) - 1) / g (A k) :=
        hmin k (mem_filter.mpr ⟨mem_univ _,hk⟩)
      exact le_sub_comm.mpr ((le_div_iff₀ hk).mp h)
    · linarith only [feasible k,mul_nonpos_of_nonneg_of_nonpos ht (le_of_not_gt hk)]
  · intro k hk
    rw [LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
    rcases mem_insert.mp hk with rfl | hk
    · rw [show ratio k * g (A k) = φ (A k) - 1 from div_mul_cancel₀ _ hpos.ne',
        sub_sub_cancel]
    · rw [vanishes k hk,mul_zero,sub_zero,tight k hk]

/-- Maximize the number of simultaneous equalities. All constraint rows
then lie in the span of these tight rows. -/
theorem spanning (A : I → E) (x : E →ₗ[ℝ] ℝ) (feasible : ∀ i, 1 ≤ x (A i)) :
    ∃ (S : Finset I) (φ : E →ₗ[ℝ] ℝ), (∀ i, 1 ≤ φ (A i)) ∧
      (∀ i ∈ S, φ (A i) = 1) ∧ ∀ i, A i ∈ Submodule.span ℝ (A '' (S : Set I)) := by
  classical
  let C := (univ : Finset I).powerset.filter fun S =>
    ∃ φ : E →ₗ[ℝ] ℝ, (∀ i, 1 ≤ φ (A i)) ∧ ∀ i ∈ S, φ (A i) = 1
  have hn : C.Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),x,feasible,by simp⟩⟩
  obtain ⟨S,hS,hmax⟩ := C.exists_max_image Finset.card hn
  obtain ⟨φ,hφ,tight⟩ := (mem_filter.mp hS).2
  refine ⟨S,φ,hφ,tight,?_⟩
  intro i
  by_contra outside
  obtain ⟨T,ψ,hbig,hψ,htight⟩ := extend A S φ hφ tight outside
  exact hbig.not_ge (hmax T (mem_filter.mpr
    ⟨mem_powerset.mpr (subset_univ _),ψ,hψ,htight⟩))

variable {V : Type} [Fintype V]
omit [Fintype I] in
theorem select (R : I → V → ℝ) (S : Finset I)
    (span : Submodule.span ℝ (R '' (S : Set I)) = ⊤) :
    ∃ f : V → I, (∀ j, f j ∈ S) ∧ LinearIndependent ℝ (R ∘ f) := by
  classical
  obtain ⟨b,hb,_,li⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (R '' (S : Set I))
  let e := Fintype.equivFinOfCardEq (show Fintype.card V =
      finrank ℝ (Submodule.span ℝ (R '' (S : Set I))) by rw [span,finrank_top,finrank_pi])
  have chooseRow (j : V) : ∃ i ∈ S, R i = b (e j) := hb (e j)
  choose f hf eq using chooseRow
  refine ⟨f,hf,?_⟩
  rw [show R ∘ f = b ∘ e from funext eq]
  exact li.comp _ e.injective

end VertexRows
end XYSort
end

-- Solutions.TwoArrays
section
namespace XYSort.RAM
theorem keyTime_le_arrayTime (n : ℕ) : keyTime n ≤ arrayTime n :=
  Nat.le_add_right _ _

def blockSlots {n t : ℕ} (ht : arrayTime n ≤ t) (i : Fin (n^2)) : Fin t :=
  ⟨keyTime n + (5*i.val+2),by unfold arrayTime at ht; omega⟩

theorem blockSlots_inj {n t : ℕ} (ht : arrayTime n ≤ t) :
    Function.Injective (blockSlots ht) := by
  intro i j eq
  have hz := congrArg Fin.val eq
  simp only [blockSlots] at hz
  exact Fin.ext (by omega)

theorem twoArrays_key_segment {P : Program} (seg : Segment P 0 (twoArrays.code 0)) :
    Segment P 0 (keyArray.code 0) := by
  rw [twoArrays,Cmd.code] at seg
  exact seg.append_code.1

variable {n : ℕ} (P : Program) (X Y : Fin n → ℝ)
theorem keysAt_eq (hP : 15 ≤ P.factor) {t : ℕ} (ht : keyTime n ≤ t)
    (seg : Segment P 0 (keyArray.code 0)) (w : Words P n t) :
    keysAt P X Y w = w ∘ keySlots ht ∘ indexCell n := by
  obtain ⟨z,exec,_,mem⟩ := exec_keyArray P X Y hP (padWords P w)
  have runeq := exec.runFrom_eq seg
  rw [show (initial n).atPC 0 = start n by rfl,runFrom_start] at runeq
  funext p
  apply Fin.ext
  let i := indexCell n p
  change (run P X Y (padWords P w) (keyTime n)).mem (1+i.val) = (w (keySlots ht i)).val
  rw [runeq,Data.atPC]
  have hslot : 5*i.val+4 < t := (keySlots ht i).isLt
  simp only [mem i.val i.isLt,padWords,dif_pos hslot]
  rfl

private theorem two_array_bound (hP : 15 ≤ P.factor) (n : ℕ) :
    1+n^2+n^2 < radix P n := by
  have h : (n+1)^3 ≤ (n+1)^(P.factor+1) := Nat.pow_le_pow_right (by omega) (by omega)
  exact lt_of_le_of_lt (by nlinarith [Nat.zero_le (n^3)]) (h.trans_lt (radix_lower P n))

/-- The loop preserves the inclusive upper bound and the step register,
leaving its cursor just beyond the first array. -/
theorem exec_keyArray_cursor (hP : 15 ≤ P.factor) (tape : ℕ → Fin (radix P n)) :
    ∃ z, Exec P X Y tape keyArray (initial n) (keyTime n) z ∧
      z.reg 0 = n ∧ z.reg 1 = 1+n^2 ∧ z.reg 2 = n^2 ∧ z.reg 3 = 1 ∧
      ∀ i < n^2, z.mem (1+i) = (tape (5*i+4)).val := by
  let B := radix P n
  have bound : 1+n^2 < B := lt_of_le_of_lt (Nat.le_add_right _ _) (two_array_bound P hP n)
  have one : 1 < B := by omega
  have sq : n*n < B := by rw [← pow_two]; omega
  let s := (((initial n).write B 1 1).write B 2 (n*n)).write B 3 1
  have init : Exec P X Y tape
      (.seq (.const 1 1) (.seq (.bin 2 .mul 0 0) (.const 3 1))) (initial n) 3 s :=
    .seq (.prim (.const 1 1)) (.seq (.prim (.bin 2 .mul 0 0)) (.prim (.const 3 1)))
  have h1 : s.reg 1 = 1 := by simp [s,Data.write,Nat.mod_eq_of_lt one]
  have h2 : s.reg 2 = n^2 := by simp [s,Data.write,Nat.mod_eq_of_lt sq,pow_two]
  have h3 : s.reg 3 = 1 := by simp [s,Data.write,Nat.mod_eq_of_lt one]
  obtain ⟨z,words,hz,regs,mem,_⟩ :=
    exec_fillWords P X Y (dropTape tape 3) s (by decide) h1 (by omega) h3 bound
  refine ⟨z,?_,(regs 0 (by decide) (by decide)).trans rfl,hz,
    (regs 2 (by decide) (by decide)).trans h2,(regs 3 (by decide) (by decide)).trans h3,?_⟩
  · rw [show keyTime n = 3+(5*n^2+2) by unfold keyTime; omega]
    exact .seq init words
  intro i hi
  rw [mem i hi,dropTape,show 3+(5*i+1) = 5*i+4 by omega]

/-- After the second loop, the original key array is intact. -/
theorem exec_twoArrays (hP : 15 ≤ P.factor) (tape : ℕ → Fin (radix P n)) :
    ∃ z, Exec P X Y tape twoArrays (initial n) (arrayTime n) z ∧ z.reg 0 = n ∧
      (∀ i < n^2, z.mem (1+i) = (tape (5*i+4)).val) ∧
      (∀ i < n^2, z.mem (1+n^2+i) = (tape (keyTime n+(5*i+2))).val) := by
  obtain ⟨s,first,h0,h1,h2,h3,keys⟩ := exec_keyArray_cursor P X Y hP tape
  let B := radix P n
  let r := s.write B 2 (s.reg 2 + s.reg 2)
  let tail := dropTape tape (keyTime n)
  have double : Exec P X Y tail (.bin 2 .add 2 2) s 1 r := .prim _
  have bound : 1+n^2+n^2 < B := two_array_bound P hP n
  have r1 : r.reg 1 = 1+n^2 := h1
  have r2 : r.reg 2 = 1+n^2+n^2-1 := by
    have fit : n^2+n^2 < B := by omega
    simp only [r,Data.write,if_true,h2,Nat.mod_eq_of_lt fit]
    omega
  have r3 : r.reg 3 = 1 := h3
  obtain ⟨z,second,_,reg,mem,old⟩ :=
    exec_fillWords P X Y (dropTape tail 1) r (by omega) r1 r2 r3 bound
  refine ⟨z,.seq first (.seq double second),(reg 0 (by decide) (by decide)).trans h0,?_,?_⟩
  · intro i hi
    rw [old _ (Or.inl (by omega))]
    exact keys i hi
  · intro i hi
    rw [mem i hi]
    unfold tail dropTape
    rw [show 1+(5*i+1) = 5*i+2 by omega]

/-- Both arrays in the actual memory of a program beginning with twoArrays,
after exactly arrayTime n steps. -/
theorem run_twoArrays (hP : 15 ≤ P.factor) {t : ℕ} (ht : arrayTime n ≤ t)
    (seg : Segment P 0 (twoArrays.code 0)) (w : Words P n t) :
    let z := run P X Y (padWords P w) (arrayTime n)
    (∀ p : Cell n, z.mem (1+(indexCell n p).val) = (keysAt P X Y w p).val) ∧
    (∀ i : Fin (n^2), z.mem (1+n^2+i.val) = (w (blockSlots ht i)).val) := by
  obtain ⟨z,exec,_,first,second⟩ := exec_twoArrays P X Y hP (padWords P w)
  have runeq := exec.runFrom_eq seg
  rw [show (initial n).atPC 0 = start n by rfl,runFrom_start] at runeq
  have hk := (keyTime_le_arrayTime n).trans ht
  dsimp only
  rw [runeq,keysAt_eq P X Y hP hk (twoArrays_key_segment seg) w]
  constructor
  · intro p
    let i := indexCell n p
    have hs : 5*i.val+4 < t := (keySlots hk i).isLt
    change z.mem (1+i.val) = (w (keySlots hk i)).val
    rw [first _ i.isLt,padWords,dif_pos hs]
    rfl
  · intro i
    have hs : keyTime n + (5*i.val+2) < t := (blockSlots ht i).isLt
    change z.mem (1+n^2+i.val) = _
    rw [second _ i.isLt,padWords,dif_pos hs]
    rfl

end XYSort.RAM
end

-- Solutions.RawArrays
section
namespace XYSort.RAM
open Finset
variable {n t : ℕ} (P : Program) (X Y : Fin n → ℝ)
theorem raw_arrays (hP : 15 ≤ P.factor) (hn : 2 ≤ n)
    (ht : arrayTime n ≤ t) (seg : Segment P 0 (twoArrays.code 0))
    (A : Finset ((Cell n → Fin (radix P n)) × (Fin (sampleLength n) → Fin (radix P n)))) :
    ((univ.filter fun w : Words P n t => (selectionKeys P X Y w,queryWords P X Y w) ∈ A).card:ℝ) /
      Fintype.card (Words P n t) =
      (A.card:ℝ)/Fintype.card ((Cell n → Fin (radix P n)) × (Fin (sampleLength n) → Fin (radix P n))) := by
  have h₁ := (keyTime_le_arrayTime n).trans ht
  let f := keySlots h₁ ∘ indexCell n
  let g := blockSlots ht ∘ Fin.castLE (sampleLength_le hn)
  have hf := (keySlots_inj h₁).comp (indexCell n).injective
  have hg := (blockSlots_inj ht).comp (Fin.castLEEmb (sampleLength_le hn)).injective
  have disj (p : Cell n) (j : Fin (sampleLength n)) : f p ≠ g j := by
    intro eq
    have h := congrArg Fin.val eq
    simp only [f,g,Function.comp_apply,keySlots,blockSlots,keyTime] at h
    have := (indexCell n p).isLt
    omega
  have eq (w : Words P n t) : (selectionKeys P X Y w,queryWords P X Y w) = (w ∘ f,w ∘ g) := by
    obtain ⟨key,query⟩ := run_twoArrays P X Y hP ht seg w
    apply Prod.ext
    · funext p
      apply Fin.ext
      have e := key p
      rw [keysAt_eq P X Y hP h₁ (twoArrays_key_segment seg) w] at e
      exact e
    · funext i
      exact Fin.ext (query (Fin.castLE (sampleLength_le hn) i))
  simp_rw [eq]
  exact joint_slots (radix_pos P n) f g hf hg disj A

end XYSort.RAM
end

-- Solutions.DecodeLoop
section
namespace XYSort.RAM
variable {n : ℕ} (P : Program) (X Y : Fin n → ℝ)
theorem decode_space (hP : 15 ≤ P.factor) (hn : 4 ≤ n) :
    1+3*n^2 < radix P n ∧ (scales n+1)*2^scales n < radix P n ∧
    2^scales n+n^2+1 < radix P n := by
  have size := query_size hn
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at size
  have pow : 2^scales n ≤ n^5 :=
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos (scales n))).trans size
  have cap := radix_power_lt P n (a := 6) (by omega)
  have large : 4*n^5 ≤ n^6 := (Nat.mul_le_mul_right _ hn).trans_eq (pow_succ' n 5).symm
  have lo : n^2 ≤ n^5 := Nat.pow_le_pow_right (by omega) (by decide)
  have pos : 0 < n^2 := Nat.pow_pos (by omega)
  omega

private theorem exec_decodeStep (hP : 15 ≤ P.factor) (hn : 4 ≤ n)
    (tape : ℕ → Fin (radix P n)) (s : Data) (w : Fin (n^2) → Fin (radix P n)) (i : Fin (n^2))
    (h0 : s.reg 0 = n) (h1 : s.reg 1 = 1+2*n^2+i.val)
    (h3 : s.reg 3 = 1) (h5 : s.reg 5 = scales n) (h6 : s.reg 6 = i.val)
    (read : s.mem (1+n^2+i.val) = (w i).val) :
    ∃ z, Exec P X Y tape decodeStep s 17 z ∧
      z.reg 1 = 1+2*n^2+(i.val+1) ∧ z.reg 6 = i.val+1 ∧
      (∀ j < 6, j ≠ 1 → z.reg j = s.reg j) ∧
      ∀ j, z.mem j = if j = 1+2*n^2+i.val then destination i (decodeQueries (scales n) w i)
        else s.mem j := by
  obtain ⟨space,fit,large⟩ := decode_space P hP hn
  obtain ⟨r,exec,mem,regs,out⟩ := destination_exec P X Y tape s w i h0 h3 h5 h6
    read (by omega) fit (by omega)
  let z := ((r.store 1 8).write (radix P n) 1 (r.reg 1 + r.reg 3)).write
    (radix P n) 6 (r.reg 6 + r.reg 3)
  have a : r.reg 1 = 1+2*n^2+i.val := (regs _ (by decide)).trans h1
  have b : r.reg 3 = 1 := (regs _ (by decide)).trans h3
  have c : r.reg 6 = i.val := (regs _ (by decide)).trans h6
  refine ⟨z,.seq exec (.seq (.prim (.store 1 8))
    (.seq (.prim (.bin 1 .add 1 3)) (.prim (.bin 6 .add 6 3)))),?_,?_,?_,?_⟩
  · have h : 1+2*n^2+i.val+1 < radix P n := by omega
    simp [z,Data.write,a,b,Nat.mod_eq_of_lt h]; omega
  · have h : i.val+1 < radix P n := by omega
    simp [z,Data.write,c,b,Nat.mod_eq_of_lt h]
  · intro j hj ne
    simp [z,Data.write,Data.store,ne,show j ≠ 6 by omega,regs j (by omega)]
  · intro j
    simp [z,Data.write,Data.store,mem,a,out]

theorem exec_decodeLoop (hP : 15 ≤ P.factor) (hn : 4 ≤ n)
    (w : Fin (n^2) → Fin (radix P n)) (tape : ℕ → Fin (radix P n)) (s : Data)
    {a m : ℕ} (len : a + m = n^2)
    (h0 : s.reg 0 = n) (h1 : s.reg 1 = 1+2*n^2+a) (h2 : s.reg 2 = 3*n^2)
    (h3 : s.reg 3 = 1) (h5 : s.reg 5 = scales n) (h6 : s.reg 6 = a)
    (read : ∀ i : Fin (n^2), s.mem (1+n^2+i.val) = (w i).val) :
    ∃ z, Exec P X Y tape decodeLoop s (19*m+2) z ∧
      z.reg 1 = 1+3*n^2 ∧ z.reg 6 = n^2 ∧ (∀ j < 6, j ≠ 1 → z.reg j = s.reg j) ∧
      (∀ i : Fin (n^2), a ≤ i.val →
        z.mem (1+2*n^2+i.val) = destination i (decodeQueries (scales n) w i)) ∧
      (∀ j, j < 1+2*n^2+a ∨ 1+3*n^2 ≤ j → z.mem j = s.mem j) := by
  induction m generalizing a tape s with
  | zero =>
    exact ⟨s,.whileFalse (by omega),by omega,by omega,fun _ _ _ => rfl,
      fun i h => by omega,fun _ _ => rfl⟩
  | succ m ih =>
    let i : Fin (n^2) := ⟨a,by omega⟩
    obtain ⟨r,step,r1,r6,regs,mem⟩ := exec_decodeStep P X Y hP hn
      (dropTape tape 1) s w i h0 h1 h3 h5 h6 (read i)
    have next (j : Fin (n^2)) : r.mem (1+n^2+j.val) = (w j).val := by
      rw [mem,if_neg (by omega),read]
    obtain ⟨z,loop,z1,z6,rest,inside,outside⟩ := ih (dropTape tape 19) r (a := a+1)
      (by omega) ((regs _ (by decide) (by decide)).trans h0) r1
      ((regs _ (by decide) (by decide)).trans h2) ((regs _ (by decide) (by decide)).trans h3)
      ((regs _ (by decide) (by decide)).trans h5) r6 next
    refine ⟨z,?_,z1,z6,fun j hj ne => (rest j hj ne).trans (regs j hj ne),?_,?_⟩
    · rw [show 19*(m+1)+2 = 1+17+1+(19*m+2) by omega]
      exact .whileTrue (by omega) step loop
    · intro j hj
      rcases hj.eq_or_lt with eq|lt
      · have e : i = j := Fin.ext eq
        subst j
        rw [outside _ (Or.inl (by dsimp [i]; omega)),mem,if_pos rfl]
      · exact inside _ lt
    · intro j hj
      rw [outside j (by omega),mem,if_neg (by dsimp [i]; omega)]

private theorem exec_decodeInit (hP : 15 ≤ P.factor) (hn : 4 ≤ n)
    (tape : ℕ → Fin (radix P n)) (s : Data) (h0 : s.reg 0 = n) :
    ∃ z, Exec P X Y tape (straight decodeInit) s 6 z ∧
      z.reg 0 = n ∧ z.reg 1 = 1+2*n^2 ∧ z.reg 2 = 3*n^2 ∧
      z.reg 3 = 1 ∧ z.reg 4 = s.reg 4 ∧ z.reg 5 = s.reg 5 ∧ z.reg 6 = 0 ∧ z.mem = s.mem := by
  have h := (decode_space P hP hn).1
  have a : n*n < radix P n := by rw [← pow_two]; omega
  have b : n*n+n*n < radix P n := by rw [← pow_two]; omega
  have c : n*n+n*n+n*n < radix P n := by rw [← pow_two]; omega
  have d : n*n+n*n+1 < radix P n := by rw [← pow_two]; omega
  have e : 1 < radix P n := by omega
  refine ⟨_,straight_exec P X Y decodeInit tape s,?_⟩
  simp (config := {decide := true}) only [decodeInit,calculate,Prim.eval,Data.write,Op.eval,
    if_false,if_true,h0,Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b,Nat.mod_eq_of_lt c,
    Nat.mod_eq_of_lt d,Nat.mod_eq_of_lt e,Nat.zero_mod,pow_two]
  simp; omega

/-- Decode the entire second array into the next n² words. The caller
may retain the sample length in r4. All other memory is unchanged. -/
theorem exec_decodeArray (hP : 15 ≤ P.factor) (hn : 4 ≤ n)
    (tape : ℕ → Fin (radix P n)) (s : Data) (w : Fin (n^2) → Fin (radix P n))
    (h0 : s.reg 0 = n) (h5 : s.reg 5 = scales n)
    (read : ∀ i : Fin (n^2), s.mem (1+n^2+i.val) = (w i).val) :
    ∃ z, Exec P X Y tape decodeArray s (decodeTime n) z ∧
      z.reg 0 = n ∧ z.reg 1 = 1+3*n^2 ∧ z.reg 4 = s.reg 4 ∧
      z.reg 5 = scales n ∧ z.reg 6 = n^2 ∧
      (∀ i : Fin (n^2), z.mem (1+2*n^2+i.val) = destination i (decodeQueries (scales n) w i)) ∧
      (∀ j, j < 1+2*n^2 ∨ 1+3*n^2 ≤ j → z.mem j = s.mem j) := by
  obtain ⟨r,init,r0,r1,r2,r3,r4,r5,r6,mem⟩ := exec_decodeInit P X Y hP hn tape s h0
  obtain ⟨z,loop,z1,z6,regs,inside,outside⟩ :=
    exec_decodeLoop P X Y hP hn w (dropTape tape 6) r (a := 0) (m := n^2)
      (zero_add _) r0 r1 r2 r3 (r5.trans h5) r6 (by rw [mem]; exact read)
  refine ⟨z,?_,(regs _ (by decide) (by decide)).trans r0,z1,
    (regs _ (by decide) (by decide)).trans r4,(regs _ (by decide) (by decide)).trans
    (r5.trans h5),z6,fun i => inside i (Nat.zero_le _),?_⟩
  · rw [show decodeTime n = 6 + (19*n^2+2) by unfold decodeTime; omega]
    exact .seq init loop
  · intro j hj
    rw [outside j hj,mem]

end XYSort.RAM
end

-- Solutions.ScaleSetup
section
namespace XYSort.RAM
variable {n : ℕ} (P : Program) (X Y : Fin n → ℝ)
private theorem exec_logStep (tape : ℕ → Fin (radix P n)) (s : Data)
    {i : ℕ} (h3 : s.reg 3 = 1) (h5 : s.reg 5 = i)
    (space : 2^(i+1)+1 < radix P n) :
    ∃ z, Exec P X Y tape (straight logStep) s 3 z ∧
      z.reg 2 = 2^(i+1)+1 ∧ z.reg 5 = i+1 ∧
      (∀ j, j ≠ 2 → j ≠ 5 → z.reg j = s.reg j) ∧ z.mem = s.mem := by
  have h : i+1 < 2^(i+1) := Nat.lt_two_pow_self
  have a : i+1 < radix P n := by omega
  have b : 2^(i+1) < radix P n := by omega
  refine ⟨_,straight_exec P X Y logStep tape s,?_,?_,?_,rfl⟩
  · simp (config := {decide := true}) only [logStep,calculate,Prim.eval,Data.write,Op.eval,
      if_false,if_true,h3,h5,Nat.shiftLeft_eq,one_mul,Nat.mod_eq_of_lt a,
      Nat.mod_eq_of_lt b,Nat.mod_eq_of_lt space]
  · simp [logStep,calculate,Prim.eval,Data.write,Op.eval,h3,h5,Nat.mod_eq_of_lt a]
  · intro j h2 h5'
    simp [logStep,calculate,Prim.eval,Data.write,h2,h5']

private theorem exec_logLoop (tape : ℕ → Fin (radix P n)) (s : Data)
    {x i m : ℕ} (len : i+m = Nat.clog 2 x)
    (h1 : s.reg 1 = x) (h2 : s.reg 2 = 2^i+1) (h3 : s.reg 3 = 1) (h5 : s.reg 5 = i)
    (space : 2^(Nat.clog 2 x)+1 < radix P n) :
    ∃ z, Exec P X Y tape logLoop s (5*m+2) z ∧ z.reg 5 = Nat.clog 2 x ∧
      (∀ j, j ≠ 2 → j ≠ 5 → z.reg j = s.reg j) ∧ z.mem = s.mem := by
  induction m generalizing i s tape with
  | zero =>
    have hx := Nat.le_pow_clog (show 1 < 2 by decide) x
    rw [← len,Nat.add_zero] at hx
    exact ⟨s,.whileFalse (by omega),by omega,fun _ _ _ => rfl,rfl⟩
  | succ m ih =>
    have lt : i < Nat.clog 2 x := by omega
    have test : 2^i < x := (Nat.lt_clog_iff_pow_lt (by decide)).mp lt
    have pw := Nat.pow_le_pow_right (by decide : 0 < 2) (show i+1 ≤ Nat.clog 2 x from lt)
    obtain ⟨r,step,r2,r5,regs,mem⟩ := exec_logStep P X Y (dropTape tape 1) s h3 h5 (by omega)
    obtain ⟨z,loop,z5,rest,mem'⟩ := ih (dropTape tape 5) r (i := i+1) (by omega)
      ((regs _ (by decide) (by decide)).trans h1) r2
      ((regs _ (by decide) (by decide)).trans h3) r5
    refine ⟨z,?_,z5,fun j a b => (rest j a b).trans (regs j a b),mem'.trans mem⟩
    rw [show 5*(m+1)+2 = 1+3+1+(5*m+2) by omega]
    exact .whileTrue (by omega) step loop

theorem exec_logSetup (tape : ℕ → Fin (radix P n)) (s : Data) {x : ℕ}
    (h1 : s.reg 1 = x) (h3 : s.reg 3 = 1)
    (space : 2^(Nat.clog 2 x)+1 < radix P n) :
    ∃ z, Exec P X Y tape logSetup s (logTime x) z ∧ z.reg 5 = Nat.clog 2 x ∧
      (∀ j, j ≠ 2 → j ≠ 5 → z.reg j = s.reg j) ∧ z.mem = s.mem := by
  let code : List Prim := [.const 2 2,.const 5 0]
  let r := calculate P X Y tape s code
  have two : 2 < radix P n := by have := Nat.two_pow_pos (Nat.clog 2 x); omega
  have r2 : r.reg 2 = 2^0+1 := by simp [r,code,calculate,Prim.eval,Data.write,Nat.mod_eq_of_lt two]
  have r5 : r.reg 5 = 0 := by simp [r,code,calculate,Prim.eval,Data.write]
  have regs (j : ℕ) (a : j ≠ 2) (b : j ≠ 5) : r.reg j = s.reg j := by
    simp [r,code,calculate,Prim.eval,Data.write,a,b]
  obtain ⟨z,loop,z5,rest,mem⟩ := exec_logLoop P X Y (dropTape tape 2) r
    (zero_add (Nat.clog 2 x)) ((regs _ (by decide) (by decide)).trans h1) r2
    ((regs _ (by decide) (by decide)).trans h3) r5 space
  refine ⟨z,?_,z5,fun j a b => (rest j a b).trans (regs j a b),mem⟩
  rw [show logTime x = 2+(5*Nat.clog 2 x+2) by unfold logTime; omega]
  exact .seq (straight_exec P X Y code tape s) loop

private theorem scale_bound (hP : 15 ≤ P.factor) (hn : 4 ≤ n) {x : ℕ} (hx : x ≤ n^2) :
    2^(Nat.clog 2 x)+1 < radix P n := by
  have cap := (decode_space P hP hn).1
  by_cases h : 1 < x
  · have pos : 0 < Nat.clog 2 x := Nat.clog_pos (by decide) h
    have pre := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) h
    have grow : 2^(Nat.clog 2 x) = 2^(Nat.clog 2 x).pred*2 := by
      rw [← pow_succ]
      exact congrArg (fun t => 2^t) (Nat.succ_pred_eq_of_pos pos).symm
    omega
  · have zero : Nat.clog 2 x ≤ 0 := Nat.clog_le_of_le_pow (by simp; omega)
    rw [Nat.eq_zero_of_le_zero zero,pow_zero]
    have : 0 < n^2 := Nat.pow_pos (by omega)
    omega

private theorem exec_sampleCode (hP : 15 ≤ P.factor) (hn : 4 ≤ n)
    (tape : ℕ → Fin (radix P n)) (s : Data)
    (h0 : s.reg 0 = n) (h3 : s.reg 3 = 1) (h5 : s.reg 5 = ell n) :
    ∃ z, Exec P X Y tape (straight sampleCode) s 7 z ∧
      z.reg 0 = n ∧ z.reg 1 = sampleLength n ∧ z.reg 3 = 1 ∧
      z.reg 4 = sampleLength n ∧ z.mem = s.mem := by
  let e := ell n * ell n
  let f := e * e
  have hden : f*f = sampleDenom n := by unfold f e sampleDenom Lpar; ring
  have he : ell n ≤ n^2 := Nat.clog_le_of_le_pow
    ((show 2*n ≤ n^2 by nlinarith).trans Nat.lt_two_pow_self.le)
  have he2 : e ≤ n^4 := (Nat.mul_le_mul he he).trans_eq (by ring)
  have he4 : f ≤ n^8 := (Nat.mul_le_mul he2 he2).trans_eq (by ring)
  have he8 : f*f ≤ n^16 := (Nat.mul_le_mul he4 he4).trans_eq (by ring)
  have a := he2.trans_lt (radix_power_lt P n (by omega))
  have b := he4.trans_lt (radix_power_lt P n (by omega))
  have c := he8.trans_lt (radix_power_lt P n (by omega))
  have cap := (decode_space P hP hn).1
  have d : n*n < radix P n := by rw [← pow_two]; omega
  have g : n*n+1 < radix P n := by rw [← pow_two]; omega
  have q : (n*n+1)/(f*f) < radix P n := (Nat.div_le_self _ _).trans_lt g
  have size : sampleLength n = (n*n+1)/(f*f) := by rw [sampleLength,hden,pow_two]
  unfold f e at b c q size
  unfold e at a
  refine ⟨_,straight_exec P X Y sampleCode tape s,?_⟩
  simp (config := {decide := true}) only [sampleCode,calculate,Prim.eval,Data.write,Op.eval,
    if_false,if_true,h0,h3,h5,Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b,Nat.mod_eq_of_lt c,
    Nat.mod_eq_of_lt d,Nat.mod_eq_of_lt g,Nat.mod_eq_of_lt q,size,mul_one,and_self]

/-- Starting from n alone, compute the actual sample length and the
number of scales. Both logarithms are loops in the fixed program. -/
theorem exec_scaleSetup (hP : 15 ≤ P.factor) (hn : 4 ≤ n)
    (tape : ℕ → Fin (radix P n)) (s : Data) (h0 : s.reg 0 = n) :
    ∃ z, Exec P X Y tape scaleSetup s (scaleTime n) z ∧
      z.reg 0 = n ∧ z.reg 4 = sampleLength n ∧ z.reg 5 = scales n ∧ z.mem = s.mem := by
  let r := calculate P X Y tape s scaleInit
  have cap := (decode_space P hP hn).1
  have small : 2*n ≤ n^2 := by nlinarith
  have one : 1 < radix P n := by omega
  have fit : n+n < radix P n := by omega
  have r1 : r.reg 1 = 2*n := by
    simp [r,scaleInit,calculate,Prim.eval,Data.write,Op.eval,h0,Nat.mod_eq_of_lt fit,two_mul]
  have r3 : r.reg 3 = 1 := by
    simp [r,scaleInit,calculate,Prim.eval,Data.write,Nat.mod_eq_of_lt one]
  let tail := dropTape tape 2
  obtain ⟨v,log₁,v5,reg,mem⟩ := exec_logSetup P X Y tail r r1 r3 (scale_bound P hP hn small)
  let tail' := dropTape tail (logTime (2*n))
  obtain ⟨u,sample,u0,u1,u3,u4,um⟩ := exec_sampleCode P X Y hP hn tail' v
    ((reg _ (by decide) (by decide)).trans h0) ((reg _ (by decide) (by decide)).trans r3) v5
  obtain ⟨z,log₂,z5,rest,zm⟩ := exec_logSetup P X Y (dropTape tail' 7) u u1 u3
    (scale_bound P hP hn (sampleLength_le (by omega)))
  exact ⟨z,.seq (straight_exec P X Y scaleInit tape s) (.seq log₁ (.seq sample log₂)),
    (rest _ (by decide) (by decide)).trans u0, (rest _ (by decide) (by decide)).trans u4,
    z5,zm.trans (um.trans mem)⟩

end XYSort.RAM
end

-- Solutions.CofactorBound
section
namespace XYSort
open Matrix Finset
/-- D bounds the ratio of any absolute minor to any nonzero absolute
minor. Injective index maps allow arbitrary orderings of rows and columns. -/
def MinorBound {m q : ℕ} (F : Fin m → Fin q → ℝ) (D : ℝ) : Prop :=
  1 ≤ D ∧ ∀ (r t : ℕ) (f : Fin r → Fin m) (c : Fin r → Fin q)
    (g : Fin t → Fin m) (b : Fin t → Fin q),
    Function.Injective f → Function.Injective c →
    Function.Injective g → Function.Injective b →
    (Matrix.of (fun i j => F (g i) (b j))).det ≠ 0 →
    |(Matrix.of (fun i j => F (f i) (c j))).det| ≤
      D * |(Matrix.of (fun i j => F (g i) (b j))).det|

theorem MinorBound.entry {m q : ℕ} {F : Fin m → Fin q → ℝ} {D : ℝ}
    (h : MinorBound F D) (i : Fin m) (j : Fin q) : |F i j| ≤ D := by
  have ht := h.2 1 0 (fun _ => i) (fun _ => j) (fun _ => i) (fun _ => j)
    (Function.injective_of_subsingleton _) (Function.injective_of_subsingleton _)
    (Function.injective_of_subsingleton _) (Function.injective_of_subsingleton _)
    (by rw [det_isEmpty]; exact one_ne_zero)
  simpa only [det_fin_one,of_apply,det_isEmpty,abs_one,mul_one] using ht

/-- If an invertible minor has unit right hand side, each coordinate of
its solution is a sum of signed cofactors divided by that minor. -/
theorem cofactor_bound {m q r : ℕ} {F : Fin m → Fin q → ℝ} {D : ℝ}
    (bound : MinorBound F D) (f : Fin r → Fin m) (c : Fin r → Fin q)
    (hf : Function.Injective f) (hc : Function.Injective c)
    (det : (Matrix.of (fun i j => F (f i) (c j))).det ≠ 0)
    (u : Fin r → ℝ) (hu : ∀ i, ∑ j, F (f i) (c j) * u j = 1) :
    ∀ j, |u j| ≤ (r:ℝ)*D := by
  cases r with
  | zero => exact fun j => Fin.elim0 j
  | succ n =>
    intro j
    let A := Matrix.of fun i k => F (f i) (c k)
    have ha : A *ᵥ u = (fun _ => 1) := funext hu
    have hco (i : Fin (n+1)) : |A.adjugate j i| ≤ D * |A.det| := by
      rw [adjugate_fin_succ_eq_det_submatrix,abs_mul,abs_neg_one_pow,one_mul]
      exact bound.2 n (n+1) (f ∘ i.succAbove) (c ∘ j.succAbove) f c
        (hf.comp Fin.succAbove_right_injective) (hc.comp Fin.succAbove_right_injective)
        hf hc det
    have he : A.det * u j = ∑ i, A.adjugate j i := by
      have eq : A.adjugate *ᵥ (fun _ => 1) = A.det • u := by
        rw [← ha,mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec]
      simpa only [mulVec,dotProduct,mul_one,Pi.smul_apply,smul_eq_mul] using congrFun eq.symm j
    apply le_of_mul_le_mul_left _ (abs_pos.mpr (show A.det ≠ 0 from det))
    rw [← abs_mul,he]
    calc
      _ ≤ ∑ i, |A.adjugate j i| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin (n+1), D * |A.det| := sum_le_sum (fun i _ => hco i)
      _ = |A.det| * ((↑(n+1) : ℝ)*D) := by
        rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
        ring

end XYSort
end

-- Solutions.MinorRatio
section
namespace XYSort
open Finset
noncomputable section
variable {m q : ℕ} (F : Fin m → Fin q → ℝ)
theorem minMinor_mem : minMinor F ∈ minorValues F := min'_mem _ _

theorem maxMinor_mem : maxMinor F ∈ minorValues F := max'_mem _ _

theorem minMinor_pos : 0 < minMinor F := ((mem_minorValues F _).mp (minMinor_mem F)).1

theorem minMinor_le_one : minMinor F ≤ 1 := min'_le _ _ (empty_minor F)

theorem one_le_maxMinor : 1 ≤ maxMinor F := le_max' _ _ (empty_minor F)

theorem one_le_minorRatio : 1 ≤ minorRatio F := by
  rw [minorRatio,le_div_iff₀ (minMinor_pos F),one_mul]
  exact (minMinor_le_one F).trans (one_le_maxMinor F)

theorem minorRatio_pos : 0 < minorRatio F := zero_lt_one.trans_le (one_le_minorRatio F)

/-- The ratio is attained by two actual minors, including when either
one is the empty minor. -/
theorem minorRatio_attained :
    ∃ (r t : ℕ) (f : Fin r → Fin m) (c : Fin r → Fin q)
        (g : Fin t → Fin m) (b : Fin t → Fin q),
      Function.Injective f ∧ Function.Injective c ∧ Function.Injective g ∧
      Function.Injective b ∧ (Matrix.of (fun i j => F (g i) (b j))).det ≠ 0 ∧
      minorRatio F = |(Matrix.of (fun i j => F (f i) (c j))).det| /
        |(Matrix.of (fun i j => F (g i) (b j))).det| := by
  obtain ⟨_,r,f,c,hf,hc,eq₁⟩ := (mem_minorValues F _).mp (maxMinor_mem F)
  obtain ⟨pos,t,g,b,hg,hb,eq₂⟩ := (mem_minorValues F _).mp (minMinor_mem F)
  refine ⟨r,t,f,c,g,b,hf,hc,hg,hb,abs_pos.mp (eq₂.symm ▸ pos),?_⟩
  rw [eq₁,eq₂,minorRatio]

/-- D(F) controls every minor ratio, with a zero numerator allowed. -/
theorem minorRatio_bound : MinorBound F (minorRatio F) := by
  refine ⟨one_le_minorRatio F,?_⟩
  intro r t f c g b hf hc hg hb ne
  let x := |(Matrix.of (fun i j => F (f i) (c j))).det|
  let y := |(Matrix.of (fun i j => F (g i) (b j))).det|
  have my : y ∈ minorValues F :=
    (mem_minorValues F _).mpr ⟨abs_pos.mpr ne,t,g,b,hg,hb,rfl⟩
  have low : minMinor F ≤ y := min'_le _ _ my
  have high : x ≤ maxMinor F := by
    rcases (abs_nonneg (Matrix.of (fun i j => F (f i) (c j))).det).eq_or_lt with h|h
    · exact (show x = 0 from h.symm).le.trans (zero_le_one.trans (one_le_maxMinor F))
    · exact le_max' _ _ ((mem_minorValues F x).mpr ⟨h,r,f,c,hf,hc,rfl⟩)
  calc
    x ≤ maxMinor F := high
    _ = minorRatio F * minMinor F := (div_mul_cancel₀ _ (minMinor_pos F).ne').symm
    _ ≤ minorRatio F * y := mul_le_mul_of_nonneg_left low (minorRatio_pos F).le

end
end XYSort
end

-- Solutions.SharedRows
section
namespace XYSort.Claim55
open Matrix Finset
variable {ι κ : Type} [Fintype κ] [DecidableEq κ] {m q : ι → ℕ}
noncomputable def component (P : Matrix κ κ ℤ) (g e : κ → ℤ) :=
  ∑ j, (∑ t, (g t:ℝ) * (P.map (Int.cast : ℤ → ℝ))⁻¹ t j) * (e j:ℝ)

structure Shared (κ : Type) [Fintype κ] [DecidableEq κ]
    (F : ∀ i, Fin (m i) → Fin (q i) → ℝ) (L : ℕ) where
  P : Matrix κ κ ℤ
  unit : IsUnit (P.map (Int.cast : ℤ → ℝ))
  label : ι → ℕ
  unique : Function.Injective label
  G : ∀ i, Fin (m i) → κ → ℤ
  E : ∀ i, Fin (q i) → κ → ℤ
  R : ∀ i, Fin (m i) → Fin (q i) → ℤ
  bp : ∀ i j, (P i j).natAbs ≤ L
  bg : ∀ i j a, (G i j a).natAbs ≤ L
  be : ∀ i k a, (E i k a).natAbs ≤ L
  br : ∀ i j k, (R i j k).natAbs ≤ L
  entry : ∀ i j k, F i j k = (R i j k:ℝ) + component P (G i j) (E i k)
  upper : ∀ i h, label i < label h → ∀ j k, component P (G i j) (E h k) = 0

namespace Shared
variable {F : ∀ i, Fin (m i) → Fin (q i) → ℝ} {L : ℕ}
    (A : Shared κ F L) {r : ι → ℕ}
    (f : ∀ i, Fin (r i) → Fin (m i)) (c : ∀ i, Fin (r i) → Fin (q i))
abbrev Index (r : ι → ℕ) := Σ i, Fin (r i)

def left : Matrix (Index r) κ ℤ := Matrix.of fun x => A.G x.1 (f x.1 x.2)

def top : Matrix κ (Index r) ℤ := Matrix.of fun t x => - A.E x.1 (c x.1 x.2) t

variable [DecidableEq ι]
def localPart : Matrix (Index r) (Index r) ℤ :=
  Matrix.of fun x y => if h : x.1 = y.1 then
    A.R x.1 (f x.1 x.2) (h.symm ▸ (c y.1 y.2)) else 0

def augmented : Matrix (κ ⊕ Index r) (κ ⊕ Index r) ℤ :=
  fromBlocks A.P (A.top c) (A.left f) (A.localPart f c)

theorem augmented_bound (x y : κ ⊕ Index r) : (A.augmented f c x y).natAbs ≤ L := by
  cases x with
  | inl x =>
    cases y with
    | inl y => exact A.bp x y
    | inr y =>
      change (-A.E y.1 (c y.1 y.2) x).natAbs ≤ L
      rw [Int.natAbs_neg]
      exact A.be _ _ _
  | inr x =>
    cases y with
    | inl y => exact A.bg _ _ _
    | inr y =>
      change (A.localPart f c x y).natAbs ≤ L
      rw [localPart,of_apply]
      split
      · exact A.br _ _ _
      · exact Nat.zero_le _

omit [DecidableEq ι] in
theorem mul_entry (i h : ι) (j : Fin (r i)) (k : Fin (r h)) :
    (((A.left f).map (Int.cast : ℤ → ℝ) * (A.P.map (Int.cast : ℤ → ℝ))⁻¹) *
      (A.top c).map (Int.cast : ℤ → ℝ)) ⟨i,j⟩ ⟨h,k⟩ =
      -component A.P (A.G i (f i j)) (A.E h (c h k)) := by
  simp only [Matrix.mul_apply,left,top,Matrix.map_apply,of_apply,
    Int.cast_neg,mul_neg,sum_neg_distrib,component]

end Shared
end XYSort.Claim55
end

-- Solutions.SharedPivot
section
namespace XYSort.Claim55
open Matrix Finset
variable {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    {r : ι → ℕ}
noncomputable def schur {μ : Type} (P : Matrix κ κ ℤ)
    (E : Matrix κ μ ℤ) (G : Matrix μ κ ℤ) (R : Matrix μ μ ℤ) : Matrix μ μ ℝ :=
  R.map (Int.cast : ℤ → ℝ) - G.map (Int.cast : ℤ → ℝ) *
    (P.map (Int.cast : ℤ → ℝ))⁻¹ * E.map (Int.cast : ℤ → ℝ)

private def fiberEquiv (r : ι → ℕ) (i : ι) :
    Fin (r i) ≃ {a : Σ i, Fin (r i) // a.1 = i} where
  toFun x := ⟨⟨i,x⟩,rfl⟩
  invFun a := Fin.cast (congrArg r a.2) a.val.2
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨j,x⟩,h⟩
    change j = i at h
    subst j
    rfl

/-- A lower triangular family indexed by arbitrary injective block labels.
The determinant formula includes empty diagonal blocks. -/
theorem blocks_det (S : Matrix (Σ i, Fin (r i)) (Σ i, Fin (r i)) ℝ)
    (label : ι → ℕ) (inj : Function.Injective label)
    (B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℝ)
    (diag : ∀ i x y, S ⟨i,x⟩ ⟨i,y⟩ = B i x y)
    (tri : ∀ i j, label i < label j → ∀ x y, S ⟨i,x⟩ ⟨j,y⟩ = 0) :
    S.det = ∏ i, (B i).det := by
  let : LinearOrder ι := LinearOrder.lift' (fun i => OrderDual.toDual (label i)) inj
  have upper : S.BlockTriangular Sigma.fst := by
    intro i j h
    exact tri i.1 j.1 h i.2 j.2
  refine upper.det_fintype.trans (prod_congr rfl ?_)
  intro i _
  rw [← det_submatrix_equiv_self (fiberEquiv r i)]
  congr 1
  ext x y
  exact diag i x y

/-- One Schur complement accounts for the pivot matrix common to all
blocks. In particular there is only one factor of det P in the identity. -/
theorem shared_det (P : Matrix κ κ ℤ) (u : IsUnit (P.map (Int.cast : ℤ → ℝ)))
    (E : Matrix κ (Σ i, Fin (r i)) ℤ) (G : Matrix (Σ i, Fin (r i)) κ ℤ)
    (R : Matrix (Σ i, Fin (r i)) (Σ i, Fin (r i)) ℤ)
    (label : ι → ℕ) (inj : Function.Injective label)
    (B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℝ)
    (diag : ∀ i x y, schur P E G R ⟨i,x⟩ ⟨i,y⟩ = B i x y)
    (tri : ∀ i j, label i < label j → ∀ x y, schur P E G R ⟨i,x⟩ ⟨j,y⟩ = 0) :
    ((Matrix.fromBlocks P E G R).det:ℝ) = (P.det:ℝ) * ∏ i, (B i).det := by
  let f := (Int.cast : ℤ → ℝ)
  let : Invertible (P.map f) := u.invertible
  have cast : (Matrix.fromBlocks P E G R).map f =
      Matrix.fromBlocks (P.map f) (E.map f) (G.map f) (R.map f) := by
    ext i j
    cases i <;> cases j <;> rfl
  rw [Int.cast_det, Int.cast_det, cast, det_fromBlocks₁₁, invOf_eq_nonsing_inv]
  exact congrArg (fun d => (P.map f).det * d) (blocks_det _ label inj B diag tri)

end XYSort.Claim55
end

-- Solutions.IndependentColumns
section
namespace XYSort
open Module
/-- Restrict the system to a basis of columns. The feasible row values
are unchanged, and the restricted rows span all remaining coordinates. -/
theorem independent_columns {m q : ℕ} (F : Fin m → Fin q → ℝ) (v : Fin q → ℝ)
    (hv : ∀ i, 1 ≤ ∑ j, F i j * v j) :
    ∃ (r : ℕ) (c : Fin r → Fin q), r ≤ q ∧ Function.Injective c ∧
      (∃ u : Fin r → ℝ, ∀ i, 1 ≤ ∑ j, F i (c j) * u j) ∧
      Submodule.span ℝ (Set.range (fun i j => F i (c j))) = ⊤ := by
  classical
  let A := Matrix.of F
  let r := finrank ℝ (Submodule.span ℝ (Set.range A.col))
  obtain ⟨b,mem,span,li⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (Set.range A.col)
  choose c hc using mem
  let B : Matrix (Fin m) (Fin r) ℝ := Matrix.of fun i j => F i (c j)
  have col : B.col = b := funext hc
  have same : Submodule.span ℝ (Set.range B.col) =
      Submodule.span ℝ (Set.range A.col) := by rw [col,span]
  refine ⟨r,c,?_,?_,?_,?_⟩
  · exact A.rank_eq_finrank_span_cols.symm.le.trans A.rank_le_width
  · intro i j h
    exact li.injective ((hc i).symm.trans ((congrArg A.col h).trans (hc j)))
  · have inRange : A.mulVecLin v ∈ LinearMap.range B.mulVecLin := by
      rw [Matrix.range_mulVecLin,same,← Matrix.range_mulVecLin]
      exact ⟨v,rfl⟩
    obtain ⟨u,hu⟩ := inRange
    exact ⟨u, fun i => (hv i).trans_eq (congrFun hu.symm i)⟩
  · change Submodule.span ℝ (Set.range B.row) = ⊤
    apply Submodule.eq_top_of_finrank_eq
    rw [← B.rank_eq_finrank_span_row, B.rank_eq_finrank_span_cols, same, finrank_pi,
      Fintype.card_fin]

end XYSort
end

-- Solutions.TightRows
section
namespace XYSort
open Finset Matrix
/-- Full column rank suffices for the tight-row argument on p.12.
No coordinate sign constraints are needed. -/
theorem tight_rows {m q : ℕ} (F : Fin m → Fin q → ℝ) (v : Fin q → ℝ)
    (feas : ∀ i, 1 ≤ ∑ j, F i j * v j)
    (full : Submodule.span ℝ (Set.range F) = ⊤) :
    ∃ (u : Fin q → ℝ) (f : Fin q → Fin m), Function.Injective f ∧
      (∀ i, 1 ≤ ∑ j, F i j * u j) ∧ (∀ i, ∑ j, F (f i) j * u j = 1) ∧
      (Matrix.of (fun i j => F (f i) j)).det ≠ 0 := by
  let X : (Fin q → ℝ) →ₗ[ℝ] ℝ :=
    ∑ j, v j • (LinearMap.proj j : (Fin q → ℝ) →ₗ[ℝ] ℝ)
  have hX (i : Fin m) : 1 ≤ X (F i) := by
    simpa only [X,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
      LinearMap.proj_apply,mul_comm] using feas i
  obtain ⟨S,φ,hφ,tight,all⟩ := VertexRows.spanning F X hX
  have span : Submodule.span ℝ (F '' (S : Set (Fin m))) = ⊤ := by
    apply top_unique
    rw [← full]
    exact Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact all i)
  obtain ⟨f,hf,li⟩ := VertexRows.select F S span
  have inj : Function.Injective f := fun _ _ h => li.injective (congrArg F h)
  let b := Pi.basisFun ℝ (Fin q)
  let u := fun j => φ (b j)
  have eval (i : Fin m) : ∑ j, F i j * u j = φ (F i) := by
    have h := congrArg φ (b.sum_repr (F i))
    simpa only [b,u,Pi.basisFun_repr,map_sum,map_smul,smul_eq_mul] using h
  have unit : IsUnit (Matrix.of (fun i j => F (f i) j)) :=
    Matrix.linearIndependent_rows_iff_isUnit.mp li
  refine ⟨u,f,inj,?_,?_,(Matrix.isUnit_iff_isUnit_det _ |>.mp unit).ne_zero⟩
  · intro i; rw [eval]; exact hφ i
  · intro i; rw [eval]; exact tight _ (hf i)

/-- Reinsert the columns omitted by the rank reduction, with coefficient zero. -/
theorem pad_columns {m q r : ℕ} (F : Fin m → Fin q → ℝ)
    (c : Fin r → Fin q) (hc : Function.Injective c)
    (u : Fin r → ℝ) {R : ℝ} (hr : 0 ≤ R) (hu : ∀ j, |u j| ≤ R) :
    ∃ z : Fin q → ℝ, (∀ j, |z j| ≤ R) ∧
      ∀ i, (∑ j, F i j * z j) = ∑ k, F i (c k) * u k := by
  let z := fun j => ∑ k, if j = c k then u k else 0
  refine ⟨z,?_,?_⟩
  · intro j
    by_cases h : ∃ k, j = c k
    · obtain ⟨k,rfl⟩ := h
      simpa [z,hc.eq_iff] using hu k
    · push Not at h
      simpa [z,h] using hr
  · intro i
    simp only [z,mul_sum]
    rw [sum_comm]
    simp [mul_ite]

end XYSort
end

-- Solutions.ProjectionError
section
namespace XYSort.ProjectionError
open Ring
variable {R : Type*} [NormedRing R]
private theorem times {A B : R} {a b : ℝ} (ha : ‖A‖ ≤ a) (hb : ‖B‖ ≤ b) :
    ‖A*B‖ ≤ a*b :=
  (norm_mul_le _ _).trans (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))

private theorem sandwich {D X : R} {s x : ℝ} (hd : ‖D‖ ≤ s) (hx : ‖X‖ ≤ x) :
    ‖D*X*D‖ ≤ s^2*x := by
  exact (times (times hd hx) hd).trans_eq (by ring)

/-- If the outer factors change by at most ε, bound the change of the sandwich. -/
private theorem outer {P Q X : R} {ε x : ℝ}
    (hp : ‖P‖ ≤ 1) (hq : ‖Q‖ ≤ 2) (he : ‖Q-P‖ ≤ ε) (hx : ‖X‖ ≤ x) :
    ‖Q*X*Q - P*X*P‖ ≤ 3*x*ε := by
  rw [show Q*X*Q - P*X*P = (Q-P)*X*Q + P*X*(Q-P) by noncomm_ring]
  exact (norm_add_le _ _).trans ((add_le_add (times (times he hx) hq)
    (times (times hp hx) he)).trans_eq (by ring))

variable [HasSummableGeomSeries R]
/-- The inverse estimate follows already from the geometric-series criterion
and the resolvent identity. In particular, the perturbed inverse exists. -/
theorem inverse_error {A B : R} {s ε : ℝ} (hA : IsUnit A) (hi : ‖inverse A‖ ≤ s^2)
    (h : ‖B-A‖ ≤ 4*s^2*ε) (small : 8*s^4*ε ≤ 1) :
    IsUnit B ∧ ‖inverse B‖ ≤ 2*s^2 ∧ ‖inverse B-inverse A‖ ≤ 8*s^6*ε := by
  let t := (A-B)*inverse A
  have ht : ‖t‖ ≤ 4*s^4*ε := by
    have h' : ‖A-B‖ ≤ 4*s^2*ε := (norm_sub_rev A B).le.trans h
    exact (times h' hi).trans_eq (by ring)
  have ht' : ‖t‖ ≤ 1/2 := by linarith
  have hB : IsUnit B := by
    have eq : (1-t)*A = B := by
      rw [show t = (A-B)*inverse A from rfl,sub_mul,one_mul,mul_assoc,
        inverse_mul_cancel _ hA,mul_one,sub_sub_cancel]
    exact eq ▸ (isUnit_one_sub_of_norm_lt_one (show ‖t‖ < 1 by linarith)).mul hA
  have eq : inverse B - inverse A = inverse B * t := by
    dsimp only [t]
    rw [← mul_assoc,mul_sub,inverse_mul_cancel _ hB,sub_mul,mul_assoc,
      mul_inverse_cancel _ hA,mul_one,one_mul]
  have bound : ‖inverse B‖ ≤ 2*s^2 := by
    have ht'' := norm_le_norm_sub_add (inverse B) (inverse A)
    rw [eq] at ht''
    linarith only [ht'',times (le_refl ‖inverse B‖) ht',hi]
  refine ⟨hB,bound,?_⟩
  rw [eq]
  exact (times bound ht).trans_eq (by ring)

def A (P D : R) := 1 - P + P * D^2 * P

def form (P D B : R) := D * P * B * P * D

noncomputable def step (P D : R) := form P D (inverse (A P D))

/-- Equation for the loss in updating a projection, p. 20. -/
theorem step_error {P Q D : R} {s ε : ℝ}
    (hs : 1 ≤ s) (hd : ‖D‖ ≤ s) (hp : ‖P‖ ≤ 1)
    (ha : IsUnit (A P D)) (hi : ‖inverse (A P D)‖ ≤ s^2)
    (he : ‖Q-P‖ ≤ ε) (small : 8*s^4*ε ≤ 1) :
    IsUnit (A Q D) ∧ ‖inverse (A Q D)‖ ≤ 2*s^2 ∧
      ‖step Q D - step P D‖ ≤ 16*s^8*ε := by
  have he0 : 0 ≤ ε := (norm_nonneg _).trans he
  have h2 : 1 ≤ s^2 := one_le_pow₀ hs
  have he1 : ε ≤ 1 := by
    have h4 : 1 ≤ s^4 := one_le_pow₀ hs
    nlinarith only [small, mul_le_mul_of_nonneg_right h4 he0, he0]
  have hq : ‖Q‖ ≤ 2 := by linarith only [norm_le_norm_sub_add Q P,hp,he,he1]
  have hD2 : ‖D^2‖ ≤ s^2 := by simpa only [pow_two] using times hd hd
  have diff : ‖A Q D - A P D‖ ≤ 4*s^2*ε := by
    rw [show A Q D - A P D = (Q*D^2*Q - P*D^2*P) - (Q-P) by unfold A; abel]
    refine (norm_sub_le_of_le (outer hp hq he hD2) he).trans ?_
    linarith only [mul_le_mul_of_nonneg_right h2 he0]
  obtain ⟨unit,upper,ie⟩ := inverse_error ha hi diff small
  refine ⟨unit,upper,?_⟩
  let X := inverse (A Q D)
  let Y := inverse (A P D)
  have mid : ‖Q*X*Q - P*Y*P‖ ≤ 16*s^6*ε := by
    rw [show Q*X*Q - P*Y*P = Q*X*Q - P*X*P + P*(X-Y)*P by noncomm_ring]
    refine (norm_add_le _ _).trans ((add_le_add (outer hp hq he upper) (sandwich hp ie)).trans ?_)
    have hh : s^2 ≤ s^6 := pow_le_pow_right₀ hs (by decide)
    linarith only [mul_le_mul_of_nonneg_right hh he0, mul_nonneg (show 0 ≤ s^6 by positivity) he0]
  change ‖form Q D X - form P D Y‖ ≤ _
  rw [show form Q D X - form P D Y = D*(Q*X*Q - P*Y*P)*D by unfold form; noncomm_ring]
  exact (sandwich hd mid).trans_eq (by ring)

end XYSort.ProjectionError
namespace XYSort.ProjectionError
variable {R : Type*} [NormedRing R]
theorem form_error {Q D U V : R} {s δ : ℝ}
    (hd : ‖D‖ ≤ s) (hq : ‖Q‖ ≤ 2) (h : ‖U - V‖ ≤ δ) :
    ‖form Q D U - form Q D V‖ ≤ 4*s^2*δ := by
  rw [show form Q D U - form Q D V = D*(Q*(U-V)*Q)*D by unfold form; noncomm_ring]
  exact (sandwich hd (sandwich hq h)).trans_eq (by ring)

end XYSort.ProjectionError
end

-- Solutions.ProjectionFormula
section
namespace XYSort.Projection
open Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]
noncomputable def update (P D : Matrix ι ι ℝ) := D * P * (aux P D)⁻¹ * P * D

variable {P D : Matrix ι ι ℝ}
theorem aux_symm (hP : Pᵀ = P) (hD : Dᵀ = D) :
    (aux P D)ᵀ = aux P D := by
  simp only [aux,transpose_add,transpose_sub,transpose_one,transpose_mul,transpose_pow,hP,hD,
    Matrix.mul_assoc]

theorem update_symm (hP : Pᵀ = P) (hD : Dᵀ = D) :
    (update P D)ᵀ = update P D := by
  simp only [update,transpose_mul,transpose_nonsing_inv,aux_symm hP hD,hP,hD,Matrix.mul_assoc]

/-- On the original subspace A acts by the compressed square D². -/
theorem aux_mul (D : Matrix ι ι ℝ) (hPP : P*P = P) : aux P D * P = P * D^2 * P := by
  rw [aux,add_mul,sub_mul,Matrix.one_mul,hPP,sub_self,zero_add,Matrix.mul_assoc,hPP]

/-- Q fixes the rescaled column space. -/
theorem update_mul (hPP : P*P = P) (hA : IsUnit (aux P D)) :
    update P D * (D*P) = D*P := by
  have e : P * (D * (D * P)) = aux P D * P := by
    rw [aux_mul D hPP,pow_two]
    simp only [Matrix.mul_assoc]
  simp only [update,Matrix.mul_assoc]
  rw [e,nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).mp hA),hPP]

theorem update_fixes (hPP : P*P = P) (hA : IsUnit (aux P D))
    {x : ι → ℝ} (hx : P *ᵥ x = x) :
    update P D *ᵥ D *ᵥ x = D *ᵥ x := by
  have he : (D*P) *ᵥ x = D *ᵥ x := by rw [← mulVec_mulVec,hx]
  rw [← he,mulVec_mulVec,update_mul hPP hA]

theorem update_idem (hPP : P*P = P) (hA : IsUnit (aux P D)) :
    update P D * update P D = update P D := by
  conv_lhs => arg 2; unfold update
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,update_mul hPP hA]
  rfl

/-- Equality of the image with DE, where E is the original image. -/
theorem update_range (hPP : P*P = P) (hA : IsUnit (aux P D)) :
    Set.range (update P D).mulVec = D.mulVec '' Set.range P.mulVec := by
  ext x
  constructor
  · rintro ⟨b,rfl⟩
    let y := (aux P D)⁻¹ *ᵥ P *ᵥ D *ᵥ b
    refine ⟨P *ᵥ y, ⟨y,rfl⟩,?_⟩
    simp only [y,update,mulVec_mulVec,Matrix.mul_assoc]
  · rintro ⟨z,⟨x,rfl⟩,rfl⟩
    exact ⟨D *ᵥ P *ᵥ x,update_fixes hPP hA (by rw [mulVec_mulVec,hPP])⟩

end XYSort.Projection
end

-- Solutions.ProjectionNorm
section
namespace XYSort.Projection
open Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {P D : Matrix ι ι ℝ} {d : ι → ℝ} {s : ℝ}
local notation "L₂" => Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι)
theorem norm_projection_le (hP : Pᵀ = P) (hPP : P * P = P) : ‖P‖ ≤ 1 := by
  have eq := l2_opNorm_conjTranspose_mul_self P
  rw [conjTranspose_eq_transpose_of_trivial, hP, hPP] at eq
  nlinarith [sq_nonneg (‖P‖ - 1)]

theorem norm_diagonal_le (hs : 1 ≤ s) (lower : ∀ i, 1 / s ≤ d i)
    (upper : ∀ i, d i ≤ s) : ‖diagonal d‖ ≤ s := by
  have sp : 0 < s := zero_lt_one.trans_le hs
  rw [l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg sp.le]
  intro i
  rw [Real.norm_eq_abs, abs_of_nonneg ((one_div_pos.mpr sp).le.trans (lower i))]
  exact upper i

private theorem apply_norm_le (h : ‖D‖ ≤ s) (x : EuclideanSpace ℝ ι) :
    ‖L₂ D x‖ ≤ s * ‖x‖ := by
  refine ((L₂ D).le_opNorm x).trans ?_
  rw [l2_opNorm_toEuclideanCLM]
  exact mul_le_mul_of_nonneg_right h (norm_nonneg x)

theorem diagonal_lower (hs : 1 ≤ s) (lower : ∀ i, 1 / s ≤ d i)
    (x : EuclideanSpace ℝ ι) : ‖x‖ ≤ s * ‖L₂ (diagonal d) x‖ := by
  have sp : 0 < s := zero_lt_one.trans_le hs
  have dp (i) : 0 < d i := (one_div_pos.mpr sp).trans_le (lower i)
  let E := diagonal (fun i => 1 / d i)
  have hE : ‖E‖ ≤ s := by
    dsimp only [E]
    rw [l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg sp.le]
    intro i
    rw [Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr (dp i))]
    exact (one_div_le sp (dp i)).mp (lower i)
  have hED : E * diagonal d = 1 := by
    simp [E,diagonal_mul_diagonal,(dp _).ne']
  have h := apply_norm_le hE (L₂ (diagonal d) x)
  rwa [← mul_apply_eq_comp, ← map_mul, hED, map_one,
       one_apply_eq_self] at h

private theorem move_factor (hP : Pᵀ = P) (x y : EuclideanSpace ℝ ι) :
    ⟪x, L₂ P y⟫ = ⟪L₂ P x, y⟫ := by
  have h := ContinuousLinearMap.adjoint_inner_right (L₂ P) x y
  rwa [← ContinuousLinearMap.star_eq_adjoint, ← map_star,
    star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, hP] at h

theorem aux_inner (hP : Pᵀ = P) (hPP : P * P = P) (hD : Dᵀ = D)
    (x : EuclideanSpace ℝ ι) :
    ⟪x, L₂ (aux P D) x⟫ =
      ‖x‖ ^ 2 - ‖L₂ P x‖ ^ 2 +
        ‖L₂ D (L₂ P x)‖ ^ 2 := by
  have h : ⟪x, L₂ P x⟫ = ‖L₂ P x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← move_factor hP, ← mul_apply_eq_comp,
      ← map_mul, hPP]
  simp only [aux, sq, map_add, map_sub, map_one, map_mul, _root_.add_apply,
    _root_.sub_apply, one_apply_eq_self, mul_apply_eq_comp,
    inner_add_right, inner_sub_right]
  rw [h,move_factor hP,move_factor hD,real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, sq, sq, sq]

private theorem scalar_lower {a b c : ℝ} (hs : 1 ≤ s)
    (hb : 0 ≤ b) (ha : b ≤ a) (hc : b ≤ s * c) :
    a ^ 2 ≤ s ^ 2 * (a ^ 2 - b ^ 2 + c ^ 2) := by
  have h₁ := (sq_le_sq₀ hb (hb.trans ha)).mpr ha
  have h₂ := (sq_le_sq₀ hb (hb.trans hc)).mpr hc
  have h₃ := (sq_le_sq₀ zero_le_one (zero_le_one.trans hs)).mpr hs
  rw [mul_pow] at h₂
  rw [one_pow] at h₃
  nlinarith [mul_nonneg (sub_nonneg.mpr h₃) (sub_nonneg.mpr h₁)]

theorem aux_lower (hP : Pᵀ = P) (hPP : P * P = P) (hs : 1 ≤ s)
    (lower : ∀ i, 1 / s ≤ d i) (x : EuclideanSpace ℝ ι) :
    ‖x‖ ≤ s ^ 2 * ‖L₂ (aux P (diagonal d)) x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hx)
  have hPx := apply_norm_le (norm_projection_le hP hPP) x
  rw [one_mul] at hPx
  calc
    ‖x‖ * ‖x‖ = ‖x‖ ^ 2 := (sq _).symm
    _ ≤ s ^ 2 * ⟪x, L₂ (aux P (diagonal d)) x⟫ := by
      rw [aux_inner hP hPP (show (diagonal d)ᵀ = diagonal d by simp)]
      exact scalar_lower hs (norm_nonneg _) hPx (diagonal_lower hs lower _)
    _ ≤ s ^ 2 * (‖x‖ * ‖L₂ (aux P (diagonal d)) x‖) :=
      mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) (sq_nonneg s)
    _ = ‖x‖ * (s ^ 2 * ‖L₂ (aux P (diagonal d)) x‖) := mul_left_comm _ _ _

private theorem inverse_bound (h : ∀ x, ‖x‖ ≤ s ^ 2 * ‖L₂ D x‖) :
    IsUnit D ∧ ‖D⁻¹‖ ≤ s ^ 2 := by
  have hu : IsUnit D := by
    apply mulVec_injective_iff_isUnit.mp
    intro x y he
    have hxy := h (WithLp.toLp 2 (x - y))
    rw [toEuclideanCLM_toLp, mulVec_sub, he, sub_self, WithLp.toLp_zero, norm_zero,
      mul_zero] at hxy
    exact sub_eq_zero.mp ((WithLp.toLp_eq_zero 2).mp (norm_le_zero_iff.mp hxy))
  refine ⟨hu, ?_⟩
  rw [← l2_opNorm_toEuclideanCLM]
  apply ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg s)
  intro x
  have hx := h (L₂ D⁻¹ x)
  rwa [← mul_apply_eq_comp, ← map_mul, mul_nonsing_inv D ((isUnit_iff_isUnit_det D).mp hu),
    map_one, one_apply_eq_self] at hx

/-- The auxiliary matrix is invertible, with inverse norm at most the square
of the reciprocal lower bound on diagonal entries. -/
theorem aux_bounds (hP : Pᵀ = P) (hPP : P * P = P) (hs : 1 ≤ s)
    (lower : ∀ i, 1 / s ≤ d i) :
    IsUnit (aux P (diagonal d)) ∧ ‖(aux P (diagonal d))⁻¹‖ ≤ s ^ 2 :=
  inverse_bound (aux_lower hP hPP hs lower)

end XYSort.Projection
end

-- Solutions.ProjectionRound
section
namespace XYSort.Projection
open Matrix Finset
open scoped Matrix.Norms.L2Operator
theorem roundDyadic_error (b : ℕ) (x : ℝ) :
    |roundDyadic b x - x| ≤ 1 / (2:ℝ)^b := by
  unfold roundDyadic
  have h : (0:ℝ) < 2^b := by positivity
  rw [abs_sub_comm,sub_div' h.ne',abs_div,abs_of_pos h]
  exact div_le_div_of_nonneg_right ((abs_sub_round _).trans (by norm_num)) h.le

variable {ι κ : Type}
theorem roundMatrix_symm (b : ℕ) {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    (roundMatrix b A).IsSymm :=
  hA.map _

variable [Fintype ι] [Fintype κ] [DecidableEq κ]
/-- Cauchy-Schwarz applied to each row converts a uniform entry bound
into an operator norm bound, also for a rectangular block. -/
theorem opNorm_le_of_entries (A : Matrix ι κ ℝ) {k : ℕ} {δ : ℝ}
    (hrow : Fintype.card ι ≤ k) (hcol : Fintype.card κ ≤ k)
    (hδ : 0 ≤ δ) (hentry : ∀ i j, |A i j| ≤ δ) :
    ‖A‖ ≤ k * δ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  intro x
  change ‖(WithLp.toLp 2 (A *ᵥ x.ofLp) : EuclideanSpace ℝ ι)‖ ≤ k * δ * ‖x‖
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [EuclideanSpace.norm_sq_eq]
  have hrow' : (Fintype.card ι : ℝ) ≤ k := by exact_mod_cast hrow
  have hcol' : (Fintype.card κ : ℝ) ≤ k := by exact_mod_cast hcol
  have row (i : ι) : ∑ j, (A i j)^2 ≤ k * δ^2 := by
    calc
      _ ≤ ∑ _j : κ, δ^2 := by
        apply sum_le_sum
        intro j _
        exact sq_le_sq.mpr ((hentry i j).trans (le_abs_self _))
      _ ≤ _ := by
        rw [sum_const,card_univ,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcol' (sq_nonneg _)
  have normx : (∑ j, (x.ofLp j)^2) = ‖x‖^2 := by
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  calc
    _ ≤ ∑ _i : ι, k * δ^2 * ‖x‖^2 := by
      apply sum_le_sum
      intro i _
      simp only [Real.norm_eq_abs,sq_abs]
      exact (sum_mul_sq_le_sq_mul_sq univ (A i) x.ofLp).trans
        (mul_le_mul (row i) normx.le (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
    _ ≤ k * (k * δ^2 * ‖x‖^2) := by
      rw [sum_const,card_univ,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hrow' (by positivity)
    _ = _ := by ring

theorem roundMatrix_error (b : ℕ) (A : Matrix ι κ ℝ) {k : ℕ}
    (hrow : Fintype.card ι ≤ k) (hcol : Fintype.card κ ≤ k) :
    ‖roundMatrix b A - A‖ ≤ (k:ℝ) / 2^b := by
  rw [div_eq_mul_one_div]
  exact opNorm_le_of_entries _ hrow hcol (by positivity)
    (fun i j => roundDyadic_error b (A i j))

variable [DecidableEq ι]
/-- Appendix A.3. Rounding a symmetric matrix of order at most 2m with
the specified number of fractional bits uses at most one fourth of the
error budget for a bits of accuracy. -/
theorem round_projection (a m : ℕ) (A : Matrix ι ι ℝ) (hA : A.IsSymm)
    (hk : Fintype.card ι ≤ 2*m) :
    (roundMatrix (a + Nat.clog 2 (2*m) + 2) A).IsSymm ∧
    ‖roundMatrix (a + Nat.clog 2 (2*m) + 2) A - A‖ ≤ 1 / (2:ℝ)^a / 4 := by
  refine ⟨roundMatrix_symm _ hA,(roundMatrix_error _ _ hk hk).trans ?_⟩
  have bound : ((2*m : ℕ) : ℝ) ≤ 2 ^ Nat.clog 2 (2*m) := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (2*m)
  refine (div_le_div_of_nonneg_right bound (by positivity)).trans ?_
  rw [pow_add,pow_add]
  exact le_of_eq (by field_simp; ring)

end XYSort.Projection
end

-- Solutions.ProjectionPrecision
section
namespace XYSort.Projection
noncomputable def tol (a : ℕ) : ℝ := 1 / (2:ℝ)^a

theorem tol_pos (a : ℕ) : 0 < tol a := by unfold tol; positivity

theorem tol_anti : Antitone tol := by
  intro a b h
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h)

theorem split_budget (a₀ b h : ℕ) (hb : 0 < b) (hh : h ≤ 2*b) :
    bits a₀ (2*b) - bits a₀ b = 32*(2*b) ∧ bits a₀ b + 8*h + 6 ≤ bits a₀ (2*b) := by
  unfold bits
  omega

theorem final_budget {B T : ℕ} (a₀ : ℕ) (ht : 0 < T) (hB : B ≤ T) :
    a₀ + 10*B + 8*T + 6 ≤ bits a₀ T := by unfold bits; omega

/-- Entrywise rounding of a matrix of order at most 2m. -/
theorem entry_budget (m a : ℕ) :
    2*(m:ℝ) * tol (entryBits m a) ≤ tol a / 4 := by
  have h : 2*(m:ℝ) ≤ (2:ℝ)^Nat.clog 2 (2*m) := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (2*m)
  apply (mul_le_mul_of_nonneg_right h (tol_pos _).le).trans
  unfold tol entryBits
  rw [pow_add,pow_add]
  exact le_of_eq (by field_simp; ring)

/-- Re-rounding a saved projection for the first half includes both the
original approximation error and the new rounding error. -/
theorem first_budget {a₀ b m : ℕ} (hb : 0 < b) :
    2*(m:ℝ)*tol (entryBits m (bits a₀ b)) + tol (bits a₀ (2*b)) ≤ tol (bits a₀ b) := by
  have small := tol_anti (show bits a₀ b + 1 ≤ bits a₀ (2*b) by unfold bits; omega)
  have eq : tol (bits a₀ b + 1) = tol (bits a₀ b) / 2 := by
    unfold tol
    rw [pow_succ,div_mul_eq_div_div]
  linarith only [entry_budget m (bits a₀ b),small,eq,tol_pos (bits a₀ b)]

theorem admissible {a h : ℕ} {ε : ℝ} (he : ε ≤ tol (a + 8*h + 6)) :
    ε ≤ 1/(8*((2:ℝ)^h)^4) := by
  have small := he.trans (tol_anti (show 3+h*4 ≤ a+8*h+6 by omega))
  rwa [tol,pow_add,pow_mul,show (2:ℝ)^3 = 8 by norm_num] at small

theorem old_error {a h : ℕ} {ε : ℝ} (he : ε ≤ tol (a + 8*h + 6)) :
    16*((2:ℝ)^h)^8 * ε ≤ tol a / 4 := by
  apply (mul_le_mul_of_nonneg_left he (by positivity)).trans
  unfold tol
  rw [pow_add,pow_add,Nat.mul_comm 8 h,pow_mul]
  exact le_of_eq (by field_simp; ring)

theorem inverse_error (a h : ℕ) :
    4*((2:ℝ)^h)^2 * tol (inverseBits a h) = tol a / 4 := by
  unfold tol inverseBits
  rw [pow_add,pow_add,Nat.mul_comm 2 h,pow_mul]
  field_simp
  ring

/-- The three contributions in A.3 fit even with a quarter of the target
tolerance unused. -/
theorem midpoint_budget {m a h : ℕ} {ε : ℝ} (he : ε ≤ tol (a + 8*h + 6)) :
    16*((2:ℝ)^h)^8 * ε + 4*((2:ℝ)^h)^2 * tol (inverseBits a h) +
      2*(m:ℝ)*tol (entryBits m a) ≤ tol a := by
  linarith only [old_error he,inverse_error a h,entry_budget m a,tol_pos a]

end XYSort.Projection
end

-- Solutions.ProjectionCost
section
namespace XYSort.Projection
open Finset
theorem padded_bounds {T : ℕ} (ht : 0 < T) : T ≤ padded T ∧ padded T ≤ 2*T := by
  refine ⟨Nat.le_pow_clog (by decide) _,?_⟩
  by_cases h : 1 < T
  · have hp : 0 < Nat.clog 2 T := Nat.clog_pos (by decide) h
    have small := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) h
    unfold padded
    conv_lhs => arg 2; rw [← Nat.succ_pred_eq_of_pos hp]
    rw [Nat.pow_succ']
    exact Nat.mul_le_mul_left _ small.le
  · have eq : Nat.clog 2 T ≤ 0 := Nat.clog_le_of_le_pow (by simp; omega)
    rw [padded,Nat.eq_zero_of_le_zero eq,pow_zero]
    omega

end XYSort.Projection
end

-- Solutions.ProjectionSchedule
section
namespace XYSort.Projection
variable {m : ℕ} {P S : Type}
def Bounded (h : ℕ) (D : Vec m) : Prop :=
  ∀ i, 1 / (2:ℝ)^h ≤ D i ∧ D i ≤ (2:ℝ)^h

def Positive (w : Vec m) : Prop := ∀ i, 0 < w i

theorem Bounded.positive {h : ℕ} {D : Vec m} (hD : Bounded h D) : Positive D :=
  fun i => lt_of_lt_of_le (by positivity) (hD i).1

theorem Positive.mul {w v : Vec m} (hw : Positive w) (hv : Positive v) :
    Positive (w*v) := fun i => mul_pos (hw i) (hv i)

theorem Bounded.mul {a b : ℕ} {D E : Vec m} (hd : Bounded a D) (he : Bounded b E) :
    Bounded (a+b) (D*E) := by
  intro i
  rw [Pi.mul_apply,pow_add,← one_div_mul_one_div]
  exact ⟨mul_le_mul (hd i).1 (he i).1 (by positivity) (hd.positive i).le,
    mul_le_mul (hd i).2 (he i).2 (he.positive i).le (by positivity)⟩

/-- Numerical obligations of A.3. In an application P can be the type of
symmetric matrices, exact the orthogonal projection for weights w, and err
the operator norm of a difference. No uniqueness of rounded decisions is
required across approximations of the same exact projection. -/
structure Model (K : Engine m P S) (a₀ : ℕ) where
  exactAt : Vec m → P
  err : P → P → ℝ
  triangle : ∀ p q r, err p r ≤ err p q + err q r
  truncate_error : ∀ p a, err (K.truncate a p) p ≤ 2*(m:ℝ)*tol a
  advance_error : ∀ w p h D a, Positive w → Bounded h D → 0 < a →
    err p (exactAt w) ≤ 1/(8*((2:ℝ)^h)^4) →
    err (K.advance (inverseBits a h) (entryBits m a) p D) (exactAt (w*D)) ≤
      16*((2:ℝ)^h)^8 * err p (exactAt w) +
      4*((2:ℝ)^h)^2 * tol (inverseBits a h) + 2*(m:ℝ)*tol (entryBits m a)
  step_bound : ∀ s p w, Positive w → err p (exactAt w) ≤ tol a₀ →
    Bounded 1 (K.step s p).2

variable {K : Engine m P S} {a₀ : ℕ}
theorem Model.advance_ok (M : Model K a₀) {w : Vec m} {p : P} {h a : ℕ} {D : Vec m}
    (hw : Positive w) (hd : Bounded h D) (ha : 0 < a)
    (close : M.err p (M.exactAt w) ≤ tol (a+8*h+6)) :
    M.err (K.advance (inverseBits a h) (entryBits m a) p D) (M.exactAt (w*D)) ≤ tol a :=
  (M.advance_error w p h D a hw hd ha (admissible close)).trans (midpoint_budget close)

/-- One legal iteration with its actual multiplier and input approximation. -/
def Legal (M : Model K a₀) (u v : S × Vec m) : Prop :=
  Positive u.2 ∧ ∃ p : P, M.err p (M.exactAt u.2) ≤ tol a₀ ∧
    Bounded 1 (K.step u.1 p).2 ∧ v = ((K.step u.1 p).1,u.2*(K.step u.1 p).2)

def Trace (M : Model K a₀) (n : ℕ) (u v : S × Vec m) : Prop :=
  ∃ f : ℕ → S × Vec m, f 0 = u ∧ f n = v ∧ ∀ i < n, Legal M (f i) (f (i+1))

theorem Trace.join {M : Model K a₀} {a b : ℕ} {u v z : S × Vec m}
    (h : Trace M a u v) (g : Trace M b v z) : Trace M (a+b) u z := by
  obtain ⟨f,h0,ha,hf⟩ := h
  obtain ⟨r,g0,gb,hr⟩ := g
  let F := fun t => if t < a then f t else r (t-a)
  have left (i : ℕ) (hi : i ≤ a) : F i = f i := by
    rcases hi.eq_or_lt with rfl|h
    · simp [F,g0,ha]
    · exact if_pos h
  have right (i : ℕ) (hi : a ≤ i) : F i = r (i-a) := if_neg hi.not_gt
  refine ⟨F,(left 0 (Nat.zero_le _)).trans h0,?_,?_⟩
  · rw [right _ (by omega),Nat.add_sub_cancel_left,gb]
  intro i hi
  by_cases h : i < a
  · rw [left _ h.le,left _ h]
    exact hf i h
  · rw [right _ (by omega),right _ (by omega),show i+1-a = i-a+1 by omega]
    exact hr _ (by omega)

theorem execute_ok (M : Model K a₀) (depth : ℕ) (s : S) (p : P) (w : Vec m)
    (hw : Positive w) (close : M.err p (M.exactAt w) ≤ tol (bits a₀ (2^depth))) :
    let result := execute K a₀ depth s p
    Bounded (2^depth) result.2 ∧ Trace M (2^depth) (s,w) (result.1,w*result.2) := by
  induction depth generalizing s p w with
  | zero =>
    have h := close.trans (tol_anti (Nat.le_add_right _ _))
    have hd := M.step_bound s p w hw h
    rw [pow_zero,execute]
    refine ⟨hd,fun i => if i=0 then (s,w) else ((K.step s p).1,w*(K.step s p).2),
      rfl,rfl,?_⟩
    intro i hi
    have : i = 0 := by omega
    subst i
    exact ⟨hw,p,h,hd,rfl⟩
  | succ d ih =>
    let b := 2^d
    let a := bits a₀ b
    have hb : 0 < b := Nat.two_pow_pos _
    have ha : 0 < a := by unfold a bits; omega
    rw [pow_succ'] at close
    let p₁ := K.truncate (entryBits m a) p
    have c₁ : M.err p₁ (M.exactAt w) ≤ tol a :=
      (M.triangle _ p _).trans ((add_le_add (M.truncate_error _ _) close).trans
        (first_budget hb))
    let first := execute K a₀ d s p₁
    obtain ⟨D₁,T₁⟩ := ih s p₁ w hw c₁
    let mid := K.advance (inverseBits a b) (entryBits m a) p first.2
    have c₂ : M.err mid (M.exactAt (w*first.2)) ≤ tol a :=
      M.advance_ok hw D₁ ha (close.trans (tol_anti (split_budget a₀ b b hb (by omega)).2))
    let last := execute K a₀ d first.1 mid
    obtain ⟨D₂,T₂⟩ := ih first.1 mid (w*first.2) (hw.mul D₁.positive) c₂
    rw [pow_succ',two_mul]
    change Bounded (b+b) (first.2*last.2) ∧
      Trace M (b+b) (s,w) (last.1,w*(first.2*last.2))
    rw [← mul_assoc]
    exact ⟨D₁.mul D₂,T₁.join T₂⟩

end XYSort.Projection
end

-- Solutions.ProjectionAdvance
section
namespace XYSort.Projection
open Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {P Q : (Matrix ι ι ℝ)} {d : ι → ℝ} {s : ℝ}
theorem stable_update (hP : Pᵀ = P) (hPP : P*P = P) (hs : 1 ≤ s)
    (lower : ∀ i, 1 / s ≤ d i) (upper : ∀ i, d i ≤ s)
    (he : ‖Q - P‖ ≤ 1/(8*s^4)) :
    IsUnit (aux Q (diagonal d)) ∧ ‖(aux Q (diagonal d))⁻¹‖ ≤ 2*s^2 ∧
    ‖(XYSort.Projection.update Q (diagonal d) : (Matrix ι ι ℝ)) - (XYSort.Projection.update P (diagonal d) : (Matrix ι ι ℝ))‖ ≤ 16*s^8*‖Q-P‖ := by
  obtain ⟨unit,inv⟩ := aux_bounds hP hPP hs lower
  have hd := norm_diagonal_le hs lower upper
  have hp := norm_projection_le hP hPP
  have small : 8*s^4 * ‖Q-P‖ ≤ 1 := by
    have hs' : 0 < s := by linarith
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < 8*s^4)).mp he
  simp only [nonsing_inv_eq_ringInverse] at inv
  simp only [update,nonsing_inv_eq_ringInverse]
  exact ProjectionError.step_error hs hd hp unit inv le_rfl small

theorem advance_error {m i b : ℕ} (hk : Fintype.card ι ≤ 2*m)
    (inv : ℕ → (Matrix ι ι ℝ) → (Matrix ι ι ℝ))
    (acc : let X := aux Q (diagonal d); IsUnit X → ‖inv i X - X⁻¹‖ ≤ tol i)
    (hP : Pᵀ = P) (hPP : P*P = P) (hs : 1 ≤ s)
    (lower : ∀ j, 1 / s ≤ d j) (upper : ∀ j, d j ≤ s)
    (he : ‖Q - P‖ ≤ 1/(8*s^4)) :
    ‖advanceMatrix inv i b Q (diagonal d) - XYSort.Projection.update P (diagonal d)‖ ≤
      16*s^8 * ‖Q-P‖ + 4*s^2*tol i + 2*(m:ℝ)*tol b := by
  obtain ⟨unit,_,old⟩ := stable_update hP hPP hs lower upper he
  have hd := norm_diagonal_le hs lower upper
  have hp := norm_projection_le hP hPP
  have hq : ‖Q‖ ≤ 2 := by
    have he1 : ‖Q-P‖ ≤ 1 := he.trans (div_le_self zero_le_one (by
      linarith only [show 1 ≤ s^4 from one_le_pow₀ hs]))
    linarith only [norm_le_norm_sub_add Q P, hp, he1]
  let D := diagonal d
  let X := D * Q * inv i (aux Q D) * Q * D
  have approx : ‖X - XYSort.Projection.update Q D‖ ≤ 4*s^2*tol i :=
    ProjectionError.form_error hd hq (acc unit)
  have rnd : ‖roundMatrix b X - X‖ ≤ 2*(m:ℝ)*tol b := by
    simpa [tol,div_eq_mul_inv] using roundMatrix_error b X hk hk
  change ‖roundMatrix b X - XYSort.Projection.update P D‖ ≤ _
  have tr (Z Y W : (Matrix ι ι ℝ)) : ‖Z - W‖ ≤ ‖Z - Y‖ + ‖Y - W‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (Z-Y) (Y-W)
  linarith only [tr (roundMatrix b X) X (XYSort.Projection.update P D), tr X (XYSort.Projection.update Q D) (XYSort.Projection.update P D),
    rnd, approx, show ‖XYSort.Projection.update Q D - XYSort.Projection.update P D‖ ≤ 16*s^8*‖Q-P‖ from old]

end
end XYSort.Projection
end

-- Solutions.AuxPositive
section
namespace XYSort.Projection
open Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {P W D : Matrix ι ι ℝ} {d : ι → ℝ} {s : ℝ}
local notation "L₂" => Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι)
private theorem quadratic_aux (hW : Wᵀ = W) (hD : Dᵀ = D) (x : EuclideanSpace ℝ ι) :
    ⟪x, L₂ (aux W D) x⟫ = ‖x‖^2 - ⟪x, L₂ W x⟫ + ‖L₂ D (L₂ W x)‖^2 := by
  have move {A : Matrix ι ι ℝ} (ha : Aᵀ = A) (u v : EuclideanSpace ℝ ι) :
      ⟪u, L₂ A v⟫ = ⟪L₂ A u, v⟫ := by
    have h := ContinuousLinearMap.adjoint_inner_right (L₂ A) u v
    rwa [← ContinuousLinearMap.star_eq_adjoint, ← map_star,
      star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, ha] at h
  simp only [aux, map_add, map_sub, map_one, map_mul, pow_two, _root_.add_apply,
    _root_.sub_apply, one_apply_eq_self, mul_apply_eq_comp, inner_add_right, inner_sub_right]
  rw [move hW x (L₂ D (L₂ D (L₂ W x))),move hD,real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq,pow_two,pow_two]

private theorem scalar_aux {a b c : ℝ} (hs : 1 ≤ s) (ha : 0 < a)
    (hb : b ≤ (1 + 1/(8*s^4))*a) (hc : b ≤ s*c) :
    0 < a^2 - a*b + c^2 := by
  rcases lt_or_ge b a with h|h
  · nlinarith only [mul_lt_mul_of_pos_left h ha,sq_nonneg c]
  have sp : 0 < s := by linarith only [hs]
  have hs2 : 1 ≤ s^2 := one_le_pow₀ hs
  have h' := (sq_le_sq₀ ha.le (ha.le.trans (h.trans hc))).mpr (h.trans hc)
  rw [mul_pow] at h'
  have hδ : 1/(8*s^4) ≤ 1/(2*s^2) :=
    one_div_le_one_div_of_le (by positivity) (by
      have hh : s^2 ≤ s^4 := pow_le_pow_right₀ hs (by decide)
      linarith only [hh,hs2])
  have hb' := hb.trans (mul_le_mul_of_nonneg_right (add_le_add_right hδ 1) ha.le)
  have hba := hb'
  field_simp at hba
  apply pos_of_mul_pos_right _ (sq_nonneg s)
  linarith only [mul_le_mul_of_nonneg_left hba ha.le,h',sq_pos_of_pos ha]

/-- Even when W is no longer idempotent, symmetry and a sufficiently
small excess norm ensure that the auxiliary matrix is positive definite. -/
theorem aux_positive_of_norm (hs : 1 ≤ s) (lower : ∀ i, 1/s ≤ d i)
    (hW : Wᵀ = W) (hw : ‖W‖ ≤ 1 + 1/(8*s^4)) :
    (aux W (diagonal d)).PosDef := by
  have hd : (diagonal d)ᵀ = diagonal d := by simp
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr (aux_symm hW hd)) ?_
  intro v hv
  let x := WithLp.toLp 2 v
  have hx : x ≠ 0 := mt (WithLp.toLp_eq_zero 2).mp hv
  have h := (L₂ W).le_opNorm x
  rw [l2_opNorm_toEuclideanCLM] at h
  have h' := h.trans (mul_le_mul_of_nonneg_right hw (norm_nonneg _))
  have hq : 0 < ⟪x,L₂ (aux W (diagonal d)) x⟫ := by
    rw [quadratic_aux hW hd]
    linarith only [real_inner_le_norm x (L₂ W x),
      scalar_aux hs (norm_pos_iff.mpr hx) h' (diagonal_lower hs lower (L₂ W x))]
  rw [inner_toEuclideanCLM] at hq
  simpa only [star_trivial] using hq

/-- The three hypotheses needed to apply the Schur-complement routine
to an update of the approximate projection. -/
theorem aux_positive (hP : Pᵀ = P) (hPP : P*P = P) (hs : 1 ≤ s)
    (lower : ∀ i, 1 / s ≤ d i) (upper : ∀ i, d i ≤ s)
    (hW : Wᵀ = W) (he : ‖W - P‖ ≤ 1/(8*s^4)) :
    (aux W (diagonal d)).PosDef ∧ ‖aux W (diagonal d)‖ ≤ 8*s^2 ∧
      ‖(aux W (diagonal d))⁻¹‖ ≤ 2*s^2 := by
  have hw : ‖W‖ ≤ 1 + 1/(8*s^4) := by
    linarith only [norm_le_norm_sub_add W P,norm_projection_le hP hPP,he]
  refine ⟨aux_positive_of_norm hs lower hW hw, ?_, (stable_update hP hPP hs lower upper he).2.1⟩
  have hw2 : ‖W‖ ≤ 2 := by
    have ha : 1/(8*s^4) ≤ 1 := div_le_self zero_le_one (by
      linarith only [show 1 ≤ s^4 from one_le_pow₀ hs])
    linarith only [hw,ha]
  have ho : ‖(1 : Matrix ι ι ℝ)‖ ≤ 1 := norm_projection_le transpose_one (Matrix.one_mul _)
  have hd := norm_diagonal_le hs lower upper
  have times {A B : Matrix ι ι ℝ} {a b : ℝ} (ha : ‖A‖ ≤ a) (hb : ‖B‖ ≤ b) :
      ‖A*B‖ ≤ a*b :=
    (norm_mul_le _ _).trans (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))
  rw [aux,pow_two]
  exact (norm_add_le _ _).trans ((add_le_add (norm_sub_le_of_le ho hw2)
    (times (times hw2 (times hd hd)) hw2)).trans (by
      linarith only [show 1 ≤ s^2 from one_le_pow₀ hs]))

end XYSort.Projection
end

-- Solutions.NormalSolve
section
namespace XYSort.NormalSolve
open Matrix Finset
noncomputable section
section Generic
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
  (M : Matrix I J ℝ)
def solve (b : I → ℝ) : J → ℝ := (Mᵀ * M)⁻¹ *ᵥ (Mᵀ *ᵥ b)

def projector : Matrix I I ℝ := M * (Mᵀ * M)⁻¹ * Mᵀ

omit [DecidableEq J] in
theorem gram_pos (hi : Function.Injective M.mulVec) : (Mᵀ * M).PosDef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using PosDef.conjTranspose_mul_self M hi

theorem gram_unit (hi : Function.Injective M.mulVec) : IsUnit (Mᵀ * M).det :=
  (isUnit_iff_isUnit_det _).mp (gram_pos M hi).isUnit

theorem solve_eq (hi : Function.Injective M.mulVec) (b : I → ℝ) :
    (Mᵀ * M) *ᵥ solve M b = Mᵀ *ᵥ b := by
  rw [solve,mulVec_mulVec,mul_nonsing_inv _ (gram_unit M hi),one_mulVec]

theorem projector_apply (b : I → ℝ) : projector M *ᵥ b = M *ᵥ solve M b := by
  rw [projector,solve,mulVec_mulVec,mulVec_mulVec,Matrix.mul_assoc]

theorem projector_symm : (projector M)ᵀ = projector M := by
  rw [projector,transpose_mul,transpose_mul,transpose_nonsing_inv,transpose_mul,
    transpose_transpose,Matrix.mul_assoc]

theorem projector_mul (hi : Function.Injective M.mulVec) : projector M * M = M := by
  rw [projector,Matrix.mul_assoc,Matrix.mul_assoc,nonsing_inv_mul _ (gram_unit M hi),Matrix.mul_one]

theorem projector_idem (hi : Function.Injective M.mulVec) :
    projector M * projector M = projector M := by
  conv_lhs => arg 2; unfold projector
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,projector_mul M hi]
  rfl

theorem projector_range (hi : Function.Injective M.mulVec) :
    Set.range (projector M).mulVec = Set.range M.mulVec := by
  ext x
  constructor
  · rintro ⟨b,rfl⟩
    exact ⟨solve M b,(projector_apply M b).symm⟩
  · rintro ⟨z,rfl⟩
    exact ⟨M *ᵥ z,by rw [mulVec_mulVec,projector_mul M hi]⟩

end Generic
variable {m q : ℕ} (F : Fin m → Fin q → ℝ) (w : Fin m → ℝ)
def solution := solve (matrix F w) (target m q)

def residual (i : Fin m) := 1 - w i * ∑ j, F i j * solution F w j

def projection := projector (matrix F w)

@[simp] theorem matrix_inl (i : Fin m) (j : Fin q) :
    matrix F w (.inl i) j = w i * F i j := rfl

@[simp] theorem matrix_inr (i j : Fin q) :
    matrix F w (.inr i) j = if i = j then 1 else 0 := Matrix.one_apply

theorem matrix_top (z : Fin q → ℝ) (i : Fin m) :
    (matrix F w *ᵥ z) (.inl i) = w i * ∑ j, F i j * z j := by
  simp [mulVec,dotProduct,mul_sum,mul_assoc]

theorem matrix_bottom (z : Fin q → ℝ) (j : Fin q) :
    (matrix F w *ᵥ z) (.inr j) = z j :=
  congrFun (one_mulVec z) j

theorem matrix_injective : Function.Injective (matrix F w).mulVec := by
  intro z v h
  funext j
  simpa only [matrix_bottom] using congrFun h (.inr j)

theorem normal_component (z : Fin q → ℝ) (j : Fin q) :
    (((matrix F w)ᵀ * matrix F w) *ᵥ z) j =
    z j + (∑ i, F i j * w i ^ 2 * (∑ k, F i k * z k)) := by
  rw [← mulVec_mulVec]
  conv_lhs => rw [mulVec,dotProduct,Fintype.sum_sum_type]
  simp only [transpose_apply,matrix_top,matrix_bottom]
  simp only [matrix_inl,matrix_inr,ite_mul,
    one_mul,zero_mul,sum_ite_eq',mem_univ,if_true]
  rw [add_comm]
  congr 1
  apply sum_congr rfl
  intro i _
  ring

theorem rhs_component (j : Fin q) :
    ((matrix F w)ᵀ *ᵥ target m q) j = ∑ i, F i j * w i := by
  simp [mulVec,dotProduct,Fintype.sum_sum_type,target,mul_comm]

theorem normal_iff (z : Fin q → ℝ) :
    ((matrix F w)ᵀ * matrix F w) *ᵥ z = (matrix F w)ᵀ *ᵥ target m q ↔
    ∀ j, z j + (∑ i, F i j * w i ^ 2 * (∑ k, F i k * z k)) = ∑ i, F i j * w i := by
  simp only [funext_iff,normal_component,rhs_component]

/-- Exactly the componentwise equations in XYSort.approximate_trial. -/
theorem equations :
    ∀ j, solution F w j + (∑ i, F i j * w i ^ 2 * (∑ k, F i k * solution F w k)) =
      ∑ i, F i j * w i :=
  (normal_iff F w _).mp (solve_eq _ (matrix_injective F w) _)

/-- The projected vector has top block 1-r and bottom block z. -/
theorem projection_target :
    projection F w *ᵥ target m q =
      Sum.elim (fun i => 1 - residual F w i) (solution F w) := by
  rw [projection,projector_apply]
  funext i
  cases i with
  | inl i =>
    rw [matrix_top,Sum.elim_inl,residual,sub_sub_cancel]
    rfl
  | inr j => exact matrix_bottom F w _ j

theorem projection_spec :
    (projection F w)ᵀ = projection F w ∧
    projection F w * projection F w = projection F w ∧
    projection F w * matrix F w = matrix F w ∧
    Set.range (projection F w).mulVec = Set.range (matrix F w).mulVec ∧
    projection F w *ᵥ target m q = Sum.elim (fun i => 1 - residual F w i) (solution F w) := by
  have hi := matrix_injective F w
  exact ⟨projector_symm _,projector_idem _ hi,projector_mul _ hi,projector_range _ hi,
    projection_target F w⟩

end
end XYSort.NormalSolve
end

-- Solutions.ProjectionNormal
section
namespace XYSort.Projection
open Matrix NormalSolve
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {P Q D : Matrix ι ι ℝ}
/-- Invertibility of A only needs injectivity of D on the image of P. -/
theorem aux_unit_of_kernel (hP : Pᵀ = P) (hPP : P*P = P) (hD : Dᵀ = D)
    (hinj : ∀ x ∈ Set.range P.mulVec, D *ᵥ x = 0 → x = 0) :
    IsUnit (aux P D) := by
  apply mulVec_injective_iff_isUnit.mp
  intro a b he
  let x := a - b
  have hz : aux P D *ᵥ x = 0 := by rw [show x = a-b from rfl,mulVec_sub,he,sub_self]
  have hprod : P * aux P D = P * D^2 * P := by
    rw [aux,mul_add,mul_sub,Matrix.mul_one,hPP,sub_self,zero_add,
      ← Matrix.mul_assoc,← Matrix.mul_assoc,hPP]
  have hzero : (P * D^2 * P) *ᵥ x = 0 := by
    rw [← hprod,← mulVec_mulVec,hz,mulVec_zero]
  have hfix : P *ᵥ x = x := by
    rw [aux,add_mulVec,hzero,add_zero,sub_mulVec,one_mulVec] at hz
    exact (sub_eq_zero.mp hz).symm
  have gram : (D*P)ᵀ * (D*P) = P * D^2 * P := by
    simp only [transpose_mul,hD,hP,pow_two,Matrix.mul_assoc]
  have heq : (D*P) *ᵥ x = 0 := by
    apply dotProduct_self_eq_zero.mp
    rw [dotProduct_mulVec,← mulVec_transpose,mulVec_mulVec,gram,hzero,zero_dotProduct]
  rw [← mulVec_mulVec,hfix] at heq
  exact sub_eq_zero.mp (hinj x ⟨x,hfix⟩ heq)

/-- Symmetric idempotents are determined by their ranges. -/
theorem unique_projector (hP : Pᵀ = P) (hQ : Qᵀ = Q) (hPP : P*P = P) (hQQ : Q*Q = Q)
    (he : Set.range P.mulVec = Set.range Q.mulVec) : P = Q := by
  have mul {R S : Matrix ι ι ℝ} (hr : R*R = R)
      (h : Set.range S.mulVec = Set.range R.mulVec) : R*S = S := by
    apply ext_of_mulVec_single
    intro i
    have hs : S *ᵥ Pi.single i 1 ∈ Set.range R.mulVec :=
      h ▸ Set.mem_range_self (f := S.mulVec) _
    obtain ⟨x,hx⟩ := hs
    rw [← mulVec_mulVec,← hx,mulVec_mulVec,hr]
  have hqp := congrArg Matrix.transpose (mul hPP he.symm)
  rw [transpose_mul,hQ,hP,mul hQQ he] at hqp
  exact hqp

theorem update_projector (M : Matrix ι κ ℝ) (hD : Dᵀ = D)
    (hi : Function.Injective M.mulVec) (hi' : Function.Injective (D*M).mulVec) :
    update (projector M) D = projector (D*M) := by
  have hP := projector_symm M
  have hPP := projector_idem M hi
  have hA : IsUnit (aux (projector M) D) := by
    apply aux_unit_of_kernel hP hPP hD
    rw [projector_range M hi]
    rintro _ ⟨x,rfl⟩ hx
    rw [mulVec_mulVec] at hx
    have hz : x = 0 := hi' (hx.trans (mulVec_zero _).symm)
    rw [hz,mulVec_zero]
  apply unique_projector (update_symm hP hD) (projector_symm _)
    (update_idem hPP hA) (projector_idem _ hi')
  rw [update_range hPP hA,projector_range _ hi,projector_range _ hi',← Set.range_comp]
  congr 1
  funext x
  exact mulVec_mulVec _ _ _

variable {m q : ℕ} (F : Fin m → Fin q → ℝ) (w d : Fin m → ℝ)
theorem scale_matrix : rowScaling q d * matrix F w = matrix F (fun i => w i * d i) := by
  ext i j
  rw [rowScaling,diagonal_mul]
  cases i with
  | inl i => simp only [Sum.elim_inl,matrix_inl]; ring
  | inr i => simp

/-- Updating the projection of the old weighted matrix produces precisely
the orthogonal projection for the new weights. -/
theorem update_projection :
    update (projection F w) (rowScaling q d) = projection F (fun i => w i * d i) := by
  have hinj : Function.Injective (rowScaling q d * matrix F w).mulVec := by
    rw [scale_matrix]
    exact matrix_injective F _
  have hD : (rowScaling q d)ᵀ = rowScaling q d := diagonal_transpose _
  rw [projection,update_projector _ hD (matrix_injective F w) hinj,
    scale_matrix]
  rfl

end XYSort.Projection
end

-- Solutions.Energy
section
theorem XYSort.energy {m q : ℕ} (F : Fin m → Fin q → ℝ)
    (w : Fin m → ℝ) (z : Fin q → ℝ) (r : Fin m → ℝ)
    (hr : ∀ i, r i = 1 - w i * ∑ j, F i j * z j)
    (hn : ∀ j, z j + (∑ i, F i j * w i ^ 2 * (∑ k, F i k * z k)) = ∑ i, F i j * w i) :
    (∀ j, (∑ i, F i j * w i * r i) = z j) ∧
    (∑ i, r i ^ 2) + (∑ j, z j ^ 2) ≤ m ∧
    (∑ i, r i) = (∑ i, r i ^ 2) + (∑ j, z j ^ 2) ∧
    ∀ (u : Fin q → ℝ) (x b : Fin m → ℝ) (η R : ℝ),
      (∀ i, x i = ∑ j, F i j * u j) → (∀ i, 1 ≤ x i) →
      (∀ i, 0 ≤ w i) → (∀ i, b i ≤ r i) → 0 ≤ η →
      (∀ j, |u j| ≤ R) → (m : ℝ) * q ≤ R ^ 2 →
      (∑ i, w i * (1 + η * b i) * x i) ≤ (∑ i, w i * x i) + η * R ^ 2 := by
  have normal (j : Fin q) : (∑ i, F i j * w i * r i) = z j := by
    calc
      _ = ∑ i, (F i j * w i - F i j * w i ^ 2 * (∑ k, F i k * z k)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hr i]
        ring
      _ = _ := by rw [Finset.sum_sub_distrib, ← hn]; exact add_sub_cancel_right _ _
  have dot (u : Fin q → ℝ) :
      (∑ i, w i * r i * (∑ j, F i j * u j)) = ∑ j, z j * u j := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← normal j, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have ident : (∑ i, r i) = (∑ i, r i ^ 2) + (∑ j, z j ^ 2) := by
    calc
      _ = ∑ i, (r i ^ 2 + w i * r i * (∑ j, F i j * z j)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hr i]
        ring
      _ = _ := by rw [Finset.sum_add_distrib, dot z]; simp_rw [sq]
  have nz : 0 ≤ ∑ j, z j ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have nr : 0 ≤ ∑ i, r i ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have bound : (∑ i, r i ^ 2) + (∑ j, z j ^ 2) ≤ m := by
    have h : (∑ i, 2 * r i) ≤ ∑ i, (1 + r i ^ 2) := by
      apply Finset.sum_le_sum
      intro i _
      nlinarith [sq_nonneg (1 - r i)]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one] at h
    linarith
  refine ⟨normal, bound, ident, ?_⟩
  intro u x b η R hx hpos hw hb hη hu hsize
  have ub : (∑ j, u j ^ 2) ≤ (q : ℝ) * R ^ 2 := by
    calc
      _ ≤ ∑ _ : Fin q, R ^ 2 := by
        apply Finset.sum_le_sum
        intro j _
        rw [← sq_abs (u j)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hu j) _
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have db : (∑ j, z j * u j) ^ 2 ≤ (R ^ 2) ^ 2 := by
    calc
      _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ z u
      _ ≤ (m : ℝ) * ((q : ℝ) * R ^ 2) := mul_le_mul (by linarith) ub
        (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Nat.cast_nonneg _)
      _ ≤ _ := by rw [← mul_assoc, sq (R ^ 2)]; exact mul_le_mul_of_nonneg_right hsize (sq_nonneg _)
  have db' : (∑ j, z j * u j) ≤ R ^ 2 := by nlinarith [sq_nonneg R]
  calc
    _ ≤ ∑ i, (w i * x i + η * (w i * r i * x i)) := by
      apply Finset.sum_le_sum
      intro i _
      have h := mul_le_mul_of_nonneg_left (hb i)
        (mul_nonneg (mul_nonneg hη (hw i)) (show 0 ≤ x i by linarith [hpos i]))
      linarith
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      apply add_le_add le_rfl
      apply mul_le_mul_of_nonneg_left _ hη
      simp_rw [hx, dot u]
      exact db'

end

-- Solutions.Potential
section
namespace XYSort
open Finset
private lemma log_lower (a b d : ℝ) (ha : -(1/8) ≤ a) (hd : d ≤ 1/8)
    (h1 : 0 ≤ a - b) (h2 : a - b ≤ d) :
    a - 2*a^2 - 2*d ≤ Real.log (1+b) := by
  have hb : -(1/4) ≤ b := by linarith
  have hp : 0 < 1+b := by linarith
  apply le_trans _ (Real.one_sub_inv_le_log_of_pos hp)
  rw [le_sub_comm, inv_le_iff_one_le_mul₀ hp]
  have h3 := mul_nonneg (sq_nonneg a) (show 0 ≤ 1 + 2*b by linarith)
  have h4 := mul_nonneg (show 0 ≤ a + 1/8 by linarith) h1
  have h5 := mul_nonneg (show 0 ≤ d by linarith) (show 0 ≤ b + 1/4 by linarith)
  linarith only [h1,h2,h3,h4,h5]

private lemma residual_lower {m : ℕ} (H : ℝ) (hH : 0 < H) (r u : Fin m → ℝ)
    (hr : ∀ i, 0 ≤ r i - u i)
    (hu : (m : ℝ) / (2 * H) <
      ((univ.filter (fun i => 1 / 3 < u i)).card : ℝ)) :
    (m : ℝ) / (18*H) ≤ ∑ i, (r i)^2 := by
  let S := univ.filter (fun i => 1 / 3 < u i)
  calc
    _ = ((m : ℝ) / (2*H)) * (1/9) := by field_simp; ring
    _ ≤ (S.card : ℝ) * (1/9) := mul_le_mul_of_nonneg_right hu.le (by norm_num)
    _ = ∑ _i ∈ S, (1/9 : ℝ) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ S, (r i)^2 := by
      apply sum_le_sum
      intro i hi
      have hi' : 1/3 < u i := (mem_filter.mp hi).2
      nlinarith [hr i, sq_nonneg (r i - 1/3)]
    _ ≤ _ := sum_le_univ_sum_of_nonneg fun i => sq_nonneg _

theorem potential {m : ℕ} (hm : 0 < m) (H η : ℝ) (hH : 1 ≤ H)
    (hη : 0 < η) (hstep : 64 * η^2 * m ≤ 1)
    (r u : Fin m → ℝ)
    (h6 : ∑ i, (r i)^2 ≤ (m : ℝ))
    (h7 : ∑ i, (r i)^2 ≤ ∑ i, r i)
    (hround : ∀ i, 0 ≤ r i - u i ∧ r i - u i ≤ 1 / (1000 * H))
    (hupdate : (m : ℝ) / (2 * H) <
      ((Finset.univ.filter (fun i => 1 / 3 < u i)).card : ℝ)) :
    η * m / (32 * H) ≤ ∑ i, Real.log (1 + η * u i) := by
  have hH' : 0 < H := by linarith
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hη' : η ≤ 1/8 := by
    nlinarith [mul_nonneg (sq_nonneg η) (sub_nonneg.mpr hm'), sq_nonneg (η - 1/8)]
  have hd : η / (1000*H) ≤ 1/8 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hp : ∀ i, η * r i - 2*η^2 * (r i)^2 - 2*(η/(1000*H)) ≤
      Real.log (1 + η * u i) := by
    intro i
    have hi : (r i)^2 ≤ (m : ℝ) := le_trans
      (single_le_sum (f := fun j => (r j)^2) (fun _ _ => sq_nonneg _) (mem_univ i)) h6
    have ha : -(1/8) ≤ η * r i := by
      nlinarith [mul_le_mul_of_nonneg_left hi (sq_nonneg η), sq_nonneg (η * r i + 1/8)]
    rw [show 2*η^2*(r i)^2 = 2*(η*r i)^2 by ring]
    apply log_lower _ _ _ ha hd
    · rw [← mul_sub]
      exact mul_nonneg hη.le (hround i).1
    · rw [← mul_sub, ← mul_one_div η]
      exact mul_le_mul_of_nonneg_left (hround i).2 hη.le
  apply le_trans _ (sum_le_sum (s := univ) (fun i _ => hp i))
  rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, sum_const,
    nsmul_eq_mul, card_univ, Fintype.card_fin]
  have hlo := residual_lower H hH' r u (fun i => (hround i).1) hupdate
  have hk : 0 ≤ η - 2*η^2 := by nlinarith [mul_le_mul_of_nonneg_left hη' hη.le]
  have hb : η * m / (32*H) ≤ (η - 2*η^2) * (m / (18*H)) - m * (2*(η/(1000*H))) := by
    field_simp
    nlinarith
  linarith only [hb, mul_le_mul_of_nonneg_left hlo hk, mul_le_mul_of_nonneg_left h7 hη.le]

end XYSort
end

-- Solutions.Rounding
section
namespace XYSort
theorem rounding {m q : ℕ} (F : Fin m → Fin q → ℝ) (z : Fin q → ℝ)
    (u : Fin q → ℤ) (R : ℝ) (hR : 2 ≤ R) (hq : (q : ℝ) ≤ R)
    (hF : ∀ i j, |F i j| ≤ R) (hu : ∀ j, |(u j : ℝ) - R^10 * z j| ≤ 1)
    (i : Fin m) (hi : 1 / (2*R^6) ≤ ∑ j, F i j * z j) :
    1 ≤ ∑ j, F i j * (u j : ℝ) := by
  have hpos : 0 < R := by linarith
  have hh : 4 ≤ R^2 := by nlinarith
  have he (j : Fin q) : R^10 * (F i j * z j) - F i j * (u j : ℝ) ≤ R := by
    have hn := (abs_le.mp (show |F i j * ((u j : ℝ) - R^10 * z j)| ≤ R from by
      rw [abs_mul]
      exact (mul_le_mul (hF i j) (hu j) (abs_nonneg _) hpos.le).trans (by simp))).1
    linarith
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ => he j)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  have hl : R^4 / 2 ≤ R^10 * ∑ j, F i j * z j := by
    calc
      _ = R^10 * (1 / (2*R^6)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hi (by positivity)
  have hqr := mul_le_mul_of_nonneg_right hq hpos.le
  nlinarith [sq_nonneg (R^2 - 2)]

end XYSort
end

-- Solutions.Trial
section
namespace XYSort
open Finset
theorem trial_stops {m q T : ℕ} (hm : 0 < m) (H η R : ℝ)
    (hH : 1 ≤ H) (hη : 0 < η) (hR : 2 ≤ R) (hstep : 64 * η^2 * m ≤ 1)
    (hsize : (m : ℝ) * q ≤ R^2)
    (hbudget : R^4 + T * (η * R^2) ≤ R^6)
    (htime : 6 * Real.log R * (32 * H) < T * η)
    (F : Fin m → Fin q → ℝ) (v : Fin q → ℝ) (x : Fin m → ℝ)
    (hx : ∀ i, x i = ∑ j, F i j * v j) (hfeas : ∀ i, 1 ≤ x i)
    (hv : ∀ j, |v j| ≤ R) (hinit : ∑ i, x i ≤ R^4)
    (w r u : ℕ → Fin m → ℝ) (z : ℕ → Fin q → ℝ)
    (hw : ∀ i, w 0 i = 1)
    (hr : ∀ t < T, ∀ i, r t i = 1 - w t i * ∑ j, F i j * z t j)
    (hn : ∀ t < T, ∀ j, z t j + (∑ i, F i j * w t i ^ 2 *
      (∑ k, F i k * z t k)) = ∑ i, F i j * w t i)
    (hu : ∀ t < T, ∀ i, 0 ≤ r t i - u t i ∧ r t i - u t i ≤ 1 / (1000 * H))
    (update : ∀ t < T, ∀ i, w (t+1) i = w t i * (1 + η * u t i)) :
    ∃ t < T, ((univ.filter (fun i => 1/3 < u t i)).card : ℝ) ≤ m / (2*H) ∧
      ∀ i, u t i ≤ 1/3 → 1 / (2*R^6) ≤ ∑ j, F i j * z t j := by
  have hp : 0 < H := by linarith
  have rp : 0 < R := by linarith
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hsmall : η ≤ 1/8 := by
    nlinarith [mul_nonneg (sq_nonneg η) (sub_nonneg.mpr hm'), sq_nonneg (η - 1/8)]
  have herr : 1 / (1000*H) ≤ (1:ℝ)/6 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have inv : ∀ t ≤ T, (∀ i, 0 < w t i) ∧
      (∑ i, w t i * x i) ≤ R^4 + t * (η * R^2) ∧
      (t : ℝ) * (η * m / (32*H)) ≤ ∑ i, Real.log (w t i) ∨
      ∃ s < t, ((univ.filter (fun i => 1/3 < u s i)).card : ℝ) ≤ m / (2*H) ∧
        ∀ i, u s i ≤ 1/3 → 1 / (2*R^6) ≤ ∑ j, F i j * z s j := by
    intro t ht
    induction t with
    | zero => left; simp [hw, hinit]
    | succ t ih =>
      have lt : t < T := ht
      rcases ih lt.le with ⟨pos,ub,lb⟩|⟨s,hs,rest⟩
      case inr => exact Or.inr ⟨s,by omega,rest⟩
      obtain ⟨_,bd,eq,grow⟩ := energy F (w t) (z t) (r t) (hr t lt) (hn t lt)
      have nz := sum_nonneg (s := univ) (fun j _ => sq_nonneg (z t j))
      have h6 : ∑ i, r t i ^ 2 ≤ (m:ℝ) := by linarith
      have h7 : ∑ i, r t i ^ 2 ≤ ∑ i, r t i := by linarith
      by_cases stop : ((univ.filter (fun i => 1/3 < u t i)).card : ℝ) ≤ m / (2*H)
      · right
        refine ⟨t,by omega,stop,?_⟩
        intro i hi
        have wi : w t i ≤ R^6 := by
          calc
            _ ≤ w t i * x i := le_mul_of_one_le_right (pos i).le (hfeas i)
            _ ≤ ∑ j, w t j * x j := single_le_sum (fun j _ =>
              mul_nonneg (pos j).le (by linarith [hfeas j])) (mem_univ i)
            _ ≤ _ := ub.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_right
              (Nat.cast_le.mpr lt.le) (by positivity))).trans hbudget)
        have hhalf : (1:ℝ)/2 ≤ w t i * ∑ j, F i j * z t j := by
          linarith [hr t lt i,(hu t lt i).2]
        apply le_trans _ ((div_le_iff₀ (pos i)).mpr (by rw [mul_comm]; exact hhalf) :
          1/2 / w t i ≤ ∑ j, F i j * z t j)
        have hwpos := pos i
        field_simp; linarith only [wi]
      have fac (i : Fin m) : 0 < 1 + η * u t i := by
        have hi : (r t i)^2 ≤ (m : ℝ) := le_trans
          (single_le_sum (f := fun j => (r t j)^2) (fun _ _ => sq_nonneg _) (mem_univ i)) h6
        have ha : -(1/8) ≤ η * r t i := by
          nlinarith [mul_le_mul_of_nonneg_left hi (sq_nonneg η), sq_nonneg (η * r t i + 1/8)]
        nlinarith [(hu t lt i).2]
      left
      refine ⟨fun i => by rw [update t lt]; exact mul_pos (pos i) (fac i), ?_, ?_⟩
      · simp_rw [update t lt]
        have g := grow v x (u t) η R hx hfeas (fun i => (pos i).le)
          (fun i => sub_nonneg.mp (hu t lt i).1) hη.le hv hsize
        push_cast
        linarith
      · have gain := potential hm H η hH hη hstep (r t) (u t) h6 h7 (hu t lt) (lt_of_not_ge stop)
        have splitting (i : Fin m) : Real.log (w (t+1) i) =
            Real.log (w t i) + Real.log (1 + η * u t i) := by
          rw [update t lt, Real.log_mul (pos i).ne' (fac i).ne']
        simp_rw [splitting, sum_add_distrib]
        push_cast
        linarith
  rcases inv T le_rfl with ⟨pos,ub,lb⟩|done
  · have hlog (i : Fin m) : Real.log (w T i) ≤ 6 * Real.log R := by
      have wi : w T i ≤ R^6 := calc
        _ ≤ w T i * x i := le_mul_of_one_le_right (pos i).le (hfeas i)
        _ ≤ ∑ j, w T j * x j := single_le_sum (fun j _ =>
          mul_nonneg (pos j).le (by linarith [hfeas j])) (mem_univ i)
        _ ≤ _ := ub.trans hbudget
      simpa [Real.log_pow] using Real.log_le_log (pos i) wi
    have h := lb.trans (sum_le_sum (s := univ) fun i _ => hlog i)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_div_assoc,
      div_le_iff₀ (by positivity)] at h
    exfalso
    linarith [mul_lt_mul_of_pos_right htime (show (0:ℝ) < m by linarith)]
  · exact done

end XYSort
end

-- Solutions.Dyadic
section
namespace XYSort
theorem roundResidual_error (m a : ℕ) (r approx : ℝ)
    (ha : |approx - r| ≤ (m : ℝ) / 2^a) :
    0 ≤ r - roundResidual m a approx ∧
    r - roundResidual m a approx ≤ (2*(m:ℝ)+1) / 2^a := by
  have hp : (0:ℝ) < 2^a := by positivity
  have hlo := (le_div_iff₀ hp).mp (abs_le.mp ha).2
  have hhi := (le_div_iff₀ hp).mp (show r - approx ≤ (m:ℝ)/2^a by
    linarith [(abs_le.mp ha).1])
  unfold roundResidual
  constructor
  · rw [sub_nonneg, div_le_iff₀ hp]
    linarith [Int.floor_le ((2:ℝ)^a * approx - m)]
  · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hp]
    linarith [Int.lt_floor_add_one ((2:ℝ)^a * approx - m)]

theorem multiplier_range {m a : ℕ} (hm : 0 < m) (r approx η H : ℝ)
    (hH : 1 ≤ H) (hη : 0 < η) (hstep : 64*η^2*m ≤ 1)
    (hr : r^2 ≤ (m:ℝ)) (ha : |approx - r| ≤ (m : ℝ)/2^a)
    (hbits : (2*(m:ℝ)+1)*(1000*H) ≤ 2^a) :
    1/2 ≤ 1 + η * roundResidual m a approx ∧
    1 + η * roundResidual m a approx ≤ 2 := by
  have hpos : 0 < H := by linarith
  have h1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hb : η ≤ 1/8 := by
    nlinarith [mul_nonneg (sq_nonneg η) (sub_nonneg.mpr h1), sq_nonneg (η - 1/8)]
  have he : (2*(m:ℝ)+1)/2^a ≤ 1/(1000*H) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; simpa
  have h2 := (roundResidual_error m a r approx ha).2.trans he
  have h3 : 1/(1000*H) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; linarith
  have hlo := (roundResidual_error m a r approx ha).1
  have hh := mul_le_mul_of_nonneg_left hr (sq_nonneg η)
  have hd := mul_le_mul_of_nonneg_left (h2.trans h3) hη.le
  constructor <;> nlinarith [sq_nonneg (η*r + 1/8), sq_nonneg (η*r - 1/8)]

end XYSort
end

-- Solutions.ProjectionRead
section
namespace XYSort.NormalSolve
open Matrix Finset
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {m q a B : ℕ}
theorem target_norm (m q : ℕ) :
    ‖(EuclideanSpace.equiv _ ℝ).symm (target m q)‖ = Real.sqrt m := by
  rw [EuclideanSpace.norm_eq]
  simp [target,Fintype.sum_sum_type]

theorem target_entry_error (P Q : AugMatrix m q) (i : Fin m ⊕ Fin q) :
    |(P *ᵥ target m q) i - (Q *ᵥ target m q) i| ≤ ‖P-Q‖ * Real.sqrt m := by
  let v := (EuclideanSpace.equiv _ ℝ).symm (target m q)
  have err := Matrix.l2_opNorm_mulVec (P-Q) v
  have point := (PiLp.norm_apply_le _ i).trans err
  rw [show ‖v‖ = Real.sqrt m from target_norm _ _] at point
  rw [← Real.norm_eq_abs,← Pi.sub_apply,← Matrix.sub_mulVec]
  exact point

private theorem entry_error_bits (P Q : AugMatrix m q)
    (h : ‖P-Q‖ ≤ 1 / 2^a) (i : Fin m ⊕ Fin q) :
    |(P *ᵥ target m q) i - (Q *ᵥ target m q) i| ≤ (m:ℝ) / 2^a := by
  have hs : Real.sqrt m ≤ (m:ℝ) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    exact_mod_cast (show m ≤ m^2 by
      cases m with
      | zero => simp
      | succ k => exact Nat.le_self_pow (by decide) _)
  apply (target_entry_error P Q i).trans
  apply (mul_le_mul h hs (Real.sqrt_nonneg _) (by positivity)).trans
  rw [div_mul_eq_mul_div,one_mul]

variable (F : Fin m → Fin q → ℝ) (w : Fin m → ℝ)
theorem readResidual_exact : readResidual (projection F w) = residual F w := by
  funext i
  rw [readResidual,projection_target,Sum.elim_inl,sub_sub_cancel]

theorem readSolution_exact : readSolution (projection F w) = solution F w := by
  funext j
  rw [readSolution,projection_target,Sum.elim_inr]

theorem readResidual_error {P : AugMatrix m q} (h : ‖P - projection F w‖ ≤ 1 / 2^a)
    (i : Fin m) : |readResidual P i - residual F w i| ≤ (m:ℝ) / 2^a := by
  rw [← readResidual_exact,readResidual,readResidual,sub_sub_sub_cancel_left,abs_sub_comm]
  exact entry_error_bits P _ h (.inl i)

theorem readSolution_error {P : AugMatrix m q}
    (h : ‖P - projection F w‖ ≤ 1 / 2^(a+10*B))
    (ha : 4*(m:ℝ) ≤ 2^a) (j : Fin q) :
    |readSolution P j - solution F w j| ≤ 1 / (4 * ((2:ℝ)^B)^10) := by
  rw [← readSolution_exact]
  apply (entry_error_bits P _ h (.inr j)).trans
  rw [div_le_div_iff₀ (by positivity) (by positivity),pow_add,mul_comm 10 B,pow_mul,one_mul]
  rw [← mul_assoc,mul_comm (m:ℝ)]
  exact mul_le_mul_of_nonneg_right ha (by positivity)

theorem iteration_bits {n : ℕ} (hn : 2 ≤ n) (hm : m ≤ n)
    {H : ℝ} (hH : H ≤ n) :
    (2*(m:ℝ)+1)*(1000*H) ≤ 2^(30*ell n) := by
  have ne : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hme : (m:ℝ) ≤ n := by exact_mod_cast hm
  have he := (parameter_bounds hn).1
  have hpow : 2*(n:ℝ) ≤ 2^(ell n) := by
    exact_mod_cast (show 2*n ≤ 2^(ell n) from Nat.le_pow_clog (by decide) _)
  calc
    _ ≤ (2*(m:ℝ)+1)*(1000*n) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hH (by norm_num)) (by positivity)
    _ ≤ (2:ℝ)^10 * (2*(n:ℝ))^2 := by nlinarith [mul_le_mul_of_nonneg_right hme (Nat.cast_nonneg n)]
    _ ≤ (2:ℝ)^10 * (2^(ell n))^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hpow _) (by positivity)
    _ = (2:ℝ)^(10+ell n*2) := by rw [pow_add,pow_mul]
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)

theorem final_bits {H : ℝ} (hH : 1 ≤ H)
    (hbits : (2*(m:ℝ)+1)*(1000*H) ≤ 2^a) :
    4*(m:ℝ) ≤ 2^a := by
  have h := mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg m)
  nlinarith [Nat.cast_nonneg (α := ℝ) m]

/-- Downward rounding ensures that no multiplier uses an overestimate. -/
theorem rounded_residual_error {H : ℝ} (hH : 1 ≤ H)
    (hbits : (2*(m:ℝ)+1)*(1000*H) ≤ 2^a)
    {P : AugMatrix m q} (h : ‖P - projection F w‖ ≤ 1 / 2^a) (i : Fin m) :
    0 ≤ residual F w i - roundResidual m a (readResidual P i) ∧
    residual F w i - roundResidual m a (readResidual P i) ≤ 1/(1000*H) := by
  have hp : 0 < H := by linarith
  obtain ⟨lo,hi⟩ := roundResidual_error _ _ _ _ (readResidual_error F w h i)
  refine ⟨lo,hi.trans ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  simpa using hbits

theorem read_multiplier_range (hm : 0 < m) {H η : ℝ}
    (hH : 1 ≤ H) (hη : 0 < η) (hstep : 64 * η^2 * m ≤ 1)
    (hbits : (2*(m:ℝ)+1)*(1000*H) ≤ 2^a)
    {P : AugMatrix m q} (h : ‖P - projection F w‖ ≤ 1 / 2^a) (i : Fin m) :
    1/2 ≤ 1 + η * roundResidual m a (readResidual P i) ∧
    1 + η * roundResidual m a (readResidual P i) ≤ 2 := by
  have henergy := (energy F w (solution F w) (residual F w)
    (fun _ => rfl) (equations F w)).2.1
  have hr : residual F w i ^ 2 ≤ (m:ℝ) := by
    apply (single_le_sum (s := univ) (f := fun j => residual F w j ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ i)).trans
    exact (le_add_of_nonneg_right (sum_nonneg (fun j _ => sq_nonneg (solution F w j)))).trans henergy
  exact multiplier_range hm _ _ η H hH hη hstep hr (readResidual_error F w h i) hbits

theorem read_bounded (hm : 0 < m) {H η : ℝ}
    (hH : 1 ≤ H) (hη : 0 < η) (hstep : 64 * η^2 * m ≤ 1)
    (hbits : (2*(m:ℝ)+1)*(1000*H) ≤ 2^a)
    {P : AugMatrix m q} (h : ‖P - projection F w‖ ≤ Projection.tol a) :
    Projection.Bounded 1 (fun i => 1 + η * roundResidual m a (readResidual P i)) := by
  intro i
  simpa only [pow_one] using read_multiplier_range F w hm hH hη hstep hbits h i

theorem projection_stop {T : ℕ} (hm : 0 < m) (H η R : ℝ)
    (hH : 1 ≤ H) (hη : 0 < η) (hR : 2 ≤ R) (hstep : 64 * η^2 * m ≤ 1)
    (hsize : (m : ℝ) * q ≤ R^2) (hbudget : R^4 + T * (η * R^2) ≤ R^6)
    (htime : 6 * Real.log R * (32 * H) < T * η)
    (F : Fin m → Fin q → ℝ) (v : Fin q → ℝ) (x : Fin m → ℝ)
    (hx : ∀ i, x i = ∑ j, F i j * v j) (hfeas : ∀ i, 1 ≤ x i)
    (hv : ∀ j, |v j| ≤ R) (hinit : ∑ i, x i ≤ R^4)
    (w : ℕ → Fin m → ℝ) (P : ℕ → AugMatrix m q)
    (hw : ∀ i, w 0 i = 1)
    (hbits : (2*(m:ℝ)+1)*(1000*H) ≤ 2^a)
    (hp : ∀ t < T, ‖P t - projection F (w t)‖ ≤ Projection.tol a)
    (update : ∀ t < T, ∀ i,
      w (t+1) i = w t i * (1 + η * roundResidual m a (readResidual (P t) i))) :
    ∃ t < T, Stop H a (P t) := by
  obtain ⟨t,ht,count,_⟩ := trial_stops hm H η R hH hη hR hstep hsize hbudget htime
    F v x hx hfeas hv hinit w (fun t => residual F (w t))
    (fun t i => roundResidual m a (readResidual (P t) i)) (fun t => solution F (w t))
    hw (fun _ _ _ => rfl) (fun _ _ => equations _ _)
    (fun t ht => rounded_residual_error F (w t) hH hbits (hp t ht)) update
  exact ⟨t,ht,count⟩

/-- Any successful stopping test works, so the high-precision solve is
needed only once. The final weight bound can be checked independently. -/
theorem final_output (H R : ℝ) (hH : 1 ≤ H) (hR : 2 ≤ R) (hB : R = (2:ℝ)^B)
    (hbits : (2*(m:ℝ)+1)*(1000*H) ≤ 2^a) {P Q : AugMatrix m q}
    (hp : ‖P - projection F w‖ ≤ Projection.tol a) (stop : Stop H a P)
    (hw : Projection.Positive w) (bound : ∀ i, w i ≤ R^6)
    (hq' : ‖Q - projection F w‖ ≤ Projection.tol (a+10*B))
    (hq : (q:ℝ) ≤ R) (hF : ∀ i j, |F i j| ≤ R) (hmR : (m:ℝ) ≤ R^2) :
    ∃ y : Fin q → ℤ,
      (∀ j, y j = ⌊R^10 * readSolution Q j + 1/2⌋) ∧
      (∀ j, |(y j : ℝ)| ≤ R^11 + 1) ∧
      ((univ.filter (fun i => (∑ j, F i j * (y j : ℝ)) < 1)).card : ℝ) ≤ m / (2*H) := by
  have hpos : 0 < R := by linarith
  have hH' : 0 < H := by linarith
  have err (j : Fin q) : |readSolution Q j - solution F w j| ≤ 1 / (4*R^10) := by
    rw [hB]
    exact readSolution_error F w hq' (final_bits hH hbits) j
  let y (j : Fin q) := ⌊R^10 * readSolution Q j + 1/2⌋
  have close (j : Fin q) : |(y j:ℝ) - R^10 * solution F w j| ≤ 1 := by
    have h := (le_div_iff₀ (by positivity : (0:ℝ) < 4*R^10)).mp (err j)
    have h1 := mul_le_mul_of_nonneg_right (le_abs_self (readSolution Q j - solution F w j))
      (by positivity : (0:ℝ) ≤ 4*R^10)
    have h2 := mul_le_mul_of_nonneg_right (neg_le_abs (readSolution Q j - solution F w j))
      (by positivity : (0:ℝ) ≤ 4*R^10)
    dsimp [y]
    apply abs_le.mpr
    constructor <;> linarith only [h,h1,h2,Int.floor_le (R^10 * readSolution Q j + 1/2),
      Int.lt_floor_add_one (R^10 * readSolution Q j + 1/2)]
  refine ⟨y,fun _ => rfl,?_,?_⟩
  · intro j
    have hz := (energy F w (solution F w) (residual F w) (fun _ => rfl) (equations F w)).2.1
    have hsq : solution F w j ^ 2 ≤ R^2 := calc
      _ ≤ ∑ k, solution F w k ^ 2 := single_le_sum (fun _ _ => sq_nonneg _) (mem_univ j)
      _ ≤ _ := by linarith only [hz,hmR,sum_nonneg (s := univ) (fun i _ => sq_nonneg (residual F w i))]
    have hpoint : |solution F w j| ≤ R := by nlinarith [sq_abs (solution F w j)]
    have ht : |R^10 * solution F w j| ≤ R^11 := by
      rw [abs_mul,abs_of_nonneg (pow_nonneg hpos.le 10),pow_succ R 10]
      exact mul_le_mul_of_nonneg_left hpoint (pow_nonneg hpos.le 10)
    exact abs_le.mpr (by constructor <;> linarith [(abs_le.mp ht).1,(abs_le.mp ht).2,
      (abs_le.mp (close j)).1,(abs_le.mp (close j)).2])
  · unfold Stop at stop
    apply le_trans _ stop
    apply Nat.cast_le.mpr
    apply card_le_card
    intro i hi
    refine mem_filter.mpr ⟨mem_univ _,lt_of_not_ge ?_⟩
    intro small
    have tiny : 1/(1000*H) ≤ 1/6 := by rw [div_le_iff₀ (by positivity)]; linarith
    have up := (rounded_residual_error F w hH hbits hp i).2.trans tiny
    unfold residual at up
    have half : (1:ℝ)/2 ≤ w i * ∑ j, F i j * solution F w j := by linarith
    have margin : 1/(2*R^6) ≤ ∑ j, F i j * solution F w j := by
      rw [show (1:ℝ)/(2*R^6) = 1/2/R^6 by field_simp]
      apply le_trans (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1/2) (hw i) (bound i))
      rw [div_le_iff₀ (hw i),mul_comm]
      exact half
    exact (not_lt_of_ge (rounding F (solution F w) y R hR hq hF close i margin))
      (mem_filter.mp hi).2

/-- The weight cap is valid up to and including the padded final time.
Unchanged steps need no accurate matrix. -/
theorem weight_bound {T : ℕ} (H η R : ℝ)
    (hH : 1 ≤ H) (hη : 0 < η) (hR : 2 ≤ R)
    (hsize : (m : ℝ) * q ≤ R^2) (hbudget : R^4 + T * (η * R^2) ≤ R^6)
    (F : Fin m → Fin q → ℝ) (v : Fin q → ℝ) (x : Fin m → ℝ)
    (hx : ∀ i, x i = ∑ j, F i j * v j) (hfeas : ∀ i, 1 ≤ x i)
    (hv : ∀ j, |v j| ≤ R) (hinit : ∑ i, x i ≤ R^4)
    (w : ℕ → Fin m → ℝ) (P : ℕ → AugMatrix m q)
    (hw : ∀ i, w 0 i = 1) (pos : ∀ t ≤ T, Projection.Positive (w t))
    (hbits : (2*(m:ℝ)+1)*(1000*H) ≤ 2^a)
    (step : ∀ t < T, w (t+1) = w t ∨
      (‖P t - projection F (w t)‖ ≤ Projection.tol a ∧
      ∀ i, w (t+1) i = w t i * (1 + η * roundResidual m a (readResidual (P t) i)))) :
    ∀ t ≤ T, ∀ i, w t i ≤ R^6 := by
  have hr : 0 < R := by linarith
  have mass (t : ℕ) (ht : t ≤ T) :
      ∑ i, w t i * x i ≤ R^4 + t * (η * R^2) := by
    induction t with
    | zero => simpa [hw] using hinit
    | succ t ih =>
      have ht' : t < T := ht
      have prev := ih ht'.le
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]
      rcases step t ht' with same|⟨hp,update⟩
      · rw [same]
        exact le_add_of_le_of_nonneg prev (by positivity)
      · have grow := (energy F (w t) (solution F (w t)) (residual F (w t))
          (fun _ => rfl) (equations F (w t))).2.2.2
        have gain := grow v x (fun i => roundResidual m a (readResidual (P t) i)) η R
          hx hfeas (fun i => (pos t ht'.le i).le)
          (fun i => sub_nonneg.mp (rounded_residual_error F (w t) hH hbits hp i).1) hη.le hv hsize
        simp_rw [update]
        exact gain.trans (add_le_add prev le_rfl)
  intro t ht i
  calc
    w t i ≤ w t i * x i := le_mul_of_one_le_right (pos t ht i).le (hfeas i)
    _ ≤ ∑ j, w t j * x j := single_le_sum
      (fun j _ => mul_nonneg (pos t ht j).le (by linarith [hfeas j])) (mem_univ i)
    _ ≤ R^4 + t * (η * R^2) := mass t ht
    _ ≤ R^4 + T * (η * R^2) := add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) (by positivity))
    _ ≤ _ := hbudget

end
end XYSort.NormalSolve
end

-- Solutions.ApproxEngine
section
namespace XYSort.NormalSolve
open Projection Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {m q : ℕ}
def Inverts (inv : Inverter m q) : Prop :=
  ∀ (i : ℕ) (X : AugMatrix m q), X.PosDef → ‖X‖ ≤ (2:ℝ)^i →
    ‖X⁻¹‖ ≤ (2:ℝ)^i → ‖inv i X - X⁻¹‖ ≤ tol i

theorem balance_symm (Q : AugMatrix m q) : (balance Q)ᵀ = balance Q := by
  rw [balance,transpose_smul,transpose_add,transpose_transpose,add_comm]

theorem balance_close (Q : AugMatrix m q) {P : AugMatrix m q} (sym : Pᵀ = P) :
    ‖balance Q - P‖ ≤ ‖Q - P‖ := by
  have eq : balance Q - P = (1/2:ℝ) • ((Q-P)+(Q-P)ᵀ) := by
    ext i j
    simp [balance,transpose_sub,sym]
    ring
  have tr : ‖(Q-P)ᵀ‖ = ‖Q-P‖ := by
    rw [← conjTranspose_eq_transpose_of_trivial,l2_opNorm_conjTranspose]
  rw [eq,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  linarith only [tr,norm_add_le (Q-P) (Q-P)ᵀ]

variable (F : Fin m → Fin q → ℝ) {a : ℕ} {H η : ℝ}
    {inv : Inverter m q}
def engineModel (hm : 0 < m) (hq : q ≤ m) (hH : 1 ≤ H) (hη : 0 < η)
    (hstep : 64 * η^2 * m ≤ 1)
    (hbits : (2*(m:ℝ)+1)*(1000*H) ≤ 2^a)
    (acc : Inverts inv) : Model (engine a H η inv) a where
  exactAt := projection F
  err := fun U V => ‖U - V‖
  triangle := fun U V W => by
    simpa only [sub_add_sub_cancel] using norm_add_le (U-V) (V-W)
  truncate_error := by
    intro p b
    have size : Fintype.card (Fin m ⊕ Fin q) ≤ 2*m := by simp; omega
    simpa [engine,tol,div_eq_mul_inv] using roundMatrix_error b p size size
  advance_error := by
    intro w p h D b _ hd _ close
    have hs : 1 ≤ (2:ℝ)^h := one_le_pow₀ (by norm_num)
    have size : Fintype.card (Fin m ⊕ Fin q) ≤ 2*m := by simp; omega
    let d : Fin m ⊕ Fin q → ℝ := Sum.elim D (fun _ => 1)
    have lo : ∀ j, 1 / (2:ℝ)^h ≤ d j := by
      rintro (i|j)
      · exact (hd i).1
      · exact div_le_self zero_le_one hs
    have up : ∀ j, d j ≤ (2:ℝ)^h := by
      rintro (i|j)
      · exact (hd i).2
      · exact hs
    obtain ⟨sym,idem,_⟩ := projection_spec F w
    have better := balance_close p sym
    have close' := better.trans close
    obtain ⟨pd,hn,hi⟩ := aux_positive sym idem hs lo up (balance_symm p) close'
    have room : 8*((2:ℝ)^h)^2 ≤ (2:ℝ)^(inverseBits b h) := by
      rw [show (8:ℝ) = 2^3 by norm_num,← pow_mul,← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by unfold inverseBits; omega)
    have ok := acc (inverseBits b h) _ pd (hn.trans room)
      (hi.trans ((mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ) ≤ 8) (sq_nonneg _)).trans room))
    have e := Projection.advance_error (i:=inverseBits b h) (b:=entryBits m b)
      size inv (fun _ => ok) sym idem hs lo up close'
    rw [show diagonal d = rowScaling q D by rfl, update_projection] at e
    exact e.trans (add_le_add_left (add_le_add_left (mul_le_mul_of_nonneg_left better (by positivity)) _) _)
  step_bound := by
    intro s p w _ close
    have idle : Bounded 1 (1 : Vec m) := by intro i; simp; norm_num
    change Bounded 1 (decideStep a H η s p).2
    cases s with
    | some y => exact idle
    | none =>
      simp only [decideStep]
      split
      · exact idle
      · exact read_bounded F w hm hH hη hstep hbits close

end
end XYSort.NormalSolve
end

-- Solutions.StoppedTrace
section
namespace XYSort.NormalSolve
open Projection Finset
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {m q T a : ℕ} {H η R : ℝ}
variable (F : Fin m → Fin q → ℝ)
structure TrialData (T a : ℕ) (H η R : ℝ) : Prop where
  rows : 0 < m
  dim : q ≤ m
  hH : 1 ≤ H
  eta : 0 < η
  radius : 2 ≤ R
  step : 64 * η^2 * m ≤ 1
  size : (m:ℝ) * q ≤ R^2
  budget : R^4 + T * (η * R^2) ≤ R^6
  time : 6 * Real.log R * (32 * H) < T * η
  bits : (2*(m:ℝ)+1)*(1000*H) ≤ 2^a
  feasible : ∃ v : Fin q → ℝ, ∃ x : Fin m → ℝ, (∀ i, x i = ∑ j, F i j * v j) ∧
    (∀ i, 1 ≤ x i) ∧ (∀ j, |v j| ≤ R) ∧ (∑ i, x i ≤ R^4)

variable {F}
theorem trace_stop {inv : Inverter m q} (acc : Inverts inv) (data : TrialData F T a H η R)
    {s : Option (AugMatrix m q)} {u : Vec m}
    (trace : Trace (engineModel F data.rows data.dim data.hH data.eta data.step data.bits acc)
      T (none,1) (s,u)) :
    Positive u ∧ (∀ i, u i ≤ R^6) ∧
      ∃ Z, s = some Z ∧ Stop H a Z ∧ ‖Z - projection F u‖ ≤ tol a := by
  obtain ⟨f,h0,ht,leg⟩ := trace
  let w := fun t => (f t).2
  let state := fun t => (f t).1
  have w0 : ∀ i, w 0 i = 1 := by simp [w,h0]
  have start : state 0 = none := by simp [state,h0]
  have pos : ∀ t ≤ T, Positive (w t) := by
    intro t h
    cases t with
    | zero => intro i; rw [w0]; norm_num
    | succ t =>
      obtain ⟨hp,p,_,hd,eq⟩ := leg t h
      unfold w
      rw [eq]
      exact hp.mul hd.positive
  have get : ∀ t : ℕ, ∃ p : AugMatrix m q, t < T →
      ‖p - projection F (w t)‖ ≤ tol a ∧
      state (t+1) = (decideStep a H η (state t) p).1 ∧
      w (t+1) = w t * (decideStep a H η (state t) p).2 := by
    intro t
    by_cases h : t < T
    · obtain ⟨_,p,close,_,eq⟩ := leg t h
      have fst := congrArg Prod.fst eq
      have snd := congrArg Prod.snd eq
      exact ⟨p,fun _ => ⟨close,fst,snd⟩⟩
    · exact ⟨0,fun h' => False.elim (h h')⟩
  choose P hp using get
  obtain ⟨v,x,hx,feas,hv,init⟩ := data.feasible
  have cap := weight_bound H η R data.hH data.eta data.radius data.size data.budget
    F v x hx feas hv init w P w0 pos data.bits (by
      intro t hl
      obtain ⟨close,_,next⟩ := hp t hl
      rw [next]
      cases h : state t with
      | some y => exact Or.inl (mul_one _)
      | none =>
        simp only [decideStep]
        split
        · exact Or.inl (mul_one _)
        · exact Or.inr ⟨close,fun i => rfl⟩)
  have cert : ∀ t ≤ T, ∀ Z, state t = some Z → Stop H a Z ∧ ‖Z - projection F (w t)‖ ≤ tol a := by
    intro t hl
    induction t with
    | zero => simp [start]
    | succ t ih =>
      intro Z z
      obtain ⟨close,next,wt⟩ := hp t hl
      rw [next] at z
      cases h : state t with
      | some Y =>
        rw [h] at wt z
        simp only [decideStep,Option.some.injEq] at z
        subst Y
        rw [wt,decideStep,mul_one]
        exact ih (by omega) Z h
      | none =>
        rw [h] at wt z
        by_cases test : Stop H a (P t)
        · simp only [decideStep,if_pos test,Option.some.injEq] at z
          subst Z
          rw [wt,decideStep,if_pos test,mul_one]
          exact ⟨test,close⟩
        · simp [decideStep,test] at z
  have wt : w T = u := congrArg Prod.snd ht
  have st : state T = s := congrArg Prod.fst ht
  rw [← wt,← st]
  refine ⟨pos T le_rfl,cap T le_rfl,?_⟩
  cases hlast : state T with
  | some Z => exact ⟨Z,rfl,cert T le_rfl Z hlast⟩
  | none =>
    have un : ∀ t ≤ T, state t = none := by
      intro t hl
      induction hl using Nat.decreasingInduction with
      | self => exact hlast
      | of_succ t ht ih =>
        rw [(hp t ht).2.1] at ih
        cases h : state t with
        | none => rfl
        | some y => simp [h,decideStep] at ih
    have active (t : ℕ) (hl : t < T) : ¬ Stop H a (P t) := by
      intro test
      have z := (hp t hl).2.1
      simp [un _ hl,un t hl.le,decideStep,test] at z
    obtain ⟨t,hl,test⟩ := projection_stop data.rows H η R data.hH data.eta data.radius
      data.step data.size data.budget data.time F v x hx feas hv init w P w0 data.bits
      (fun t h => (hp t h).1) (by
        intro t h i
        rw [(hp t h).2.2,un t h.le,decideStep,if_neg (active t h)]
        rfl)
    exact (active t hl test).elim

end
end XYSort.NormalSolve
end

-- Solutions.TrialParameters
section
namespace XYSort.TrialParams
open Finset
noncomputable section
variable {n m q B : ℕ} {H : ℝ}
theorem eta_pos (m : ℕ) : 0 < eta m := by unfold eta; positivity

theorem eta_le_one (m : ℕ) : eta m ≤ 1 := by
  rw [eta,div_le_iff₀ (by positivity),one_mul]
  exact one_le_pow₀ (by norm_num)

private theorem power_bounds (hm : 0 < m) :
    64 * (m:ℝ) ≤ ((2:ℝ)^exponent m)^2 ∧
      ((2:ℝ)^exponent m)^2 ≤ 256 * (m:ℝ) := by
  let c := Nat.clog 2 m
  let e := (c+1)/2
  obtain ⟨lo,hi⟩ := Projection.padded_bounds hm
  change m ≤ 2^c at lo
  change 2^c ≤ 2*m at hi
  have l : m ≤ 2^(e*2) := lo.trans (Nat.pow_le_pow_right (by decide) (by unfold e; omega))
  have u : 2^(e*2) ≤ 4*m := by
    apply (Nat.pow_le_pow_right (by decide : 0 < 2) (show e*2 ≤ c+1 by unfold e; omega)).trans
    rw [pow_succ]
    omega
  have eq : (2^exponent m : ℕ)^2 = 64 * 2^(e*2) := by
    change (2^(3+e) : ℕ)^2 = _
    rw [pow_add,mul_pow,pow_mul 2 e 2]
    rfl
  have h : 64 * m ≤ (2^exponent m : ℕ)^2 ∧ (2^exponent m : ℕ)^2 ≤ 256 * m := by
    rw [eq]
    omega
  exact_mod_cast h

theorem eta_range (hm : 0 < m) :
    1 / (16 * Real.sqrt m) ≤ eta m ∧ eta m ≤ 1 / (8 * Real.sqrt m) := by
  have low := (power_bounds hm).1
  have high := (power_bounds hm).2
  have sq : (Real.sqrt m)^2 = m := Real.sq_sqrt (Nat.cast_nonneg _)
  have hp : (0:ℝ) < 2^exponent m := by positivity
  have hroot : 0 < Real.sqrt m := by positivity
  constructor
  · apply one_div_le_one_div_of_le hp
    nlinarith
  · apply one_div_le_one_div_of_le (by positivity)
    nlinarith

theorem eta_step (hm : 0 < m) : 64 * (eta m)^2 * m ≤ 1 := by
  rw [eta,div_pow,one_pow,← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  simpa using (power_bounds hm).1

theorem initial_bound (F : Fin m → Fin q → ℝ) (v : Fin q → ℝ) (R : ℝ)
    (hsize : (m:ℝ)*q ≤ R^2) (hF : ∀ i j, |F i j| ≤ R) (hv : ∀ j, |v j| ≤ R) :
    ∑ i, ∑ j, F i j * v j ≤ R^4 := by
  have h (i : Fin m) (j : Fin q) : F i j * v j ≤ R^2 := by
    apply (le_abs_self _).trans
    rw [abs_mul,pow_two]
    exact mul_le_mul (hF i j) (hv j) (abs_nonneg _) ((abs_nonneg _).trans (hF i j))
  calc
    _ ≤ ∑ _ : Fin m, ∑ _ : Fin q, R^2 := sum_le_sum fun i _ => sum_le_sum fun j _ => h i j
    _ = (m:ℝ)*q*R^2 := by simp [mul_assoc]
    _ ≤ R^2 * R^2 := mul_le_mul_of_nonneg_right hsize (sq_nonneg _)
    _ = _ := by ring

theorem length_lower (m B : ℕ) (H : ℝ) :
    512 * (B:ℝ) * H ≤ (trialLength m B H : ℝ) * eta m :=
  (div_le_iff₀ (eta_pos _)).mp (Nat.le_ceil _)

theorem bits_le_length (m : ℕ) (B : ℕ) (hH : 1 ≤ H) : B ≤ trialLength m B H := by
  have h1 := mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg B)
  have h2 := mul_le_mul_of_nonneg_left (eta_le_one m) (Nat.cast_nonneg (α := ℝ) (trialLength m B H))
  apply (Nat.cast_le (α := ℝ)).mp
  linarith [length_lower m B H,Nat.cast_nonneg (α := ℝ) B]

theorem length_upper (hm : 0 < m) (B : ℕ) (hH : 1 ≤ H) :
    (trialLength m B H : ℝ) ≤ 8192 * B * H * Real.sqrt m + 1 := by
  have hp : 0 < H := by linarith
  unfold trialLength
  have he := eta_pos m
  apply (Nat.ceil_lt_add_one (by positivity : 0 ≤ 512*(B:ℝ)*H/eta m)).le.trans
  refine add_le_add ?_ le_rfl
  have ht := (div_le_iff₀ (by positivity : 0 < 16 * Real.sqrt m)).mp (eta_range hm).1
  have hh := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 512*(B:ℝ)*H)
  apply (div_le_iff₀ he).mpr
  linarith only [hh]

private theorem time_bound (m : ℕ) (hB : 0 < B) (hH : 1 ≤ H) :
    6 * Real.log ((2:ℝ)^B) * (32 * H) < (trialLength m B H : ℝ) * eta m := by
  have hp : 0 < H := by linarith
  have hl : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [Real.log_pow]
  apply lt_of_lt_of_le _ (length_lower m B H)
  have h := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (B:ℝ)*H)
  linarith only [h,show (0:ℝ) < (B:ℝ)*H by positivity]

private theorem padded_budget (m : ℕ) (hB : 0 < B) (hH : 1 ≤ H)
    (hR : 64 ≤ (2:ℝ)^B) (hHR : H ≤ (2:ℝ)^B) :
    let R := (2:ℝ)^B
    let T := trialLength m B H
    R^4 + (Projection.padded T : ℝ) * (eta m * R^2) ≤ R^6 := by
  intro R T
  have hp : 0 < H := by linarith
  have hr : 64 ≤ R := hR
  have hb : (B:ℝ) ≤ R := by
    unfold R
    exact_mod_cast (Nat.lt_two_pow_self (n := B)).le
  have ht : 0 < T := hB.trans_le (bits_le_length m B hH)
  have pad : (Projection.padded T : ℝ) ≤ 2*(T:ℝ) := by
    exact_mod_cast (Projection.padded_bounds ht).2
  have heta := eta_pos m
  have ceil : (T : ℝ) ≤ 512*(B:ℝ)*H / eta m + 1 :=
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ 512*(B:ℝ)*H / eta m)).le
  have len := mul_le_mul_of_nonneg_right ceil heta.le
  rw [add_mul,div_mul_cancel₀ _ heta.ne',one_mul] at len
  have bh : (B:ℝ)*H ≤ R^2 := by
    rw [pow_two]
    exact mul_le_mul hb hHR hp.le (by linarith)
  have r2 : 1027 ≤ R^2 := by nlinarith
  have cap : (Projection.padded T : ℝ)*eta m ≤ 1026*R^2 := by
    linarith only [mul_le_mul_of_nonneg_right pad heta.le,len,eta_le_one m,bh,r2]
  calc
    _ = R^4 + (Projection.padded T:ℝ)*eta m * R^2 := by ring
    _ ≤ R^4 + 1026 * R^2 * R^2 := add_le_add le_rfl (mul_le_mul_of_nonneg_right cap (sq_nonneg _))
    _ = 1027 * R^4 := by ring
    _ ≤ R^2 * R^4 := mul_le_mul_of_nonneg_right r2 (by positivity)
    _ = R^6 := by ring

/-- All numerical hypotheses for the unpadded stopping proof and the
padded weight-bound proof, with the same choice of step and time limit. -/
structure Bounds (m q B : ℕ) (H : ℝ) : Prop where
  eta_pos : 0 < eta m
  eta_range : 1 / (16 * Real.sqrt m) ≤ eta m ∧ eta m ≤ 1 / (8 * Real.sqrt m)
  hR : 2 ≤ (2:ℝ)^B
  step : 64 * (eta m)^2 * m ≤ 1
  size : (m:ℝ)*q ≤ ((2:ℝ)^B)^2
  pos : 0 < trialLength m B H
  bits : B ≤ trialLength m B H
  upper : (trialLength m B H : ℝ) ≤ 8192 * B * H * Real.sqrt m + 1
  budget : let R := (2:ℝ)^B
           R^4 + (Projection.padded (trialLength m B H) : ℝ) * (eta m * R^2) ≤ R^6
  unpadded : let R := (2:ℝ)^B
             R^4 + (trialLength m B H : ℝ) * (eta m * R^2) ≤ R^6
  time : 6 * Real.log ((2:ℝ)^B) * (32*H) < (trialLength m B H : ℝ) * eta m
  hq : (q:ℝ) ≤ (2:ℝ)^B
  hmR : (m:ℝ) ≤ ((2:ℝ)^B)^2

theorem bounds (hn : 32 ≤ n) (hm : 0 < m) (hq : q ≤ m) (hmn : m ≤ n)
    (hB : ell n ≤ B) (hH : 1 ≤ H) (hHn : H ≤ n) : Bounds m q B H := by
  have hB' : 0 < B := (show 0 < ell n from Nat.clog_pos (by decide) (by omega)).trans_le hB
  have hpow : 2*n ≤ 2^B :=
    (Nat.le_pow_clog (by decide) (2*n)).trans (Nat.pow_le_pow_right (by decide) hB)
  have hR : 64 ≤ (2:ℝ)^B := by exact_mod_cast (show 64 ≤ 2^B by omega)
  have hnR : (n:ℝ) ≤ (2:ℝ)^B := by exact_mod_cast (show n ≤ 2^B by omega)
  have hmR : (m:ℝ) ≤ (2:ℝ)^B := (Nat.cast_le.mpr hmn).trans hnR
  have hqR : (q:ℝ) ≤ (2:ℝ)^B := (Nat.cast_le.mpr hq).trans hmR
  have hsize : (m:ℝ)*q ≤ ((2:ℝ)^B)^2 := by
    rw [pow_two]
    exact mul_le_mul hmR hqR (by positivity) (by positivity)
  have ht := hm.trans_le hmn
  have hbits := bits_le_length m B hH
  have pos := hB'.trans_le hbits
  have budget := padded_budget m hB' hH hR (hHn.trans hnR)
  refine ⟨eta_pos _,eta_range hm,by linarith,eta_step hm,hsize,pos,hbits,length_upper hm B hH,
    budget,?_,time_bound m hB' hH,hqR,?_⟩
  · exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Projection.padded_bounds pos).1)
      (mul_nonneg (eta_pos m).le (sq_nonneg _)))).trans budget
  · exact hmR.trans (by nlinarith)

end
end XYSort.TrialParams
end

-- Solutions.InitialProjection
section
namespace XYSort.NormalSolve
open Matrix Finset
open scoped Matrix.Norms.L2Operator
noncomputable section
section Rows
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]
theorem op_transpose (M : Matrix I J ℝ) : ‖Mᵀ‖ = ‖M‖ := by
  rw [← conjTranspose_eq_transpose_of_trivial,l2_opNorm_conjTranspose]

omit [Fintype I] [Fintype J] [DecidableEq I] in
def embedRows (f : I → J) : Matrix J I ℝ :=
  Matrix.of (fun j i => if j = f i then 1 else 0)

omit [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K] in
theorem extract_row (f : I → J) (M : Matrix J K ℝ) (i : I) (k : K) :
    ((embedRows f)ᵀ * M) i k = M (f i) k := by
  simp [embedRows,mul_apply,ite_mul]

theorem embedRows_norm {f : I → J} (hf : Function.Injective f) : ‖embedRows f‖ ≤ 1 := by
  have eq : (embedRows f)ᵀ * embedRows f = 1 := by
    ext i j
    rw [extract_row,Matrix.one_apply]
    simp [embedRows,hf.eq_iff]
  have h := l2_opNorm_conjTranspose_mul_self (embedRows f)
  rw [conjTranspose_eq_transpose_of_trivial,eq] at h
  have one : ‖(1 : Matrix I I ℝ)‖ ≤ 1 :=
    Projection.norm_projection_le transpose_one (Matrix.one_mul _)
  nlinarith [sq_nonneg (‖embedRows f‖ - 1)]

omit [DecidableEq I] in
theorem contract_left {A : Matrix I J ℝ} (h : ‖A‖ ≤ 1) (M : Matrix J K ℝ) :
    ‖A * M‖ ≤ ‖M‖ :=
  (l2_opNorm_mul _ _).trans ((mul_le_mul_of_nonneg_right h (norm_nonneg M)).trans_eq (one_mul _))

omit [DecidableEq I] in
theorem contract_right (M : Matrix I J ℝ) {A : Matrix J K ℝ} (h : ‖A‖ ≤ 1) :
    ‖M * A‖ ≤ ‖M‖ :=
  (l2_opNorm_mul _ _).trans ((mul_le_mul_of_nonneg_left h (norm_nonneg M)).trans_eq (mul_one _))

end Rows
variable {m q : ℕ} (F G : Fin m → Fin q → ℝ) (w v : Fin m → ℝ)
/-- The bottom q rows select a left inverse of M of norm at most one. -/
def bottom (m q : ℕ) : Matrix (Fin q) (Fin m ⊕ Fin q) ℝ :=
  (embedRows Sum.inr)ᵀ

theorem bottom_norm (m q : ℕ) : ‖bottom m q‖ ≤ 1 := by
  rw [bottom,op_transpose]
  exact embedRows_norm Sum.inr_injective

theorem bottom_mul : bottom m q * matrix F w = 1 := by
  ext i j
  rw [bottom,extract_row,matrix_inr,one_apply]

theorem projection_norm : ‖projection F w‖ ≤ 1 :=
  Projection.norm_projection_le (projector_symm _) (projector_idem _ (matrix_injective F w))

theorem complementary_norm : ‖1 - projection F w‖ ≤ 1 := by
  obtain ⟨hs,hi,_⟩ := projection_spec F w
  apply Projection.norm_projection_le
  · rw [transpose_sub,transpose_one,hs]
  · rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,hi,sub_self,sub_zero]

theorem inverse_gram_norm :
    ‖((matrix F w)ᵀ * matrix F w)⁻¹‖ ≤ 1 := by
  have eq : bottom m q * projection F w * (bottom m q)ᵀ = ((matrix F w)ᵀ * matrix F w)⁻¹ := by
    rw [projection,projector,← Matrix.mul_assoc,← Matrix.mul_assoc,bottom_mul,Matrix.one_mul,
      Matrix.mul_assoc,← transpose_mul,bottom_mul,transpose_one,Matrix.mul_one]
  rw [← eq]
  exact (contract_right _ ((op_transpose _).trans_le (bottom_norm m q))).trans
    ((contract_left (bottom_norm m q) _).trans (projection_norm F w))

/-- The component of the first projection orthogonal to the second image
is bounded by the perturbation of the underlying rectangular matrices. -/
theorem cross_norm :
    ‖(1 - projection G v) * projection F w‖ ≤ ‖matrix F w - matrix G v‖ := by
  have fixed : matrix F w * (bottom m q * projection F w) = projection F w := by
    unfold projection projector
    rw [← Matrix.mul_assoc (bottom m q),← Matrix.mul_assoc (bottom m q),bottom_mul,
      Matrix.one_mul,← Matrix.mul_assoc]
  have zero : (1 - projection G v) * matrix G v = 0 := by
    rw [Matrix.sub_mul,Matrix.one_mul,projection,projector_mul _ (matrix_injective G v),sub_self]
  have eq : (1 - projection G v) * (matrix F w - matrix G v) * (bottom m q * projection F w) =
      (1 - projection G v) * projection F w := by
    rw [Matrix.mul_sub,zero,sub_zero,Matrix.mul_assoc,fixed]
  rw [← eq]
  exact (contract_right _ ((contract_left (bottom_norm _ _) _).trans (projection_norm F w))).trans
    (contract_left (complementary_norm G v) _)

theorem projection_lipschitz :
    ‖projection F w - projection G v‖ ≤ 2 * ‖matrix F w - matrix G v‖ := by
  have eq : projection F w - projection G v =
      (1 - projection G v) * projection F w - ((1 - projection F w) * projection G v)ᵀ := by
    rw [transpose_mul,transpose_sub,transpose_one,(projection_spec F w).1,
      (projection_spec G v).1,Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,
      sub_sub_sub_cancel_right]
  rw [eq,two_mul]
  apply (norm_sub_le _ _).trans
  rw [op_transpose]
  exact add_le_add (cross_norm F G w v) ((cross_norm G F v w).trans_eq (norm_sub_rev _ _))

/-- Inserting the identity rows does not amplify perturbations of F. -/
theorem matrix_one :
    matrix F 1 = embedRows Sum.inl * Matrix.of F + (bottom m q)ᵀ := by
  ext x j
  cases x with
  | inl i => simp [Matrix.mul_apply,bottom,embedRows,ite_mul]
  | inr i => simp [Matrix.mul_apply,bottom,embedRows,eq_comm]

theorem matrix_perturb :
    ‖matrix F 1 - matrix G 1‖ ≤ ‖Matrix.of F - Matrix.of G‖ := by
  rw [matrix_one,matrix_one,add_sub_add_right_eq_sub,← Matrix.mul_sub]
  exact contract_left (embedRows_norm Sum.inl_injective) _

theorem matrix_one_norm : ‖matrix F 1‖ ≤ ‖Matrix.of F‖ + 1 := by
  rw [matrix_one]
  apply (norm_add_le _ _).trans
  rw [op_transpose]
  exact add_le_add (contract_left (embedRows_norm Sum.inl_injective) _) (bottom_norm m q)

end
end XYSort.NormalSolve
end

-- Solutions.InitialAccuracy
section
namespace XYSort.NormalSolve
open Matrix Finset Projection
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {m q B : ℕ} (F : Fin m → Fin q → ℝ) (a : ℕ)
/-- Rounding F uses at most one eighth of the projection-error budget. -/
theorem roundedInput_error (hq : q ≤ m) :
    ‖projection (roundedInput F a) 1 - projection F 1‖ ≤ tol a / 8 := by
  have h := roundMatrix_error (inputBits m a) (Matrix.of F)
    (show Fintype.card (Fin m) ≤ m by simp)
    (show Fintype.card (Fin q) ≤ m by simpa)
  have bound : (m:ℝ) ≤ 2^Nat.clog 2 m := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) m
  apply (projection_lipschitz _ _ _ _).trans
  apply (mul_le_mul_of_nonneg_left ((matrix_perturb _ _).trans h) (by norm_num : (0:ℝ) ≤ 2)).trans
  apply (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right bound (by positivity))
    (by norm_num : (0:ℝ) ≤ 2)).trans
  unfold tol inputBits
  rw [pow_add,pow_add]
  exact le_of_eq (by field_simp; ring)

theorem initialMatrix_norm (hq : q ≤ m) {R : ℝ} (hR : 2 ≤ R)
    (hm : (m:ℝ) ≤ R) (hf : ∀ i j, |F i j| ≤ R) : ‖initialMatrix F a‖ ≤ R^3 := by
  have cap (i : Fin m) (j : Fin q) : |roundedInput F a i j| ≤ R + 1 := by
    have hr : |roundedInput F a i j - F i j| ≤ 1 :=
      (roundDyadic_error _ _).trans (div_le_self zero_le_one (one_le_pow₀ (by norm_num)))
    have tri := abs_add_le (roundedInput F a i j - F i j) (F i j)
    rw [sub_add_cancel] at tri
    linarith only [tri,hr,hf i j]
  have h := opNorm_le_of_entries (Matrix.of (roundedInput F a))
    (show Fintype.card (Fin m) ≤ m by simp) (show Fintype.card (Fin q) ≤ m by simpa)
    (show 0 ≤ R+1 by linarith) cap
  calc
    _ ≤ _ := matrix_one_norm (roundedInput F a)
    _ ≤ R * (R+1) + 1 := add_le_add (h.trans (mul_le_mul_of_nonneg_right hm (by linarith))) le_rfl
    _ ≤ _ := by
      have hr : 0 ≤ R := by linarith
      nlinarith only [mul_nonneg (sub_nonneg.mpr hR)
        (show 0 ≤ R^2+R+1 by positivity)]

/-- Norm bounds and positive definiteness needed by the inverse routine. -/
theorem initialGram_bounds (hq : q ≤ m) {R : ℝ} (hR : 2 ≤ R)
    (hm : (m:ℝ) ≤ R) (hf : ∀ i j, |F i j| ≤ R) :
    (initialGram F a).PosDef ∧ ‖initialGram F a‖ ≤ R^6 ∧ ‖(initialGram F a)⁻¹‖ ≤ 1 := by
  refine ⟨gram_pos _ (matrix_injective _ _),?_,inverse_gram_norm _ _⟩
  have h := initialMatrix_norm F a hq hR hm hf
  rw [initialGram,← conjTranspose_eq_transpose_of_trivial,l2_opNorm_conjTranspose_mul_self]
  exact (mul_self_le_mul_self (norm_nonneg _) h).trans_eq (by ring)

theorem approximate_gram_inverse (hq : q ≤ m) (hR : 2 ≤ (2:ℝ)^B)
    (hm : (m:ℝ) ≤ 2^B) (hf : ∀ i j, |F i j| ≤ (2:ℝ)^B)
    (U : Matrix (Fin q) (Fin q) ℝ) (hu : ‖U - (initialGram F a)⁻¹‖ ≤ tol (a+6*B+4)) :
    ‖initialMatrix F a * U * (initialMatrix F a)ᵀ - projection (roundedInput F a) 1‖ ≤
      tol a / 16 := by
  let M := initialMatrix F a
  have h : ‖M‖ ≤ ((2:ℝ)^B)^3 := initialMatrix_norm F a hq hR hm hf
  change ‖M * U * Mᵀ - M * (initialGram F a)⁻¹ * Mᵀ‖ ≤ _
  rw [← Matrix.sub_mul,← Matrix.mul_sub]
  apply (l2_opNorm_mul _ _).trans
  rw [op_transpose]
  apply (mul_le_mul ((l2_opNorm_mul _ _).trans
    (mul_le_mul h hu (norm_nonneg _) (by positivity))) h (norm_nonneg _) (by
      have := tol_pos (a+6*B+4)
      positivity)).trans
  unfold tol
  rw [pow_add,pow_add,Nat.mul_comm 6 B,pow_mul]
  exact le_of_eq (by field_simp; ring)

/-- The first projection has a bits of accuracy after all three stages
of input rounding, approximate inversion, and final symmetric rounding. -/
theorem initial_accuracy (hq : q ≤ m) (hR : 2 ≤ (2:ℝ)^B)
    (hm : (m:ℝ) ≤ 2^B) (hf : ∀ i j, |F i j| ≤ (2:ℝ)^B)
    (U : Matrix (Fin q) (Fin q) ℝ) (hs : Uᵀ = U)
    (hu : ‖U - (initialGram F a)⁻¹‖ ≤ tol (a+6*B+4)) :
    (initialProjection F a U)ᵀ = initialProjection F a U ∧
    ‖initialProjection F a U - projection F 1‖ ≤ tol a := by
  let E := Fin m ⊕ Fin q
  let M := initialMatrix F a
  let X := M * U * Mᵀ
  let Q := projection (roundedInput F a) 1
  have sym : Xᵀ = X := by
    rw [show X = M * U * Mᵀ from rfl,transpose_mul,transpose_mul,transpose_transpose,
      hs,Matrix.mul_assoc]
  have card : Fintype.card E ≤ 2*m := by
    simp only [E,Fintype.card_sum,Fintype.card_fin]
    omega
  obtain ⟨hsym,rnd⟩ := round_projection a m X sym card
  refine ⟨hsym,?_⟩
  have tr (L N O : Matrix E E ℝ) : ‖L - O‖ ≤ ‖L - N‖ + ‖N - O‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (L-N) (N-O)
  have h₁ : ‖initialProjection F a U - X‖ ≤ tol a / 4 := rnd
  have h₂ : ‖X - Q‖ ≤ tol a / 16 := approximate_gram_inverse F a hq hR hm hf U hu
  have h₃ : ‖Q - projection F 1‖ ≤ tol a / 8 := roundedInput_error F a hq
  apply (tr _ X _).trans
  apply (add_le_add h₁ ((tr _ Q _).trans (add_le_add h₂ h₃))).trans
  linarith only [tol_pos a]

end
end XYSort.NormalSolve
end

-- Solutions.ProjectionTrial
section
namespace XYSort.NormalSolve
open Projection TrialParams Matrix Finset
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {m q n B : ℕ} {H : ℝ}
def GramAccurate (ginv : GramInverse q) : Prop :=
  ∀ (i : ℕ) (X : Matrix (Fin q) (Fin q) ℝ), X.PosDef → ‖X‖ ≤ (2:ℝ)^i → ‖X⁻¹‖ ≤ (2:ℝ)^i →
    (ginv i X)ᵀ = ginv i X ∧ ‖ginv i X - X⁻¹‖ ≤ tol i

def Success (F : Fin m → Fin q → ℝ) (B : ℕ) (H : ℝ) (y : Fin q → ℤ) : Prop :=
  (∀ j, |(y j:ℝ)| ≤ ((2:ℝ)^B)^11+1) ∧
  ((univ.filter (fun i => (∑ j, F i j * (y j : ℝ)) < 1)).card : ℝ) ≤ m / (2*H)

variable (F : Fin m → Fin q → ℝ)
    {ginv : GramInverse q} {inv : Inverter m q}
theorem first_error (ga : GramAccurate ginv) (hq : q ≤ m) (hR : 2 ≤ (2:ℝ)^B)
    (hn : (m:ℝ) ≤ 2^B) (hf : ∀ i j, |F i j| ≤ (2:ℝ)^B) (a : ℕ) :
    ‖first ginv F B a - projection F 1‖ ≤ tol a := by
  obtain ⟨pd,norm,inorm⟩ := initialGram_bounds F a hq hR hn hf
  have size : ((2:ℝ)^B)^6 ≤ (2:ℝ)^(a+6*B+4) := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  obtain ⟨sym,acc⟩ := ga (a+6*B+4) _ pd (norm.trans size) (inorm.trans (one_le_pow₀ (by norm_num)))
  exact (initial_accuracy F a hq hR hn hf _ sym acc).2

theorem steps_spec (ia : Inverts inv) (hm : 0 < m) (hq : q ≤ m)
    (hH : 1 ≤ H) (bd : Bounds m q B H) {a : ℕ} (ha : 0 < a)
    (hbits : (2*(m:ℝ)+1)*(1000*H) ≤ 2^a) {p : AugMatrix m q}
    (start : ‖p - projection F 1‖ ≤ tol (bits a (padded (trialLength m B H)))) :
    let T := trialLength m B H
    Trace (engineModel F hm hq hH bd.eta_pos bd.step hbits ia)
      (padded T) (none,1) (runSteps inv a T H p) ∧
    ‖last inv a T B H p - projection F (runSteps inv a T H p).2‖ ≤ tol (a+10*B) := by
  let M := engineModel F hm hq hH bd.eta_pos bd.step hbits ia
  let T := trialLength m B H
  have pos : Positive (1 : Vec m) := fun _ => zero_lt_one
  obtain ⟨bound,trace⟩ := execute_ok M (Nat.clog 2 T) none p 1 pos start
  rw [one_mul] at trace
  have prec := final_budget a (bd.pos.trans_le (padded_bounds bd.pos).1)
    (bd.bits.trans (padded_bounds bd.pos).1)
  have endErr := M.advance_ok pos bound (show 0 < a+10*B by omega) (start.trans (tol_anti prec))
  rw [one_mul] at endErr
  exact ⟨trace,endErr⟩

theorem trial_succeeds (ga : GramAccurate ginv) (ia : Inverts inv)
    (hn : 32 ≤ n) (hm : 0 < m) (hq : q ≤ m) (hmn : m ≤ n)
    (hB : ell n ≤ B) (hH : 1 ≤ H) (hHn : H ≤ n)
    (hf : ∀ i j, |F i j| ≤ (2:ℝ)^B) (v : Fin q → ℝ)
    (hv : ∀ j, |v j| ≤ (2:ℝ)^B) (feas : ∀ i, 1 ≤ ∑ j, F i j * v j) :
    ∃ y, trial ginv inv F n B H = some y := by
  let a := 30*ell n
  let T := trialLength m B H
  let R := (2:ℝ)^B
  have bd := bounds hn hm hq hmn hB hH hHn
  have hpow : 2*n ≤ 2^B :=
    (Nat.le_pow_clog (by decide) (2*n)).trans (Nat.pow_le_pow_right (by decide) hB)
  have hr : (m:ℝ) ≤ 2^B := by exact_mod_cast (show m ≤ 2^B by omega)
  have ha : 0 < a := Nat.mul_pos (by decide) ((show 0 < 2 by decide).trans_le (parameter_bounds (show 2 ≤ n by omega)).1)
  have hb := iteration_bits (by omega : 2 ≤ n) hmn hHn
  have start := first_error F ga hq bd.hR hr hf (bits a (padded T))
  obtain ⟨tr,_⟩ := steps_spec F ia hm hq hH bd ha hb start
  have time : 6 * Real.log R * (32 * H) < (padded T : ℝ) * eta m :=
    bd.time.trans_le (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (padded_bounds bd.pos).1) bd.eta_pos.le)
  have data : TrialData F (padded T) a H (eta m) R :=
    ⟨hm,hq,hH,bd.eta_pos,bd.hR,bd.step,bd.size,bd.budget,time,hb,
      v,_,fun i => rfl,feas,hv,initial_bound F v R bd.size hf hv⟩
  let p := first ginv F B (bits a (padded T))
  let r := runSteps inv a T H p
  obtain ⟨_,cap,_,st,_,_⟩ := trace_stop (s:=r.1) (u:=r.2) ia data tr
  have hs : r.1.isSome := by rw [st]; rfl
  unfold trial
  dsimp only
  rw [if_pos hf]
  unfold attempt
  dsimp only
  rw [if_pos (show r.1.isSome ∧ ∀ i, r.2 i ≤ R^6 from ⟨hs,cap⟩)]
  exact ⟨_,rfl⟩

end
end XYSort.NormalSolve
end

-- Solutions.TraceCertificate
section
namespace XYSort.NormalSolve
open Projection
open scoped Matrix.Norms.L2Operator
theorem trace_certificate {m q a : ℕ} {H η : ℝ} {inv : Inverter m q}
    (F : Fin m → Fin q → ℝ) (hm : 0 < m) (hq : q ≤ m) (hH : 1 ≤ H) (hη : 0 < η)
    (hstep : 64 * η^2 * m ≤ 1) (hbits : (2*(m:ℝ)+1)*(1000*H) ≤ 2^a)
    (acc : Inverts inv) (T : ℕ) {s : Option (AugMatrix m q)} {u : Vec m}
    (trace : Trace (engineModel F hm hq hH hη hstep hbits acc) T (none,1) (s,u)) :
    Positive u ∧ (∀ Z, s = some Z → Stop H a Z ∧ ‖Z - projection F u‖ ≤ tol a) := by
  obtain ⟨f,h0,hT,leg⟩ := trace
  have good (t : ℕ) (ht : t ≤ T) :
      Positive (f t).2 ∧ (∀ Z, (f t).1 = some Z →
        Stop H a Z ∧ ‖Z - projection F (f t).2‖ ≤ tol a) := by
    induction t with
    | zero => simp [h0,Positive]
    | succ t ih =>
      obtain ⟨hw,p,close,hd,next⟩ := leg t ht
      rw [next]
      refine ⟨hw.mul hd.positive,?_⟩
      change ∀ Z, (decideStep a H η (f t).1 p).1 = some Z →
        Stop H a Z ∧ ‖Z - projection F ((f t).2 * (decideStep a H η (f t).1 p).2)‖ ≤ tol a
      cases hs : (f t).1 with
      | some y =>
        simp only [decideStep,mul_one,Option.some.injEq]
        intro Z hz
        subst Z
        exact (ih (by omega)).2 y hs
      | none =>
        by_cases hp : Stop H a p
        · simp only [decideStep,if_pos hp,mul_one,Option.some.injEq]
          intro Z hz
          subst Z
          exact ⟨hp,close⟩
        · simp [decideStep,hp]
  have h := good T le_rfl
  rw [hT] at h
  exact h

end XYSort.NormalSolve
end

-- Solutions.SchurExact
section
namespace XYSort.Schur
open Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
def X (A : Matrix ι ι ℝ) (C : Matrix ι κ ℝ) (J : Matrix κ κ ℝ) :=
  fromBlocks A C Cᵀ J

variable {A U : Matrix ι ι ℝ} {C : Matrix ι κ ℝ} {J V : Matrix κ κ ℝ}
omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem pos_A (h : (X A C J).PosDef) : A.PosDef :=
  h.submatrix (Sum.inl_injective (β := κ))

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem pos_J (h : (X A C J).PosDef) : J.PosDef :=
  h.submatrix (Sum.inr_injective (α := ι))

theorem L_unit (U : Matrix ι ι ℝ) (C : Matrix ι κ ℝ) : IsUnit (L U C) := by
  let W : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ := fromBlocks 1 (U*C) 0 1
  have hw : W * L U C = 1 := by simp [W,L,fromBlocks_multiply]
  have hw' : L U C * W = 1 := by simp [W,L,fromBlocks_multiply]
  exact ⟨⟨_,W,hw',hw⟩,rfl⟩

theorem eliminate (h : (X A C J).PosDef) :
    X A C J * L A⁻¹ C = fromBlocks A 0 Cᵀ (Y C J A⁻¹) := by
  have hA := mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (pos_A h).isUnit)
  simp [X,L,fromBlocks_multiply,Y,← Matrix.mul_assoc,hA,sub_eq_neg_add]

theorem diagonalize (h : (X A C J).PosDef) :
    (L A⁻¹ C)ᵀ * X A C J * L A⁻¹ C = middle A (Y C J A⁻¹) := by
  have hA := nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp (pos_A h).isUnit)
  have ht : A⁻¹ᵀ = A⁻¹ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using (pos_A h).inv.isHermitian.eq
  rw [Matrix.mul_assoc,eliminate h]
  simp [middle,L,fromBlocks_multiply,fromBlocks_transpose,ht,Matrix.mul_assoc,hA]

theorem pos_Y (h : (X A C J).PosDef) : (Y C J A⁻¹).PosDef := by
  have hp := h.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit (L_unit A⁻¹ C))
  rw [conjTranspose_eq_transpose_of_trivial,diagonalize h] at hp
  exact hp.submatrix (Sum.inr_injective (α := ι))

/-- The displayed block inverse of Claim A.1. -/
theorem inverse_formula (h : (X A C J).PosDef) :
    (X A C J)⁻¹ = combine C A⁻¹ (Y C J A⁻¹)⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [combine,← Matrix.mul_assoc,← Matrix.mul_assoc,eliminate h]
  have hA := mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (pos_A h).isUnit)
  have hV := mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (pos_Y h).isUnit)
  have ht : A⁻¹ᵀ = A⁻¹ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using (pos_A h).inv.isHermitian.eq
  simp [middle,L,fromBlocks_multiply,fromBlocks_transpose,hA,hV,ht]

/-- The lower-right panel is the inverse Schur complement. -/
theorem inverse_22 (h : (X A C J).PosDef) :
    (X A C J)⁻¹.submatrix Sum.inr Sum.inr = (Y C J A⁻¹)⁻¹ := by
  rw [inverse_formula h]
  ext i j
  simp [combine,L,middle,fromBlocks_multiply,fromBlocks_transpose]

end
end XYSort.Schur
end

-- Solutions.SchurBounds
section
namespace XYSort.Schur
open Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
noncomputable section
variable {ι κ τ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype τ] [DecidableEq τ]
private theorem norm_one_le : ‖(1 : Matrix ι ι ℝ)‖ ≤ 1 := by
  have h : ‖diagonal (fun _ : ι => (1:ℝ))‖ ≤ 1 := by
    rw [l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    exact norm_one.le
  simpa using h

private theorem col_embed_norm (e : κ → ι) (he : Function.Injective e) :
    ‖(1 : Matrix ι ι ℝ).submatrix id e‖ ≤ 1 := by
  let Z := (1 : Matrix ι ι ℝ).submatrix id e
  have gram : Zᴴ * Z = 1 := by
    rw [conjTranspose_eq_transpose_of_trivial]
    unfold Z
    rw [transpose_submatrix,transpose_one,← submatrix_mul _ _ _ _ _ Function.bijective_id,
        Matrix.one_mul,submatrix_one _ he]
  have hh := l2_opNorm_conjTranspose_mul_self Z
  rw [gram] at hh
  change ‖Z‖ ≤ 1
  nlinarith [norm_one_le (ι := κ),sq_nonneg (‖Z‖-1)]

/-- Restricting the domain and codomain to coordinate subsets does not
increase the Euclidean operator norm, including for rectangular blocks. -/
theorem norm_submatrix_le (M : Matrix ι ι ℝ) {e : κ → ι} {f : τ → ι}
    (he : Function.Injective e) (hf : Function.Injective f) :
    ‖M.submatrix e f‖ ≤ ‖M‖ := by
  let R := (1 : Matrix ι ι ℝ).submatrix id e
  let S := (1 : Matrix ι ι ℝ).submatrix id f
  have eq : Rᴴ * M * S = M.submatrix e f := by
    rw [conjTranspose_eq_transpose_of_trivial]
    unfold R S
    rw [transpose_submatrix,transpose_one]
    have el : (1 : Matrix ι ι ℝ).submatrix e id * M = M.submatrix e id := by
      simpa using (submatrix_mul (1 : Matrix ι ι ℝ) M e id id Function.bijective_id).symm
    rw [el,← submatrix_mul _ _ _ _ _ Function.bijective_id,Matrix.mul_one]
  have hr : ‖Rᴴ‖ ≤ 1 := (l2_opNorm_conjTranspose _).le.trans (col_embed_norm e he)
  have hs : ‖S‖ ≤ 1 := col_embed_norm f hf
  rw [← eq]
  exact (l2_opNorm_mul _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hs).trans
    ((l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hr)))

local notation "op₂" => Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι)
private theorem inner_nonneg {A : Matrix ι ι ℝ} (ha : A.PosSemidef)
    (x : EuclideanSpace ℝ ι) : 0 ≤ ⟪op₂ A x, x⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct,ofLp_toEuclideanCLM,star_trivial]
  simpa only [star_trivial] using ha.dotProduct_mulVec_nonneg x.ofLp

private theorem inner_symm {A : Matrix ι ι ℝ} (ha : A.PosSemidef)
    (x y : EuclideanSpace ℝ ι) : ⟪op₂ A y, x⟫ = ⟪op₂ A x, y⟫ := by
  have ht : Aᵀ = A := by simpa only [conjTranspose_eq_transpose_of_trivial] using ha.isHermitian.eq
  rw [EuclideanSpace.inner_eq_star_dotProduct,EuclideanSpace.inner_eq_star_dotProduct,
    ofLp_toEuclideanCLM,ofLp_toEuclideanCLM,star_trivial,star_trivial,
    dotProduct_mulVec,← mulVec_transpose,ht,dotProduct_comm]

/-- Norm monotonicity in the positive semidefinite order. The real
polarization inequality follows by testing positivity at x-y. -/
theorem norm_le_of_psd {A B : Matrix ι ι ℝ} (ha : A.PosSemidef)
    (hab : (B-A).PosSemidef) : ‖A‖ ≤ ‖B‖ := by
  have bound (x : EuclideanSpace ℝ ι) (hx : ‖x‖ = 1) :
      ⟪op₂ A x,x⟫ ≤ ‖B‖ := by
    have h := inner_nonneg hab x
    rw [map_sub,_root_.sub_apply,inner_sub_left,sub_nonneg] at h
    refine h.trans ((le_abs_self _).trans ?_)
    have hu := (op₂ B).le_opNorm x
    rw [l2_opNorm_toEuclideanCLM,hx,mul_one] at hu
    exact (norm_inner_le_norm (𝕜 := ℝ) _ _).trans (by rwa [hx,mul_one])
  rw [← l2_opNorm_toEuclideanCLM A]
  apply ContinuousLinearMap.opNorm_le_of_re_inner_le (norm_nonneg _)
  intro x y hx hy
  change ⟪op₂ A x,y⟫ ≤ ‖B‖
  have h := inner_nonneg ha (x-y)
  rw [map_sub,inner_sub_left,inner_sub_right,inner_sub_right,inner_symm ha x y] at h
  linarith only [h,bound x hx,bound y hy]

variable {A : Matrix ι ι ℝ} {C : Matrix ι κ ℝ} {J : Matrix κ κ ℝ} {Λ : ℝ}
/-- The Schur complement is bounded above by the trailing principal block. -/
theorem norm_Y (h : (X A C J).PosDef) :
    ‖Y C J A⁻¹‖ ≤ ‖X A C J‖ := by
  have hj := norm_submatrix_le (X A C J) (Sum.inr_injective (α := ι)) (Sum.inr_injective (α := ι))
  rw [show (X A C J).submatrix Sum.inr Sum.inr = J by rfl] at hj
  refine (norm_le_of_psd (pos_Y h).posSemidef ?_).trans hj
  rw [Y,sub_sub_cancel]
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (pos_A h).inv.posSemidef.conjTranspose_mul_mul_same C

/-- The extra term in the top-left block of the inverse is positive semidefinite. -/
theorem inverse_11 (h : (X A C J).PosDef) :
    (X A C J)⁻¹.submatrix Sum.inl Sum.inl =
      A⁻¹ + (A⁻¹*C) * (Y C J A⁻¹)⁻¹ * (A⁻¹*C)ᵀ := by
  rw [inverse_formula h]
  ext i j
  simp [combine,L,middle,fromBlocks_multiply,fromBlocks_transpose]

/-- The inverse of the leading block is bounded above by the leading
block of the inverse. -/
theorem norm_A_inv (h : (X A C J).PosDef) :
    ‖A⁻¹‖ ≤ ‖(X A C J)⁻¹‖ := by
  have ha := norm_submatrix_le (X A C J)⁻¹
    (Sum.inl_injective (β := κ)) (Sum.inl_injective (β := κ))
  refine (norm_le_of_psd (pos_A h).inv.posSemidef ?_).trans ha
  rw [inverse_11 h,add_sub_cancel_left]
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (pos_Y h).inv.posSemidef.mul_mul_conjTranspose_same (A⁻¹*C)

theorem norm_Y_inv (h : (X A C J).PosDef) :
    ‖(Y C J A⁻¹)⁻¹‖ ≤ ‖(X A C J)⁻¹‖ := by
  rw [← inverse_22 h]
  exact norm_submatrix_le _ Sum.inr_injective Sum.inr_injective

/-- Exact inheritance of the spectral bounds in Claim A.1 for both
recursive inputs, and a bound for the coupling block. -/
theorem recursive_bounds (h : (X A C J).PosDef)
    (hx : ‖X A C J‖ ≤ Λ) (hi : ‖(X A C J)⁻¹‖ ≤ Λ) :
    A.PosDef ∧ (Y C J A⁻¹).PosDef ∧
    ‖A‖ ≤ Λ ∧ ‖A⁻¹‖ ≤ Λ ∧ ‖Y C J A⁻¹‖ ≤ Λ ∧ ‖(Y C J A⁻¹)⁻¹‖ ≤ Λ ∧ ‖C‖ ≤ Λ := by
  have ha := norm_submatrix_le (X A C J) (Sum.inl_injective (β := κ)) (Sum.inl_injective (β := κ))
  rw [show (X A C J).submatrix Sum.inl Sum.inl = A by rfl] at ha
  have hc := norm_submatrix_le (X A C J) (Sum.inl_injective (β := κ)) (Sum.inr_injective (α := ι))
  rw [show (X A C J).submatrix Sum.inl Sum.inr = C by rfl] at hc
  exact ⟨pos_A h,pos_Y h,ha.trans hx,(norm_A_inv h).trans hi,
    (norm_Y h).trans hx,(norm_Y_inv h).trans hi,hc.trans hx⟩

end
end XYSort.Schur
end

-- Solutions.SchurFactors
section
namespace XYSort.Schur
open Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {U U' : Matrix ι ι ℝ} {C : Matrix ι κ ℝ} {V V' : Matrix κ κ ℝ}
variable {Λ r e₁ e₂ γ : ℝ}
private def euc {α : Type} (v : α → ℝ) : EuclideanSpace ℝ α := WithLp.toLp 2 v

omit [DecidableEq ι] [DecidableEq κ] in
private lemma split_norm (x : ι ⊕ κ → ℝ) :
    ‖euc x‖ ^ 2 = ‖euc (x ∘ Sum.inl)‖ ^ 2 + ‖euc (x ∘ Sum.inr)‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fintype.sum_sum_type]
  rfl

omit [DecidableEq ι] in
private lemma block_apply_le (h : ‖C‖ ≤ r) (x : κ → ℝ) :
    ‖euc (C *ᵥ x)‖ ^ 2 ≤ r ^ 2 * ‖euc x‖ ^ 2 := by
  have hr := (norm_nonneg _).trans h
  rw [← mul_pow]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hr (norm_nonneg _))).mpr
  exact (l2_opNorm_mulVec C (euc x)).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

private lemma blocks_norm_le {A : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (hr : 0 ≤ r)
    (h : ∀ x, ‖euc (A *ᵥ x)‖ ^ 2 ≤ r ^ 2 * ‖euc x‖ ^ 2) :
    ‖A‖ ≤ r := by
  rw [← l2_opNorm_toEuclideanCLM]
  apply ContinuousLinearMap.opNorm_le_bound _ hr
  intro x
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hr (norm_nonneg _))).mp
  rw [mul_pow]
  exact h x.ofLp

theorem norm_middle_le (hU : ‖U‖ ≤ r) (hV : ‖V‖ ≤ r) :
    ‖middle U V‖ ≤ r := by
  apply blocks_norm_le ((norm_nonneg U).trans hU)
  intro x
  rw [middle, fromBlocks_mulVec, zero_mulVec, zero_mulVec, add_zero, zero_add,
    split_norm, split_norm x, mul_add]
  exact add_le_add (block_apply_le hU _) (block_apply_le hV _)

private lemma norm_upper_le (C : Matrix ι κ ℝ) :
    ‖fromBlocks (0 : Matrix ι ι ℝ) C 0 (0 : Matrix κ κ ℝ)‖ ≤ ‖C‖ := by
  apply blocks_norm_le (norm_nonneg _)
  intro x
  rw [fromBlocks_mulVec, zero_mulVec, zero_mulVec, zero_mulVec, zero_add, zero_add,
    split_norm, split_norm x, mul_add]
  have h : euc (0 : κ → ℝ) = 0 := WithLp.toLp_zero 2
  change ‖euc (C *ᵥ (x ∘ Sum.inr))‖ ^ 2 + ‖euc (0 : κ → ℝ)‖ ^ 2 ≤ _
  rw [h, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero]
  exact (block_apply_le (le_refl ‖C‖) _).trans (le_add_of_nonneg_left (by positivity))

theorem norm_middle_sub_le (hU : ‖U' - U‖ ≤ e₁) (hV : ‖V' - V‖ ≤ e₂) :
    ‖middle U' V' - middle U V‖ ≤ e₁ + e₂ := by
  have eq : middle U' V' - middle U V = middle (U' - U) (V' - V) := by
    simp only [middle,sub_eq_add_neg,fromBlocks_neg,fromBlocks_add,neg_zero,add_zero]
  rw [eq]
  exact norm_middle_le (hU.trans (le_add_of_nonneg_right ((norm_nonneg _).trans hV)))
    (hV.trans (le_add_of_nonneg_left ((norm_nonneg _).trans hU)))

private lemma identity_le : ‖(1 : Matrix ι ι ℝ)‖ ≤ 1 := by
  have eq := l2_opNorm_conjTranspose_mul_self (1 : Matrix ι ι ℝ)
  rw [conjTranspose_one, Matrix.one_mul] at eq
  nlinarith [sq_nonneg (‖(1 : Matrix ι ι ℝ)‖ - 1)]

theorem norm_L_le (hΛ : 1 ≤ Λ) (hU : ‖U‖ ≤ 2 * Λ) (hC : ‖C‖ ≤ Λ) :
    ‖L U C‖ ≤ 3 * Λ ^ 2 := by
  have eq : L U C =
      (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) +
        fromBlocks (0 : Matrix ι ι ℝ) (-(U*C)) 0 (0 : Matrix κ κ ℝ) := by
    rw [← fromBlocks_one, fromBlocks_add]
    simp [L]
  rw [eq]
  apply (norm_add_le _ _).trans
  have h : ‖U*C‖ ≤ 2 * Λ * Λ :=
    (l2_opNorm_mul U C).trans (mul_le_mul hU hC (norm_nonneg _) ((norm_nonneg _).trans hU))
  have h' := norm_upper_le (-(U*C))
  rw [norm_neg] at h'
  exact (add_le_add identity_le (h'.trans h)).trans (by nlinarith)

theorem norm_L_sub_le (hU : ‖U' - U‖ ≤ e₁) (hC : ‖C‖ ≤ Λ) :
    ‖L U' C - L U C‖ ≤ Λ * e₁ := by
  have eq : L U' C - L U C =
      fromBlocks (0 : Matrix ι ι ℝ) (-((U' - U) * C)) 0 (0 : Matrix κ κ ℝ) := by
    rw [Matrix.sub_mul]
    simp [L,sub_eq_add_neg,fromBlocks_neg,fromBlocks_add,add_comm]
  rw [eq, mul_comm Λ]
  apply (norm_upper_le _).trans
  rw [norm_neg]
  exact (l2_opNorm_mul _ _).trans
    (mul_le_mul hU hC (norm_nonneg _) ((norm_nonneg _).trans hU))

private lemma transposed_norm (U : Matrix ι ι ℝ) : ‖Uᵀ‖ = ‖U‖ := by
  rw [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]

private lemma mul_norm {A B : Matrix ι ι ℝ} {a b : ℝ} (ha : ‖A‖ ≤ a) (hb : ‖B‖ ≤ b) :
    ‖A * B‖ ≤ a * b :=
  (norm_mul_le _ _).trans (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))

private lemma change_factors {A B A' B' : Matrix ι ι ℝ} {a b u v : ℝ}
    (hA : ‖A‖ ≤ a) (hA' : ‖A'‖ ≤ a) (hB : ‖B‖ ≤ b) (hB' : ‖B'‖ ≤ b)
    (dA : ‖A' - A‖ ≤ u) (dB : ‖B' - B‖ ≤ v) :
    ‖A' * B' * A'ᵀ - A * B * Aᵀ‖ ≤ u*b*a + a*v*a + a*b*u := by
  have step : A' * B' * A'ᵀ - A * B * Aᵀ =
      ((A' - A) * B' * A'ᵀ + A * (B' - B) * A'ᵀ) + A * B * (A'ᵀ - Aᵀ) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub]
    abel
  have tA' : ‖A'ᵀ‖ ≤ a := (transposed_norm _).trans_le hA'
  have tΔ : ‖A'ᵀ - Aᵀ‖ ≤ u := by rw [← transpose_sub, transposed_norm]; exact dA
  rw [step]
  refine (norm_add_le _ _).trans (add_le_add ?_ (mul_norm (mul_norm hA hB) tΔ))
  exact (norm_add_le _ _).trans
    (add_le_add (mul_norm (mul_norm dA hB') tA') (mul_norm (mul_norm hA dB) tA'))

/-- Error before the last rounding, allowing the second inverse to inherit
the perturbation of its input Schur complement. -/
theorem combine_error (hΛ : 1 ≤ Λ) (hU : ‖U‖ ≤ Λ) (hV : ‖V‖ ≤ Λ) (hC : ‖C‖ ≤ Λ)
    (h₁ : ‖U' - U‖ ≤ e₁) (h₂ : ‖V' - V‖ ≤ e₂ + Λ^2 * (Λ^2 * e₁ + γ))
    (s₁ : e₁ ≤ Λ) (s₂ : e₂ + Λ^2 * (Λ^2 * e₁ + γ) ≤ Λ) :
    ‖combine C U' V' - combine C U V‖ ≤
      12 * Λ^4 * e₁ + 9 * Λ^4 * (e₁ + e₂ + Λ^2 * (Λ^2 * e₁ + γ)) := by
  have u : ‖U‖ ≤ 2 * Λ := by linarith
  have v : ‖V‖ ≤ 2 * Λ := by linarith
  have u' : ‖U'‖ ≤ 2 * Λ := by
    linarith only [norm_le_norm_sub_add U' U, hU, h₁, s₁]
  have v' : ‖V'‖ ≤ 2 * Λ := by
    linarith only [norm_le_norm_sub_add V' V, hV, h₂, s₂]
  exact (change_factors (norm_L_le hΛ u hC) (norm_L_le hΛ u' hC)
    (norm_middle_le u v) (norm_middle_le u' v') (norm_L_sub_le h₁ hC)
    (norm_middle_sub_le h₁ h₂)).trans (le_of_eq (by ring))

end
end XYSort.Schur
end

-- Solutions.SchurPerturb
section
namespace XYSort.Schur
open Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {C : Matrix ι κ ℝ} {U U' : Matrix ι ι ℝ}
    {J Z W V' : Matrix κ κ ℝ} {s Λ e₁ e₂ γ : ℝ}
local notation "T" => Matrix.toEuclideanCLM (𝕜 := ℝ) (n := κ)
/-- The first inversion contributes two factors of the off-diagonal block.
Rounding the second input adds γ. -/
theorem input_error (hC : ‖C‖ ≤ Λ) (hU : ‖U' - U‖ ≤ e₁)
    (hr : ‖W - Y C J U'‖ ≤ γ) : ‖W - Y C J U‖ ≤ Λ^2*e₁ + γ := by
  have hCt : ‖Cᵀ‖ ≤ Λ := by
    rw [← conjTranspose_eq_transpose_of_trivial,l2_opNorm_conjTranspose]
    exact hC
  have hl := (norm_nonneg _).trans hC
  have hu := (norm_nonneg _).trans hU
  have diff : Y C J U' - Y C J U = Cᵀ * (U-U') * C := by
    unfold Y
    rw [Matrix.mul_sub,Matrix.sub_mul,sub_sub_sub_cancel_left]
  have hdiff : ‖Y C J U' - Y C J U‖ ≤ Λ^2*e₁ := by
    rw [diff]
    have h₁ : ‖Cᵀ * (U-U')‖ ≤ Λ*e₁ := (l2_opNorm_mul _ _).trans
      (mul_le_mul hCt ((norm_sub_rev _ _).le.trans hU) (norm_nonneg _) hl)
    exact (l2_opNorm_mul _ _).trans ((mul_le_mul h₁ hC (norm_nonneg _) (mul_nonneg hl hu)).trans_eq
      (by ring))
  rw [← sub_add_sub_cancel W (Y C J U') (Y C J U),add_comm (Λ^2*e₁)]
  exact (norm_add_le _ _).trans (add_le_add hr hdiff)

/-- Specialize the input estimate to b-bit entrywise dyadic rounding.
Using the same rounding rule on both halves preserves symmetry. -/
theorem rounded_input (b : ℕ) {k : ℕ} (hk : Fintype.card κ ≤ k)
    (hJ : Jᵀ = J) (hsym : U'ᵀ = U') (hC : ‖C‖ ≤ Λ) (hU : ‖U' - U‖ ≤ e₁) :
    let W := Projection.roundMatrix b (Y C J U')
    Wᵀ = W ∧ ‖W - Y C J U‖ ≤ Λ^2*e₁ + (k:ℝ)/2^b := by
  have h : (Y C J U')ᵀ = Y C J U' := by
    rw [Y,transpose_sub,hJ,transpose_mul,transpose_mul,hsym,transpose_transpose,Matrix.mul_assoc]
  exact ⟨Projection.roundMatrix_symm b h,
    input_error hC hU (Projection.roundMatrix_error b _ hk hk)⟩

private theorem quadratic_upper (hz : ‖Z‖ ≤ s) (x : EuclideanSpace ℝ κ) :
    ⟪x, T Z x⟫ ≤ s * ‖x‖^2 := by
  have h := (T Z).le_opNorm x
  rw [l2_opNorm_toEuclideanCLM] at h
  have le := h.trans (mul_le_mul_of_nonneg_right hz (norm_nonneg _))
  exact (real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_left le (norm_nonneg x)).trans_eq (by ring))

/-- Test positivity on s x − Z⁻¹x to deduce a lower bound on the quadratic
form directly from the inverse norm. -/
theorem quadratic_lower (hs : 0 < s) (hZ : Z.PosDef) (hi : ‖Z⁻¹‖ ≤ s)
    (x : EuclideanSpace ℝ κ) : ‖x‖^2 ≤ s * ⟪x, T Z x⟫ := by
  let y := T Z⁻¹ x
  have hzy : T Z y = x := by
    unfold y
    rw [← mul_apply_eq_comp,← map_mul,mul_nonsing_inv Z ((isUnit_iff_isUnit_det _).mp hZ.isUnit),
      map_one,one_apply_eq_self]
  have hmove : ⟪y, T Z x⟫ = ‖x‖^2 := by
    have h := ContinuousLinearMap.adjoint_inner_right (T Z) y x
    rwa [← ContinuousLinearMap.star_eq_adjoint,← map_star,star_eq_conjTranspose,
      hZ.isHermitian.eq,hzy,real_inner_self_eq_norm_sq] at h
  have hnonneg (z : EuclideanSpace ℝ κ) : 0 ≤ ⟪z, T Z z⟫ := by
    rw [inner_toEuclideanCLM]
    simpa only [star_trivial] using hZ.posSemidef.dotProduct_mulVec_nonneg z.ofLp
  have h := hnonneg (s • x - y)
  rw [map_sub,map_smul,hzy] at h
  simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    hmove,real_inner_self_eq_norm_sq] at h
  have he : ⟪y,x⟫ ≤ s*‖x‖^2 := (real_inner_comm x y).le.trans (quadratic_upper hi x)
  apply le_of_mul_le_mul_left _ hs
  linarith only [h,he]

private theorem pos_of_quadratic (hs : 0 < s) (hw : Wᵀ = W)
    (h : ∀ x : EuclideanSpace ℝ κ, ‖x‖^2 ≤ s * ⟪x,T W x⟫) :
    W.PosDef ∧ ‖W⁻¹‖ ≤ s := by
  have hW : W.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hw) ?_
    intro v hv
    let x := WithLp.toLp 2 v
    have hx : x ≠ 0 := mt (WithLp.toLp_eq_zero 2).mp hv
    have hpos := (sq_pos_of_pos (norm_pos_iff.mpr hx)).trans_le (h x)
    have he := pos_of_mul_pos_right hpos hs.le
    rw [inner_toEuclideanCLM] at he
    simpa only [star_trivial] using he
  refine ⟨hW,?_⟩
  rw [← l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ hs.le ?_
  intro x
  by_cases hz : T W⁻¹ x = 0
  · rw [hz,norm_zero]
    positivity
  have hq := h (T W⁻¹ x)
  rw [← mul_apply_eq_comp,← map_mul,mul_nonsing_inv W ((isUnit_iff_isUnit_det _).mp hW.isUnit),
    map_one,one_apply_eq_self] at hq
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hz)
  calc
    _ = ‖T W⁻¹ x‖^2 := (sq _).symm
    _ ≤ _ := hq
    _ ≤ s * (‖T W⁻¹ x‖ * ‖x‖) := mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) hs.le
    _ = _ := by ring

/-- The next level doubles the allowed norm and inverse norm. This amount
of slack preserves positive definiteness of the rounded Schur complement. -/
theorem perturb_bounds (hs : 1 ≤ s) (hl : 2*s ≤ Λ) (hZ : Z.PosDef)
    (hz : ‖Z‖ ≤ s) (hi : ‖Z⁻¹‖ ≤ s) (hw : Wᵀ = W) (he : ‖W-Z‖ ≤ 1/(2*Λ)) :
    W.PosDef ∧ ‖W‖ ≤ 2*s ∧ ‖W⁻¹‖ ≤ 2*s := by
  have sp : 0 < s := by linarith
  have h2 : 0 < 2*s := by positivity
  have hsmall : ‖W-Z‖ ≤ 1/(2*s) :=
    he.trans (one_div_le_one_div_of_le h2 (by linarith))
  have q (x : EuclideanSpace ℝ κ) : ‖x‖^2 ≤ 2*s * ⟪x,T W x⟫ := by
    have hlo := quadratic_lower sp hZ hi x
    have hup := quadratic_upper ((norm_sub_rev Z W).le.trans hsmall) x
    rw [map_sub,_root_.sub_apply,inner_sub_right] at hup
    have hp := mul_le_mul_of_nonneg_left hup h2.le
    rw [← mul_assoc (2*s) (1/(2*s)),mul_one_div,div_self h2.ne',one_mul] at hp
    linarith only [hp,hlo]
  obtain ⟨hp,hwi⟩ := pos_of_quadratic h2 hw q
  have he1 : 1/(2*s) ≤ 1 := one_div_le_one_div_of_le zero_lt_one (by linarith) |>.trans_eq (by simp)
  exact ⟨hp,(norm_le_norm_sub_add W Z).trans (by linarith),hwi⟩

/-- Error in the second inverse relative to the exact Schur complement,
including the recursive error measured on the perturbed input. -/
theorem second_error (hZ : Z.PosDef) (hW : W.PosDef)
    (hz : ‖Z⁻¹‖ ≤ Λ) (hw : ‖W⁻¹‖ ≤ Λ)
    (he : ‖W-Z‖ ≤ Λ^2*e₁+γ) (hv : ‖V' - W⁻¹‖ ≤ e₂) :
    ‖V' - Z⁻¹‖ ≤ e₂ + Λ^2*(Λ^2*e₁+γ) := by
  rw [← sub_add_sub_cancel V' W⁻¹ Z⁻¹]
  apply (norm_add_le _ _).trans
  refine add_le_add hv ?_
  rw [Matrix.inv_sub_inv (iff_of_true hW.isUnit hZ.isUnit)]
  have hp := (norm_nonneg _).trans hw
  have hd := (norm_nonneg _).trans he
  have h₁ : ‖W⁻¹ * (Z-W)‖ ≤ Λ*(Λ^2*e₁+γ) :=
    (norm_mul_le _ _).trans (mul_le_mul hw ((norm_sub_rev _ _).le.trans he) (norm_nonneg _) hp)
  exact (norm_mul_le _ _).trans ((mul_le_mul h₁ hz (norm_nonneg _) (mul_nonneg hp hd)).trans_eq
    (by ring))

end XYSort.Schur
end

-- Solutions.SchurPrecision
section
namespace XYSort.Schur
noncomputable section
def scale (h g : ℕ) := (2:ℝ)^(h+g+1)

theorem scale_one (h g : ℕ) : 1 ≤ scale h g := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)

theorem rounding_bits {d a h g b : ℕ} (hd : d ≤ 2^g) (hb : requiredBits a h g ≤ b) :
    budget (scale h g) (gamma d b) g ≤ 1/(2^(a+4)*(scale h g)^4) := by
  let t := h+g+1
  have aux : 3*K (scale h g) ≤ (2:ℝ)^(8+8*t) := by
    rw [pow_add,Nat.mul_comm 8 t,pow_mul]
    change 3*(64*((2:ℝ)^t)^8) ≤ _
    exact (show 3*(64*((2:ℝ)^t)^8) = 192*((2:ℝ)^t)^8 by ring).trans_le
      (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  have count : (d:ℝ) ≤ (2:ℝ)^g := by exact_mod_cast hd
  have powB : 2^(a+4)*(scale h g)^4 * (2:ℝ)^g * ((2:ℝ)^(8+8*t))^g ≤ 2^b := by
    apply le_trans _ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hb)
    unfold requiredBits scale t
    rw [← pow_mul,← pow_mul,← pow_add,← pow_add,← pow_add,Nat.mul_comm 4 (h+g+1)]
  have hpow := pow_le_pow_left₀ (by unfold K; positivity : 0 ≤ 3*K (scale h g)) aux g
  have pos : 0 < scale h g := lt_of_lt_of_le zero_lt_one (scale_one h g)
  rw [budget,gamma,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  calc
    _ = 2^(a+4)*(scale h g)^4 * (d:ℝ) * (3*K (scale h g))^g := by ring
    _ ≤ _ := (mul_le_mul (mul_le_mul_of_nonneg_left count (by positivity)) hpow
      (by unfold K; positivity) (by positivity)).trans powB

theorem dyadic_safe (d a h input : ℕ) :
    Safe (scale h (depth d)) (gamma d (dyadicBits d a h input)) a (depth d) :=
  ⟨scale_one _ _,by unfold gamma; positivity,
    rounding_bits (Nat.le_pow_clog (by decide) _) (le_max_right _ _)⟩

variable {Λ γ e₁ e₂ : ℝ} {a g r j : ℕ}
theorem budget_mono (hl : 1 ≤ Λ) (hg : 0 ≤ γ) : Monotone (budget Λ γ) := by
  have h : 1 ≤ 3*K Λ := by unfold K; linarith only [one_le_pow₀ (n:=8) hl]
  exact fun _ _ hle => mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h hle) hg

theorem leaf_bound (hl : 1 ≤ Λ) (hg : 0 ≤ γ) (r : ℕ) : γ ≤ budget Λ γ r := by
  simpa [budget] using budget_mono hl hg (Nat.zero_le r)

theorem root_bound (safe : Safe Λ γ a g) : budget Λ γ g ≤ 1/2^a := by
  apply safe.cap.trans
  apply one_div_le_one_div_of_le (by positivity)
  exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.le_add_right a 4)).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ safe.one))

theorem Safe.small (safe : Safe Λ γ a g) (hr : r ≤ g) :
    budget Λ γ r ≤ 1/(16*Λ^4) := by
  apply ((budget_mono safe.one safe.nonneg hr).trans safe.cap).trans
  have pos : 0 < Λ := lt_of_lt_of_le zero_lt_one safe.one
  apply one_div_le_one_div_of_le (by positivity)
  exact mul_le_mul_of_nonneg_right ((show (16:ℝ) = 2^4 by norm_num).trans_le
    (pow_le_pow_right₀ (by norm_num) (Nat.le_add_left _ _))) (by positivity)

/-- The computed Schur complement stays inside the next level's window. -/
theorem perturbation (safe : Safe Λ γ a g) (hr : r ≤ g) (h₁ : e₁ ≤ budget Λ γ r) :
    Λ^2*e₁ + γ ≤ 1/(2*Λ) := by
  have cap := safe.small hr
  have pos : 0 < Λ := lt_of_lt_of_le zero_lt_one safe.one
  calc
    _ ≤ Λ^2 * (1/(16*Λ^4)) + 1/(16*Λ^4) := add_le_add
      (mul_le_mul_of_nonneg_left (h₁.trans cap) (sq_nonneg _))
      ((leaf_bound safe.one safe.nonneg _).trans cap)
    _ = (Λ^2 + 1)/(16*Λ^4) := by ring
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [pow_le_pow_right₀ safe.one (show 3 ≤ 4 by decide),
        pow_le_pow_right₀ safe.one (show 1 ≤ 4 by decide),show 0 ≤ Λ^4 by positivity]

/-- Both approximate diagonal blocks stay below 2Λ, including the error
from inverting the perturbed matrix in the second recursive call. -/
theorem factor_bounds (safe : Safe Λ γ a g) (hr : r ≤ g)
    (h₁ : e₁ ≤ budget Λ γ r) (h₂ : e₂ ≤ budget Λ γ r) :
    e₁ ≤ Λ ∧ e₂ + Λ^2*(Λ^2*e₁+γ) ≤ Λ := by
  have pos : 0 < Λ := lt_of_lt_of_le zero_lt_one safe.one
  have small : budget Λ γ r ≤ 1/16 := by
    apply (safe.small hr).trans
    exact one_div_le_one_div_of_le (by norm_num)
      (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ safe.one))
  have hpert := mul_le_mul_of_nonneg_left (perturbation safe hr h₁) (sq_nonneg Λ)
  rw [show Λ^2*(1/(2*Λ)) = Λ/2 by field_simp] at hpert
  constructor <;> linarith only [small,h₁,h₂,hpert,safe.one]

/-- Collect the changes to the three factors, plus the final rounding.
All coefficients are bounded by 64Λ⁸. -/
theorem merge_error (hl : 1 ≤ Λ) (hg : 0 ≤ γ) (n₁ : 0 ≤ e₁) (n₂ : 0 ≤ e₂) :
    12*Λ^4*e₁ + 9*Λ^4*(e₁+e₂+Λ^2*(Λ^2*e₁+γ)) + γ ≤ K Λ*(e₁+e₂+γ) := by
  have a : Λ^4 ≤ Λ^8 := pow_le_pow_right₀ hl (by decide)
  have b : Λ^6 ≤ Λ^8 := pow_le_pow_right₀ hl (by decide)
  have c : 1 ≤ Λ^8 := one_le_pow₀ hl
  have first : 21*Λ^4 + 9*Λ^8 ≤ K Λ := by unfold K; linarith only [a,c]
  have second : 9*Λ^4 ≤ K Λ := by unfold K; linarith only [a,c]
  have round : 9*Λ^6+1 ≤ K Λ := by unfold K; linarith only [b,c]
  linarith only [mul_le_mul_of_nonneg_right first n₁,
    mul_le_mul_of_nonneg_right second n₂,mul_le_mul_of_nonneg_right round hg]

theorem merge_budget (hl : 1 ≤ Λ) (hg : 0 ≤ γ)
    (h₁ : e₁ ≤ budget Λ γ r) (h₂ : e₂ ≤ budget Λ γ r) :
    K Λ*(e₁+e₂+γ) ≤ budget Λ γ (r+1) := by
  apply (mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₁ h₂)
    (leaf_bound hl hg r)) (show 0 ≤ K Λ by unfold K; positivity)).trans
  unfold budget
  rw [pow_succ]
  exact le_of_eq (by ring)

end
end XYSort.Schur
end

-- Solutions.SchurStep
section
namespace XYSort.Schur
open Matrix Projection
open scoped Matrix.Norms.L2Operator
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {A : Matrix ι ι ℝ} {C : Matrix ι κ ℝ} {J : Matrix κ κ ℝ}
variable {s Λ : ℝ} {a b d g r : ℕ}
theorem leaf_bound_matrix (b : ℕ) (h : A.PosDef) (hd : Fintype.card ι ≤ d)
    (safe : Safe Λ (gamma d b) a g) (r : ℕ) :
    let Q := roundMatrix b A⁻¹
    Qᵀ = Q ∧ ‖Q - A⁻¹‖ ≤ budget Λ (gamma d b) r := by
  have hsym : A⁻¹ᵀ = A⁻¹ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using h.inv.isHermitian.eq
  exact ⟨roundMatrix_symm b hsym, (roundMatrix_error b A⁻¹ hd hd).trans
    (leaf_bound safe.one safe.nonneg r)⟩

theorem combine_symm (C : Matrix ι κ ℝ) {U : Matrix ι ι ℝ} {V : Matrix κ κ ℝ}
    (hU : Uᵀ = U) (hV : Vᵀ = V) : (combine C U V)ᵀ = combine C U V := by
  have hm : (middle U V)ᵀ = middle U V := by
    simp [middle, fromBlocks_transpose, hU, hV]
  rw [combine, transpose_mul, transpose_mul, transpose_transpose, hm, Matrix.mul_assoc]

/-- If each child is correct in the next spectral window, the parent is
correct in its own window. The second guarantee is applied to the rounded
input actually passed to that call. -/
theorem step_bound (hX : (X A C J).PosDef) (hn : ‖X A C J‖ ≤ s)
    (hi : ‖(X A C J)⁻¹‖ ≤ s) (hs : 1 ≤ s) (hl : 2*s ≤ Λ)
    (hd : Fintype.card (ι ⊕ κ) ≤ d) (safe : Safe Λ (gamma d b) a g) (hr : r+1 ≤ g)
    (solve₁ : Matrix ι ι ℝ → Matrix ι ι ℝ)
    (h₁ : ∀ W : Matrix ι ι ℝ, W.PosDef → ‖W‖ ≤ 2*s → ‖W⁻¹‖ ≤ 2*s →
      (solve₁ W)ᵀ = solve₁ W ∧ ‖solve₁ W - W⁻¹‖ ≤ budget Λ (gamma d b) r)
    (solve₂ : Matrix κ κ ℝ → Matrix κ κ ℝ)
    (h₂ : ∀ W : Matrix κ κ ℝ, W.PosDef → ‖W‖ ≤ 2*s → ‖W⁻¹‖ ≤ 2*s →
      (solve₂ W)ᵀ = solve₂ W ∧ ‖solve₂ W - W⁻¹‖ ≤ budget Λ (gamma d b) r) :
    let Q := step b A C J solve₁ solve₂
    Qᵀ = Q ∧ ‖Q - (X A C J)⁻¹‖ ≤ budget Λ (gamma d b) (r+1) := by
  let U := solve₁ A
  let W := roundMatrix b (Y C J U)
  let V := solve₂ W
  have sle : s ≤ 2*s := by linarith
  have sl := sle.trans hl
  have hr' : r ≤ g := Nat.le_of_succ_le hr
  have hk : Fintype.card κ ≤ d := (Fintype.card_le_of_injective
    (Sum.inr : κ → ι ⊕ κ) Sum.inr_injective).trans hd
  obtain ⟨pa, py, na, ia, ny, iy, nc⟩ := recursive_bounds hX hn hi
  obtain ⟨su, eu⟩ := h₁ A pa (na.trans sle) (ia.trans sle)
  have sj : Jᵀ = J := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using (pos_J hX).isHermitian.eq
  obtain ⟨sw, ew⟩ := rounded_input b hk sj su (nc.trans sl) eu
  obtain ⟨pw, nw, iw⟩ := perturb_bounds hs hl py ny iy sw
    (ew.trans (perturbation safe hr' le_rfl))
  obtain ⟨sv, ev⟩ := h₂ W pw nw iw
  have ev' := second_error py pw (iy.trans sl) (iw.trans hl) ew ev
  obtain ⟨s₁, s₂⟩ := factor_bounds safe hr' le_rfl le_rfl
  have err := combine_error safe.one (ia.trans sl) (iy.trans sl) (nc.trans sl) eu ev' s₁ s₂
  have bp := safe.nonneg.trans (leaf_bound safe.one safe.nonneg r)
  have tot := (merge_error safe.one safe.nonneg bp bp).trans
    (merge_budget safe.one safe.nonneg le_rfl le_rfl)
  refine ⟨roundMatrix_symm b (combine_symm C su sv), ?_⟩
  change ‖roundMatrix b (combine C U V) - (X A C J)⁻¹‖ ≤ _
  rw [inverse_formula hX, ← sub_add_sub_cancel _ (combine C U V), add_comm]
  exact (norm_add_le _ _).trans ((add_le_add err (roundMatrix_error b _ hd hd)).trans tot)

end XYSort.Schur
end

-- Solutions.SchurDivide
section
namespace XYSort.Schur
open Matrix Projection
open scoped Matrix.Norms.L2Operator
noncomputable section
theorem halves_card (n : ℕ) : Fintype.card (Halves n) = n :=
  (Fintype.card_congr (splitIndex n)).symm.trans (Fintype.card_fin _)

theorem scalar_eq (b : ℕ) {n : ℕ} (hn : n ≤ 1) (M : Square n) :
    scalar b M = roundMatrix b M⁻¹ := by
  let : Subsingleton (Fin n) := ⟨fun i j => Fin.ext (by omega)⟩
  rw [inv_subsingleton]
  simp only [Ring.inverse_eq_inv,scalar]

theorem split_symm {ι κ : Type} {M : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (h : M.PosDef) :
    X M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₂ = M := by
  have sym : Mᵀ = M := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using h.isHermitian.eq
  have eq : M.toBlocks₁₂ᵀ = M.toBlocks₂₁ := by
    ext i j
    exact congrArg (fun N => N (Sum.inr i) (Sum.inl j)) sym
  rw [X,eq,fromBlocks_toBlocks]

end
end XYSort.Schur
end

-- Solutions.SchurReindex
section
namespace XYSort.Schur
open Matrix
open scoped Matrix.Norms.L2Operator
variable {I J : Type} (e : I ≃ J) (X : Matrix I I ℝ)
theorem reindex_pos (h : X.PosDef) : (Matrix.reindex e e X).PosDef :=
  h.submatrix e.symm.injective

theorem reindex_back_symm (Y : Matrix J J ℝ) (h : Yᵀ = Y) :
    (Matrix.reindex e.symm e.symm Y)ᵀ = Matrix.reindex e.symm e.symm Y :=
  Matrix.IsSymm.reindex h e.symm

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
theorem reindex_inv : (Matrix.reindex e e X)⁻¹ = Matrix.reindex e e X⁻¹ :=
  Matrix.inv_reindex e e X

omit [DecidableEq I] [DecidableEq J] in
private theorem norm_perm (x : J → ℝ) :
    ‖(WithLp.toLp 2 (x ∘ e) : EuclideanSpace ℝ I)‖ =
    ‖(WithLp.toLp 2 x : EuclideanSpace ℝ J)‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  exact Equiv.sum_comp e (fun j => ‖x j‖^2)

private theorem reindex_le : ‖Matrix.reindex e e X‖ ≤ ‖X‖ := by
  rw [← l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) ?_
  intro x
  change ‖(WithLp.toLp 2 (Matrix.reindex e e X *ᵥ x.ofLp) : EuclideanSpace ℝ J)‖ ≤ ‖X‖ * ‖x‖
  rw [reindex_apply,submatrix_mulVec_equiv,Equiv.symm_symm,norm_perm e.symm]
  let y : EuclideanSpace ℝ I := WithLp.toLp 2 (x.ofLp ∘ e)
  have hy : ‖y‖ = ‖x‖ := norm_perm e x.ofLp
  exact (Matrix.l2_opNorm_mulVec X y).trans_eq (congrArg (‖X‖ * ·) hy)

theorem reindex_norm : ‖Matrix.reindex e e X‖ = ‖X‖ := by
  refine le_antisymm (reindex_le e X) ?_
  have h := reindex_le e.symm (Matrix.reindex e e X)
  rwa [← Matrix.reindex_symm,Equiv.symm_apply_apply] at h

/-- Transporting an approximate inverse back to the original index type
does not change its error. -/
theorem reindex_error (Y : Matrix J J ℝ) :
    ‖Matrix.reindex e.symm e.symm Y - X⁻¹‖ = ‖Y - (Matrix.reindex e e X)⁻¹‖ := by
  rw [← reindex_norm e (Matrix.reindex e.symm e.symm Y - X⁻¹),reindex_inv]
  change ‖reindexLinearEquiv ℝ ℝ e e (Matrix.reindex e.symm e.symm Y - X⁻¹)‖ = _
  rw [map_sub,coe_reindexLinearEquiv,
    ← Matrix.reindex_symm,Equiv.apply_symm_apply]

end XYSort.Schur
end

-- Solutions.SchurRecursion
section
namespace XYSort.Schur
open Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {a b d g h n r : ℕ} {Λ s : ℝ}
/-- Induction invariant of Claim A.1. The spectral bound doubles on
descent. The error budget grows by a factor 3K on ascent. -/
theorem recurse_bound (safe : Safe Λ (gamma d b) a g)
    (hr : r ≤ g) (hd : n ≤ d) (size : n ≤ 2^r) (hs : 1 ≤ s)
    (room : (2:ℝ)^r*s ≤ Λ) (M : Square n) (pd : M.PosDef)
    (norm : ‖M‖ ≤ s) (inv : ‖M⁻¹‖ ≤ s) :
    let Q := recurse b r n M
    Qᵀ = Q ∧ ‖Q-M⁻¹‖ ≤ budget Λ (gamma d b) r := by
  induction r generalizing n s with
  | zero =>
    have hn : n ≤ 1 := size
    rw [recurse,scalar_eq b hn]
    exact leaf_bound_matrix b pd (by simpa using hd) safe 0
  | succ r ih =>
    rw [recurse]
    split
    · rename_i hn
      rw [scalar_eq b hn]
      exact leaf_bound_matrix b pd (by simpa using hd) safe (r+1)
    let e := splitIndex n
    let W := reindex e e M
    let A := W.toBlocks₁₁
    let C := W.toBlocks₁₂
    let J := W.toBlocks₂₂
    have pdW : W.PosDef := reindex_pos e M pd
    have eq : X A C J = W := split_symm pdW
    have pn : (X A C J).PosDef := eq.symm ▸ pdW
    have nn : ‖X A C J‖ ≤ s := by rw [eq]; exact (reindex_norm e M).trans_le norm
    have ni : ‖(X A C J)⁻¹‖ ≤ s := by
      rw [eq]
      unfold W
      rw [reindex_inv,reindex_norm]
      exact inv
    have two : (2:ℝ) ≤ 2^(r+1) := by
      simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (show 1 ≤ r+1 by omega)
    have hl : 2*s ≤ Λ := (mul_le_mul_of_nonneg_right two (by linarith : 0 ≤ s)).trans room
    have room' : (2:ℝ)^r*(2*s) ≤ Λ := by rwa [← mul_assoc,← pow_succ]
    have hcard : Fintype.card (Halves n) ≤ d := (halves_card n).trans_le hd
    rw [pow_succ] at size
    have first := ih (n:=n/2) (s:=2*s) (by omega) (by omega) (by omega)
      (by linarith) room'
    have second := ih (n:=n-n/2) (s:=2*s) (by omega) (by omega) (by omega)
      (by linarith) room'
    let Q := step b A C J (recurse b r (n/2)) (recurse b r (n-n/2))
    obtain ⟨sym,err⟩ := step_bound pn nn ni hs hl hcard safe hr
      (recurse b r (n/2)) first (recurse b r (n-n/2)) second
    rw [eq] at err
    exact ⟨reindex_back_symm e Q sym,(reindex_error e M Q).trans_le err⟩

/-- Numerical conclusion of Claim A.1 with no assumption about intermediate
matrices. The recursion only uses scalar reciprocals at leaves, exact block
operations at interior nodes and rounding to one common grid. -/
theorem solve_bound (a h input : ℕ) (M : Square d) (pd : M.PosDef)
    (norm : ‖M‖ ≤ (2:ℝ)^h) (inv : ‖M⁻¹‖ ≤ (2:ℝ)^h) :
    let Q := solve a h input M
    Qᵀ = Q ∧ ‖Q-M⁻¹‖ ≤ 1/(2:ℝ)^a := by
  have safe := dyadic_safe d a h input
  have room : (2:ℝ)^(depth d) * 2^h ≤ scale h (depth d) := by
    rw [← pow_add,scale]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  obtain ⟨sym,err⟩ := recurse_bound safe le_rfl le_rfl (Nat.le_pow_clog (by decide) _)
    (one_le_pow₀ (by norm_num)) room M pd norm inv
  exact ⟨sym,err.trans (root_bound safe)⟩

end
end XYSort.Schur
end

-- Solutions.SchurGeneral
section
namespace XYSort.Schur
open Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {ι : Type} {d : ℕ} (e : ι ≃ Fin d) (a h input : ℕ) (M : Matrix ι ι ℝ)
variable [Fintype ι] [DecidableEq ι]
theorem inverseApprox_bound (pd : M.PosDef)
    (norm : ‖M‖ ≤ (2:ℝ)^h) (inv : ‖M⁻¹‖ ≤ (2:ℝ)^h) :
    let Q := inverseApprox e a h input M
    Qᵀ = Q ∧ ‖Q-M⁻¹‖ ≤ 1/(2:ℝ)^a := by
  have hi : ‖(reindex e e M)⁻¹‖ ≤ (2:ℝ)^h := by rw [reindex_inv,reindex_norm]; exact inv
  obtain ⟨sym,bound⟩ := solve_bound a h input _ (reindex_pos e M pd)
    ((reindex_norm e M).trans_le norm) hi
  exact ⟨reindex_back_symm e _ sym,(reindex_error e M _).trans_le bound⟩

end
end XYSort.Schur
end

-- Solutions.RecursiveTrial
section
namespace XYSort.NormalSolve
open TrialParams Projection Finset Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {m q n B : ℕ} {H : ℝ} {F : Fin m → Fin q → ℝ}
theorem trial_sound {ginv : GramInverse q} {inv : Inverter m q}
    (ga : GramAccurate ginv) (ia : Inverts inv)
    (hn : 32 ≤ n) (hm : 0 < m) (hq : q ≤ m) (hmn : m ≤ n)
    (hB : ell n ≤ B) (hH : 1 ≤ H) (hHn : H ≤ n)
    {y : Fin q → ℤ} (result : trial ginv inv F n B H = some y) :
    Success F B H y := by
  let a := 30*ell n
  let T := trialLength m B H
  let R := (2:ℝ)^B
  let p := first ginv F B (bits a (padded T))
  let r := runSteps inv a T H p
  let Q := last inv a T B H p
  let test := r.1.isSome ∧ ∀ i, r.2 i ≤ R^6
  change (if ∀ i j, |F i j| ≤ R then attempt inv a T B H p else none) = some y at result
  split at result
  case isFalse => contradiction
  rename_i hf
  change (if r.1.isSome ∧ ∀ i, r.2 i ≤ R^6 then some (roundedAnswer B Q) else none) = some y at result
  split at result
  case isFalse => contradiction
  rename_i ok
  obtain ⟨isSome,cap⟩ := ok
  have bd := bounds hn hm hq hmn hB hH hHn
  have hpow : 2*n ≤ 2^B :=
    (Nat.le_pow_clog (by decide) (2*n)).trans (Nat.pow_le_pow_right (by decide) hB)
  have hr : (m:ℝ) ≤ 2^B := by exact_mod_cast (show m ≤ 2^B by omega)
  have ha : 0 < a := Nat.mul_pos (by decide)
    ((show 0 < 2 by decide).trans_le (parameter_bounds (show 2 ≤ n by omega)).1)
  have hb := iteration_bits (by omega : 2 ≤ n) hmn hHn
  have start := first_error F ga hq bd.hR hr hf (bits a (padded T))
  obtain ⟨tr,finishErr⟩ := steps_spec F ia hm hq hH bd ha hb start
  obtain ⟨pos,cert⟩ := trace_certificate F hm hq hH bd.eta_pos bd.step hb ia
    (padded T) (s:=r.1) (u:=r.2) tr
  obtain ⟨Z,hZ⟩ := Option.isSome_iff_exists.mp isSome
  obtain ⟨stop,close⟩ := cert Z hZ
  obtain ⟨z,eq,sz,correct⟩ := final_output F r.2 H R hH bd.hR rfl hb close stop pos cap
    (Q:=Q) finishErr bd.hq hf bd.hmR
  have e : z = y := (show z = roundedAnswer B Q from funext eq).trans (Option.some.inj result)
  exact e ▸ (show Success F B H z from ⟨sz,correct⟩)

theorem schurGram_ok (q : ℕ) : GramAccurate (schurGram q) :=
  fun i U pd norm inv => Schur.solve_bound i i 0 U pd norm inv

theorem schurAdvance_ok (m q : ℕ) : Inverts (schurAdvance m q) :=
  fun i U pd norm inv => (Schur.inverseApprox_bound finSumFinEquiv i i 0 U pd norm inv).2

/-- A guess need not be correct for the answer it returns to be valid.
A sufficiently large guess is guaranteed to return an answer. -/
theorem solveTrial_spec (F : Fin m → Fin q → ℝ)
    (hn : 32 ≤ n) (hm : 0 < m) (hq : q ≤ m) (hmn : m ≤ n)
    (hB : ell n ≤ B) (hH : 1 ≤ H) (hHn : H ≤ n) :
    (∀ y, solveTrial F n B H = some y → Success F B H y) ∧
    ((∀ i j, |F i j| ≤ (2:ℝ)^B) →
      ∀ v : Fin q → ℝ, (∀ j, |v j| ≤ (2:ℝ)^B) → (∀ i, 1 ≤ ∑ j, F i j * v j) →
      ∃ y, solveTrial F n B H = some y) :=
  ⟨fun _ => trial_sound (schurGram_ok q) (schurAdvance_ok m q) hn hm hq hmn hB hH hHn,
    trial_succeeds F (schurGram_ok q) (schurAdvance_ok m q) hn hm hq hmn hB hH hHn⟩

end
end XYSort.NormalSolve
end

-- Solutions.DoublingSolver
section
namespace XYSort.NormalSolve
open Finset Filter
noncomputable section
variable {m q n : ℕ} {H : ℝ}
theorem guess_start (n k : ℕ) : ell n ≤ guess n k :=
  Nat.le_mul_of_pos_right _ (by positivity)

theorem through_persist (F : Fin m → Fin q → ℝ) {y : Fin q → ℤ} {k : ℕ}
    (hy : solveThrough F n H k = some y) : ∀ t ≥ k, solveThrough F n H t = some y := by
  intro t ht
  induction ht with
  | refl => exact hy
  | step _ ih => rw [solveThrough,ih]

theorem through_found (F : Fin m → Fin q → ℝ)
    (hn : 32 ≤ n) (hm : 0 < m) (hq : q ≤ m) (hmn : m ≤ n)
    (hH : 1 ≤ H) (hHn : H ≤ n) (k : ℕ)
    (hF : ∀ i j, |F i j| ≤ (2:ℝ)^(guess n k)) (v : Fin q → ℝ)
    (hv : ∀ j, |v j| ≤ (2:ℝ)^(guess n k)) (feas : ∀ i, 1 ≤ ∑ j, F i j * v j) :
    ∃ y, solveThrough F n H k = some y := by
  obtain ⟨y,hy⟩ := (solveTrial_spec F hn hm hq hmn (guess_start n k) hH hHn).2 hF v hv feas
  cases k with
  | zero => exact ⟨y,hy⟩
  | succ k =>
    rw [solveThrough]
    split
    · exact ⟨_,rfl⟩
    · exact ⟨y,hy⟩

theorem solve_bounded (F : Fin m → Fin q → ℝ)
    (hn : 32 ≤ n) (hm : 0 < m) (hq : q ≤ m) (hmn : m ≤ n)
    (hH : 1 ≤ H) (hHn : H ≤ n) {b : ℕ} (hb : ell n ≤ b)
    (hF : ∀ i j, |F i j| ≤ (2:ℝ)^b) (v : Fin q → ℝ)
    (hv : ∀ j, |v j| ≤ (2:ℝ)^b) (feas : ∀ i, 1 ≤ ∑ j, F i j * v j) :
    ∃ (y : Fin q → ℤ) (k : ℕ), guess n k ≤ 2*b ∧
      Success F (guess n k) H y ∧ ∀ t ≥ k, solveThrough F n H t = some y := by
  have pos := (parameter_bounds (by omega : 2 ≤ n)).1
  have ex : ∃ k, b ≤ guess n k := by
    refine ⟨b, (Nat.lt_two_pow_self (n:=b)).le.trans ?_⟩
    exact Nat.le_mul_of_pos_left _ (by omega)
  let k := Nat.find ex
  have le : b ≤ guess n k := Nat.find_spec ex
  have hi : guess n k ≤ 2*b := by
    have minimal : ∀ j < k, ¬ b ≤ guess n j := fun _ h => Nat.find_min ex h
    generalize k = d at minimal ⊢
    cases d with
    | zero => simpa [guess] using hb.trans (show b ≤ 2*b by omega)
    | succ j =>
      have less := minimal j (by omega)
      rw [guess,pow_succ,← mul_assoc]
      unfold guess at less
      omega
  have up := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) le
  obtain ⟨y,ok⟩ := through_found F hn hm hq hmn hH hHn k
    (fun i j => (hF i j).trans up) v (fun j => (hv j).trans up) feas
  have e : ∃ t, solveThrough F n H t = some y := ⟨k,ok⟩
  let t := Nat.find e
  have ht : solveThrough F n H t = some y := Nat.find_spec e
  have tk : t ≤ k := Nat.find_min' e ok
  refine ⟨y,t,(Nat.mul_le_mul_left (ell n) (Nat.pow_le_pow_right (by decide : 0 < 2) tk)).trans hi,
    ?_,through_persist F ht⟩
  have ans : solveTrial F n (guess n t) H = some y := by
    have least : ∀ r < t, solveThrough F n H r ≠ some y := fun _ h => Nat.find_min e h
    generalize t = j at least ht ⊢
    cases j with
    | zero => exact ht
    | succ j =>
      rw [solveThrough] at ht
      split at ht
      · rename_i z hz
        exact (least j (by omega) (hz.trans ht)).elim
      · exact ht
  exact (solveTrial_spec F hn hm hq hmn (guess_start _ _) hH hHn).1 y ans

end
end XYSort.NormalSolve
end

-- Solutions.MinorWitness
section
namespace XYSort
open Matrix Finset
variable {m q : ℕ} {F : Fin m → Fin q → ℝ} {D : ℝ}
theorem minor_witness (bound : MinorBound F D)
    (feas : ∃ v : Fin q → ℝ, ∀ i, 1 ≤ ∑ j, F i j * v j) :
    ∃ v : Fin q → ℝ, (∀ j, |v j| ≤ (q:ℝ)*D) ∧ ∀ i, 1 ≤ ∑ j, F i j * v j := by
  obtain ⟨v,hv⟩ := feas
  obtain ⟨r,c,rq,hc,⟨w,hw⟩,span⟩ := independent_columns F v hv
  obtain ⟨u,f,hf,ok,tight,det⟩ := tight_rows (fun i j => F i (c j)) w hw span
  have nz : 0 ≤ D := zero_le_one.trans bound.1
  have small := cofactor_bound bound f c hf hc det u tight
  obtain ⟨x,hx,eq⟩ := pad_columns F c hc u (by positivity : 0 ≤ (r:ℝ)*D) small
  exact ⟨x,fun j => (hx j).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr rq) nz),
    fun i => (ok i).trans_eq (eq i).symm⟩

namespace NormalSolve
variable {n : ℕ} {H : ℝ}
theorem minorBits_iff (n t : ℕ) (D : ℝ) :
    minorBits n D ≤ ell n + t ↔ D ≤ 2^t := by
  rw [minorBits,Nat.add_le_add_iff_left,Nat.clog_le_iff_le_pow (by decide : 1 < 2),Nat.ceil_le]
  simp

theorem minor_budget (bound : MinorBound F D) (hq : q ≤ n) :
    D ≤ 2^(minorBits n D) ∧ (q:ℝ)*D ≤ 2^(minorBits n D) := by
  have a : (q:ℝ) ≤ 2^(ell n) := by
    exact_mod_cast ((show q ≤ 2*n by omega).trans (Nat.le_pow_clog (by decide) (2*n)))
  have b : D ≤ 2^(Nat.clog 2 ⌈D⌉₊) := by
    exact (minorBits_iff n _ D).mp le_rfl
  rw [minorBits,pow_add]
  refine ⟨b.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))),?_⟩
  exact mul_le_mul a b (zero_le_one.trans bound.1) (by positivity)

/-- Lemma 5.4, correctness and precision. Upper bounds are for the actual
returned coordinates and the largest guess, independently of the input
length. Machine time for the arithmetic is not included. -/
theorem solve_minor_bound (hn : 32 ≤ n) (hm : 0 < m) (hq : q ≤ m) (hmn : m ≤ n)
    (hH : 1 ≤ H) (hHn : H ≤ n) (bound : MinorBound F D)
    (feas : ∃ v : Fin q → ℝ, ∀ i, 1 ≤ ∑ j, F i j * v j) :
    ∃ (y : Fin q → ℤ) (k : ℕ),
      guess n k ≤ 2*minorBits n D ∧
      (∀ t ≥ k, solveThrough F n H t = some y) ∧
      (∀ j, (y j).natAbs ≤ 2^(22*minorBits n D+1)) ∧
      ((univ.filter (fun i => (∑ j, F i j * (y j:ℝ)) < 1)).card:ℝ) ≤ m/(2*H) := by
  obtain ⟨v,small,ok⟩ := minor_witness bound feas
  obtain ⟨hd,hv⟩ := minor_budget bound (hq.trans hmn)
  obtain ⟨y,k,hk,⟨sz,cnt⟩,run⟩ := solve_bounded F hn hm hq hmn hH hHn
    (b:=minorBits n D) (Nat.le_add_right _ _) (fun i j => (bound.entry i j).trans hd)
    v (fun j => (small j).trans hv) ok
  refine ⟨y,k,hk,run,?_,cnt⟩
  intro j
  have le : |(y j:ℝ)| ≤ (2:ℝ)^(22*minorBits n D+1) := by
    apply (sz j).trans
    rw [← pow_mul,pow_succ]
    have hi := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (show guess n k * 11 ≤ 22*minorBits n D by omega)
    linarith only [hi,show (1:ℝ) ≤ 2^(22*minorBits n D) from one_le_pow₀ (by norm_num)]
  have abs_cast : ((y j).natAbs:ℝ) = |(y j : ℝ)| := by simp
  rw [← abs_cast] at le
  exact_mod_cast le

end NormalSolve
end XYSort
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

variable {ι : Type} [Fintype ι]
/-- Rounding the logarithm up costs less than one extra bit per block. -/
private theorem factor_bound (x : ℝ) (hx : 1 ≤ x) :
    (2:ℝ)^(Nat.clog 2 ⌈x⌉₊) ≤ 2*x := by
  cases eq : Nat.clog 2 ⌈x⌉₊ with
  | zero => rw [pow_zero]; linarith
  | succ k =>
    have h : (2:ℝ)^k < x := by
      by_contra! le
      have t := (minorBits_iff 1 k x).mpr le
      rw [minorBits,eq] at t
      omega
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left h.le (by norm_num)

theorem bit_sum (D : ι → ℝ) (n a : ℕ) (hn : 2 ≤ n)
    (hd : ∀ i, 1 ≤ D i) (h : ∏ i, D i ≤ (n:ℝ)^a) :
    ∑ i, minorBits n (D i) ≤ (2*Fintype.card ι + a)*ell n := by
  let N := Fintype.card ι
  have he : 1 ≤ ell n := (show 1 ≤ 2 by omega).trans (parameter_bounds hn).1
  have hn' : (n:ℝ) ≤ 2^(ell n) := by
    exact_mod_cast (show n ≤ 2*n by omega).trans (Nat.le_pow_clog (by decide) (2*n))
  have hlog : (∑ i, Nat.clog 2 ⌈D i⌉₊) ≤ N + a*ell n := by
    apply (pow_le_pow_iff_right₀ (show (1:ℝ) < 2 by norm_num)).mp
    calc
      _ = ∏ i, (2:ℝ)^Nat.clog 2 ⌈D i⌉₊ := by rw [Finset.prod_pow_eq_pow_sum]
      _ ≤ ∏ i, 2 * D i := prod_le_prod (fun _ _ => by positivity) (fun i _ => factor_bound _ (hd i))
      _ = (2:ℝ)^N * ∏ i, D i := by rw [prod_mul_distrib,prod_const,card_univ]
      _ ≤ (2:ℝ)^N * (2^(ell n))^a :=
        mul_le_mul_of_nonneg_left (h.trans (pow_le_pow_left₀ (by positivity) hn' _)) (by positivity)
      _ = (2:ℝ)^(N+a*ell n) := by rw [← pow_mul,Nat.mul_comm (ell n),pow_add]
  simp only [minorBits,sum_add_distrib,sum_const,card_univ,smul_eq_mul]
  have : N ≤ N * ell n := Nat.le_mul_of_pos_right N he
  change N * ell n + _ ≤ (2*N+a)*ell n
  rw [Nat.add_mul,Nat.mul_assoc]
  omega

end XYSort.Claim55
end

-- Solutions.MinorProduct
section
namespace XYSort.Claim55
open Finset
theorem minor_product {ι : Type} [Fintype ι] [DecidableEq ι] {m q : ι → ℕ}
    (F : ∀ i, Fin (m i) → Fin (q i) → ℝ) (p : ℝ) (hp : p ≠ 0) (U : ℕ)
    (lift : ∀ (r : ι → ℕ) (f : ∀ i, Fin (r i) → Fin (m i))
        (c : ∀ i, Fin (r i) → Fin (q i)),
      (∀ i, Function.Injective (f i)) → (∀ i, Function.Injective (c i)) →
      ∃ z : ℤ, (z:ℝ) = p * ∏ i, (Matrix.of (fun j k => F i (f i j) (c i k))).det ∧
        z.natAbs ≤ U) :
    ∏ i, minorRatio (F i) ≤ (U:ℝ) := by
  choose r t f c g b h using fun i => minorRatio_attained (F i)
  let num := fun i => (Matrix.of (fun j k => F i (f i j) (c i k))).det
  let den := fun i => (Matrix.of (fun j k => F i (g i j) (b i k))).det
  obtain ⟨x,ex,hx⟩ := lift r f c (fun i => (h i).1) (fun i => (h i).2.1)
  obtain ⟨y,ey,_⟩ := lift t g b (fun i => (h i).2.2.1) (fun i => (h i).2.2.2.1)
  change (x:ℝ) = p * ∏ i, num i at ex
  change (y:ℝ) = p * ∏ i, den i at ey
  have ny : (y:ℝ) ≠ 0 := by
    rw [ey]
    exact mul_ne_zero hp (prod_ne_zero_iff.mpr fun i _ => (h i).2.2.2.2.1)
  have yr : (1:ℝ) ≤ |(y:ℝ)| := by
    have nz : y ≠ 0 := by exact_mod_cast ny
    have lb : 1 ≤ y.natAbs := Int.natAbs_pos.mpr nz
    have cast := Nat.cast_le (α := ℝ) |>.mpr lb
    rwa [Nat.cast_one,Nat.cast_natAbs,Int.cast_abs] at cast
  have xr : |(x:ℝ)| ≤ (U:ℝ) := by
    have cast := Nat.cast_le (α := ℝ) |>.mpr hx
    rwa [Nat.cast_natAbs,Int.cast_abs] at cast
  calc
    ∏ i, minorRatio (F i) = ∏ i, |num i| / |den i| :=
      prod_congr rfl fun i _ => (h i).2.2.2.2.2
    _ = |(x:ℝ)| / |(y:ℝ)| := by
      rw [prod_div_distrib,← abs_prod,← abs_prod,ex,ey,abs_mul,abs_mul,
        mul_div_mul_left _ _ (abs_pos.mpr hp).ne']
    _ ≤ (U:ℝ) := (div_le_self (abs_nonneg _) yr).trans xr

end XYSort.Claim55
end

-- Solutions.SharedDeterminant
section
namespace XYSort.Claim55
open Matrix Finset NormalSolve
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {m q : ι → ℕ} {F : ∀ i, Fin (m i) → Fin (q i) → ℝ} {n b w : ℕ}
namespace Shared
theorem sum_bound (A : Shared κ F (n^b)) (hn : 2 ≤ n)
    (size : Fintype.card κ + ∑ i, q i ≤ n^w) :
    (∑ i, minorBits n (minorRatio (F i))) ≤
      (2*Fintype.card ι+(w+b)*(Fintype.card κ+∑i, q i))*ell n := by
  apply bit_sum (fun i => minorRatio (F i)) n _ hn (fun i => one_le_minorRatio _)
  have hp : (A.P.det : ℝ) ≠ 0 := by
    rw [Int.cast_det]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp A.unit).ne_zero
  rw [← Nat.cast_pow]
  apply minor_product F (A.P.det:ℝ) hp
  intro r f c _ hf
  refine ⟨(A.augmented f c).det, ?_, ?_⟩
  · apply shared_det A.P A.unit (A.top c) (A.left f) (A.localPart f c)
      A.label A.unique (fun i => Matrix.of fun x y => F i (f i x) (c i y))
    · intro i x y
      rw [schur, Matrix.sub_apply, A.mul_entry f c]
      simp [localPart, A.entry]
    · intro i j lt x y
      have ne : i ≠ j := ne_of_apply_ne A.label lt.ne
      rw [schur, Matrix.sub_apply, A.mul_entry f c, A.upper i j lt]
      simp [localPart, ne]
  · have bound : Fintype.card (κ ⊕ Index r) ≤ Fintype.card κ + ∑ i, q i := by
      simp only [Index,Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin]
      exact Nat.add_le_add_left (sum_le_sum fun i _ => by
        simpa using Fintype.card_le_of_injective (c i) (hf i)) _
    exact (det_nat_bound hn (bound.trans size) (A.augmented f c)
      (A.augmented_bound f c)).trans (Nat.pow_le_pow_right (by omega)
        (Nat.mul_le_mul_left _ bound))

end Shared
end XYSort.Claim55
end

-- Solutions.BlockEntries
section
namespace XYSort.Blocks.Plan
open Finset
open scoped Classical
variable {M q H n k a : ℕ} {G : Type} [Fintype G] {A : Plan M G}
    {good : Finset (Fin M)} {time : G → Fin M} {g : Fin M → Fin q → ℤ}
    {c : Fin M → G → ℤ} {t : Fin M} {j : A.P}
/-- On a diagonal block the pivot column agrees with the original
chronological expansion, including zero entries at later pivots. -/
theorem pivot_entry (h : Valid A n H k a good time g c)
    (he : A.block H t = A.coordBlock H (.inl j)) :
    (A.coeff H a c t (.inl j) : ℝ) = (A.α t j : ℝ) := by
  simp only [coeff, chosen, repCol, reduceCtorEq, ↓reduceIte, sum_const_zero,
    add_zero, Sum.inl.injEq, sum_ite_eq']
  split
  · rfl
  · rename_i hj
    have hlt : t < j.val := by
      by_contra! hle
      exact hj (mem_filter.mpr ⟨mem_univ _, (blockNo_eq (h.mono hle)).mp he.symm⟩)
    rw [h.basis.causal _ _ (.inr hlt)]

/-- No pivot from a strictly later block can contribute. -/
theorem pivot_zero (h : Valid A n H k a good time g c)
    (hlt : A.block H t < A.coordBlock H (.inl j)) :
    A.α t j = 0 := by
  apply h.basis.causal _ _ ∘ Or.inr
  exact lt_of_not_ge (fun hle => hlt.not_ge (blockNo_mono _ (h.mono hle)))

/-- Representative columns aggregate integer gap coefficients. Each gap
can contribute at most once in each round. -/
theorem nonpivot_entry (A : Plan M G) {x : A.Coord}
    (hx : ∀ j : A.P, x ≠ Sum.inl j) (hc : Forest.mass (c t) ≤ n^4) :
    ∃ z : ℤ, (A.coeff H a c t x : ℝ) = z ∧ z.natAbs ≤ a*n^4 := by
  refine ⟨∑ i ∈ A.gapTerms H t, ∑ r ∈ range a,
    if A.chosen i r = x then c t (A.e i) else 0, ?_, ?_⟩
  · have hne (j : A.P) : Sum.inl j ≠ x := (hx j).symm
    simp only [coeff, hne, ↓reduceIte, sum_const_zero, zero_add, Rat.cast_sum,
      apply_ite Rat.cast, Rat.cast_intCast, Rat.cast_zero, Int.cast_sum,
      apply_ite Int.cast, Int.cast_zero]
  apply (Int.natAbs_sum_le _ _).trans
  calc
    _ ≤ ∑ i ∈ A.gapTerms H t, ∑ _r ∈ range a, (c t (A.e i)).natAbs := by
      refine sum_le_sum fun i _ => (Int.natAbs_sum_le _ _).trans ?_
      refine sum_le_sum fun r _ => ?_
      split <;> simp
    _ = a * ∑ i ∈ A.gapTerms H t, (c t (A.e i)).natAbs := by simp [mul_sum]
    _ ≤ a * ∑ i, (c t (A.e i)).natAbs :=
      Nat.mul_le_mul_left _ (sum_le_sum_of_subset (subset_univ _))
    _ ≤ a * n^4 := by
      rw [A.e.sum_comp (fun i => (c t i).natAbs)]
      exact Nat.mul_le_mul_left _ hc

end XYSort.Blocks.Plan
end

-- Solutions.IntegerPivot
section
namespace XYSort.Blocks
open Matrix Finset
/-- The pivot matrix uses the same selected columns at every time.
Multiplying the restricted row by its inverse gives the coefficients α. -/
theorem pivot_inverse {m q : ℕ} {P : Finset (Fin m)} {good : Finset (Fin m)}
    {g : Fin m → Fin q → ℤ} {α : Fin m → Fin m → ℚ}
    (h : PivotBasis (ratRows g) good P α) :
    ∃ c : P → Fin q,
      let U := Matrix.of (fun i j : P => (g i (c j):ℝ))
      IsUnit U ∧ ∀ t ∈ good, ∀ j : P,
        (∑ k : P, (g t (c k):ℝ) * U⁻¹ k j) = (α t j:ℝ) := by
  obtain ⟨C,hC,T,applyT,applyGood⟩ := h.square_columns
  let e : P ≃ C := Fintype.equivOfCardEq (by simpa only [Fintype.card_coe] using hC.symm)
  let c : P → Fin q := fun k => e k
  let U := Matrix.of (fun i j : P => (g i (c j):ℝ))
  let b (j : P) : P → ℚ := Pi.single j 1
  let V : Matrix P P ℝ := Matrix.of fun k j => (T (b j) (e k):ℝ)
  have move (t : Fin m) (j : P) :
      (∑ k : P, (g t (c k):ℝ) * V k j) =
        ((∑ i : C, ratRows g t i * T (b j) i : ℚ):ℝ) := by
    rw [Rat.cast_sum]
    simpa only [Rat.cast_mul,ratRows,Rat.cast_intCast,c,V,of_apply] using
      e.sum_comp (fun i : C => (g t i:ℝ) * (T (b j) i:ℝ))
  have right : U * V = 1 := by
    ext i j
    rw [mul_apply,one_apply]
    change (∑ k : P, (g i (c k):ℝ) * V k j) = _
    rw [move,applyT]
    by_cases hij : i = j <;> simp [b,hij]
  refine ⟨c,(isUnit_iff_isUnit_det U).mpr (isUnit_det_of_right_inverse right),?_⟩
  intro t ht j
  change (∑ k : P, (g t (c k):ℝ) * U⁻¹ k j) = _
  rw [inv_eq_right_inv right,move,applyGood _ _ ht]
  simp [b,Pi.single_apply]

end XYSort.Blocks
end

-- Solutions.PlanMinorBound
section
namespace XYSort.Blocks
open Finset Matrix NormalSolve Claim55
open scoped Classical
variable {M q H n k a b w : ℕ} {G : Type} [Fintype G] {A : Plan M G}
    {good : Finset (Fin M)} {time : G → Fin M} {g : Fin M → Fin q → ℤ}
    {c : Fin M → G → ℤ} {ι : Type} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
noncomputable def Plan.sampleMatrix (A : Plan M G) (H a : ℕ) (L : ι → ℕ)
    (c : Fin M → G → ℤ) (rows : ∀ i, Fin (m i) → Fin M) (i : ι) (x : Fin (m i))
    (y : Fin (A.cols H a (L i)).card) : ℝ :=
  A.matrix H a (L i) c (rows i x) y

theorem Valid.minor_bound (h : Valid A n H k a good time g c)
    (hn : 2 ≤ n) (L : ι → ℕ) (inj : Function.Injective L)
    (rows : ∀ i, Fin (m i) → Fin M) (hr : ∀ i j, rows i j ∈ good)
    (lab : ∀ i j, A.block H (rows i j) = L i)
    (hg : ∀ t ∈ good, ∀ j, (g t j).natAbs ≤ n^b)
    (hc : ∀ t ∈ good, Forest.mass (c t) ≤ n^4)
    (ha : a*n^4 ≤ n^b)
    (size : A.P.card + ∑ i, (A.cols H a (L i)).card ≤ n^w) :
    (∑ i, minorBits n (minorRatio (A.sampleMatrix H a L c rows i))) ≤
      (2*Fintype.card ι+(w+b)*(A.P.card+∑ i, (A.cols H a (L i)).card))*ell n := by
  obtain ⟨d,u,eval⟩ := pivot_inverse h.basis
  let P := Matrix.of fun j t : A.P => g j (d t)
  let raw := fun t (j : A.P) => g t (d j)
  let col (i : ι) (y : Fin (A.cols H a (L i)).card) :=
    ((A.index H a (L i)).symm y).val
  have loc (i y) : A.coordBlock H (col i y) = L i :=
    A.coordBlock_eq ((A.index H a (L i)).symm y).property
  let sel (x : A.Coord) (j : A.P) : ℤ := if x = Sum.inl j then 1 else 0
  have pivot (t) (ht : t ∈ good) (p : A.P) :
      component P (raw t) (sel (.inl p)) = (A.α t p : ℝ) := by
    unfold component
    simp only [sel, Sum.inl.injEq, apply_ite Int.cast, Int.cast_one, Int.cast_zero,
      mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, if_true]
    exact eval t ht p
  have empty (t) (x : A.Coord) (hx : ∀ p, x ≠ Sum.inl p) :
      component P (raw t) (sel x) = 0 := by
    simp [component,sel,hx]
  have localZ (i x y) : ∃ z : ℤ, z.natAbs ≤ n^b ∧
      A.sampleMatrix H a L c rows i x y =
        (z:ℝ) + component P (raw (rows i x)) (sel (col i y)) := by
    change (∃ z : ℤ, z.natAbs ≤ n^b ∧
      (A.coeff H a c (rows i x) (col i y):ℝ) = _)
    by_cases hh : ∃ p, col i y = Sum.inl p
    · obtain ⟨p,he⟩ := hh
      refine ⟨0,Nat.zero_le _,?_⟩
      rw [he,Int.cast_zero,zero_add,pivot _ (hr i x)]
      apply Plan.pivot_entry h
      rw [← he,loc,lab]
    · have hx := not_exists.mp hh
      obtain ⟨z,eq,hz⟩ := A.nonpivot_entry (H:=H) (a:=a) hx (hc _ (hr i x))
      exact ⟨z,hz.trans ha,by rw [empty _ _ hx,add_zero,eq]⟩
  choose R br e using localZ
  have upper (i j) (lt : L i < L j) (x y) :
      component P (raw (rows i x)) (sel (col j y)) = 0 := by
    by_cases hh : ∃ p, col j y = Sum.inl p
    · obtain ⟨p,he⟩ := hh
      have hh : A.block H (rows i x) < A.coordBlock H (.inl p) := by
        rw [← he,loc,lab]
        exact lt
      rw [he,pivot _ (hr i x),Plan.pivot_zero h hh,Rat.cast_zero]
    · exact empty _ _ (not_exists.mp hh)
  let D : Shared A.P (A.sampleMatrix H a L c rows) (n^b) := {
    P := P
    unit := u
    label := L
    unique := inj
    G := fun i x => raw (rows i x)
    E := fun i y => sel (col i y)
    R := R
    bp := fun i j => hg _ (h.basis.subset i.property) (d j)
    bg := fun i x j => hg _ (hr i x) (d j)
    be := by
      intro i y j
      unfold sel
      split
      · exact Nat.one_le_pow _ _ (by omega)
      · exact Nat.zero_le _
    br := br
    entry := e
    upper := upper }
  simpa only [Fintype.card_coe] using D.sum_bound (w:=w) hn (by
    rw [Fintype.card_coe]; exact size)

end XYSort.Blocks
end

-- Solutions.TotalCols
section
namespace XYSort.Blocks.Plan
open Finset
open scoped Classical
theorem total_cols {M : ℕ} {G : Type} [Fintype G] (A : Plan M G) (H a : ℕ)
    {ι : Type*} [Fintype ι] (L : ι → ℕ) (inj : Function.Injective L) :
    (∑ i, (A.cols H a (L i)).card) ≤ A.P.card + a * Fintype.card G := by
  have hdisj : (↑(univ : Finset ι) : Set ι).PairwiseDisjoint (fun i => A.cols H a (L i)) := by
    intro i _ j _ hij
    exact disjoint_left.mpr fun _ hi hj =>
      hij (inj ((A.coordBlock_eq hi).symm.trans (A.coordBlock_eq hj)))
  let piv : Finset A.Coord := (univ : Finset A.P).image Sum.inl
  let gaps (r : ℕ) := (univ : Finset (Listed A.m)).image (fun x => A.repCol x.1 r x.2)
  have sub : (univ.biUnion fun i => A.cols H a (L i)) ⊆ piv ∪ (range a).biUnion gaps := by
    intro x hx
    obtain ⟨i,_,hx⟩ := mem_biUnion.mp hx
    rcases mem_union.mp hx with hp | hg
    · obtain ⟨j,_,rfl⟩ := mem_image.mp hp
      exact mem_union_left _ (mem_image_of_mem _ (mem_univ j))
    obtain ⟨b,_,hg⟩ := mem_biUnion.mp hg
    obtain ⟨r,hr,hg⟩ := mem_biUnion.mp hg
    obtain ⟨j,_,rfl⟩ := mem_image.mp hg
    exact mem_union_right _ (mem_biUnion.mpr ⟨r,hr,mem_image.mpr ⟨⟨b,j⟩,mem_univ _,rfl⟩⟩)
  rw [← card_biUnion hdisj]
  apply ((card_le_card sub).trans (card_union_le _ _)).trans
  refine Nat.add_le_add (card_image_le.trans ?_) (card_biUnion_le.trans ?_)
  · rw [card_univ,Fintype.card_coe]
  calc
    _ ≤ ∑ _r ∈ range a, Fintype.card G := by
      refine sum_le_sum fun r _ => card_image_le.trans ?_
      rw [card_univ,Fintype.card_congr A.e]
    _ = _ := by simp

end XYSort.Blocks.Plan
end

-- Solutions.BlockSolver
section
namespace XYSort.Family
open Finset Filter Signed NormalSolve
noncomputable section
variable {n M : ℕ} (D : Family M)
/-- All blocks have returned by some common finite number of guesses.
The outputs are obtained from the rounded matrix algorithm and solve
the required fraction of each sample, including duplicate rows. -/
theorem blocks_terminate {P Q : Fin M → IndexPair n}
    (hn : 16 ≤ n) (red : D.Reduces P Q) (y : D.Tape n) :
    ∃ x : D.Assignment, D.meets n x y ∧
      (∀ i j, (x i j).natAbs ≤ 2^(22*D.solverBits y i+1)) ∧
      ∃ k, ∀ t ≥ k, ∀ i, D.solverThrough y t i = some (x i) := by
  have hh : 0 < Hpar n := (rootCeil_bounds hn (by decide : 8 ≤ 1000)).1
  have hl : 2 ≤ ell n := (parameter_bounds (show 2 ≤ n by omega)).1
  have single (i : Fin D.ℓ) :
      ∃ (v : Fin (D.q i) → ℤ) (k : ℕ),
        guess (D.solverSize n i) k ≤ 2*D.solverBits y i ∧
        (∀ t ≥ k, D.solverThrough y t i = some v) ∧
        (∀ j, (v j).natAbs ≤ 2^(22*D.solverBits y i+1)) ∧
        ((univ.filter fun r => (∑ j, D.sampled y i r j * (v j:ℝ)) < 1).card:ℝ) ≤
          (blockSampleCount n (D.q i) (Hpar n) : ℝ) / (2*Hpar n) := by
    have hq := red.colpos i
    have hs : D.q i ≤ blockSampleCount n (D.q i) (Hpar n) :=
      (Nat.le_mul_of_pos_right _ hh).trans (Nat.le_mul_of_pos_right _ (by positivity))
    have hH : (1:ℝ) ≤ Hpar n := by exact_mod_cast hh
    obtain ⟨v,ok⟩ := red.feasible i
    exact solve_minor_bound (n:=D.solverSize n i) (m:=blockSampleCount n (D.q i) (Hpar n)) (by unfold solverSize; omega)
      (by omega) hs (by unfold solverSize; omega) hH
      (Nat.cast_le.mpr (by unfold solverSize; omega))
      (minorRatio_bound (D.sampled y i)) ⟨v,fun t => ok (y i t)⟩
  choose x k hx using single
  refine ⟨x,?_,fun i => (hx i).2.2.1,univ.sup k,fun t ht i => (hx i).2.1 t ((le_sup (mem_univ i)).trans ht)⟩
  intro i
  have cnt := (hx i).2.2.2
  have same : (univ.filter (fun r => (∑ j, D.sampled y i r j * (x i j:ℝ)) < 1)).card =
      sampleErrors (D.errors x i) (y i) := by
    unfold sampleErrors
    congr 1
    ext r
    rw [Finset.mem_filter,Finset.mem_filter]
    simp [errors,violations,sampled]
  rw [same] at cnt
  have positive : (0:ℝ) < Hpar n := Nat.cast_pos.mpr hh
  rw [le_div_iff₀ (by positivity),mul_comm] at cnt
  exact_mod_cast cnt

end
end XYSort.Family
end

-- Solutions.SolverSize
section
namespace XYSort.Family
open NormalSolve
variable {M n w : ℕ}
theorem solverSize_log (D : Family M) (i : Fin D.ℓ)
    (hn : 32 ≤ n) (hq : D.q i ≤ n^w) :
    ell (D.solverSize n i) ≤ (w+4)*ell n := by
  let K := 2^ell n
  have hnK : n ≤ K :=
    (show n ≤ 2*n by omega).trans (Nat.le_pow_clog (by decide) (2*n))
  have hell : ell n ≤ K := (Nat.lt_two_pow_self).le
  obtain ⟨hp,_,_,h4⟩ := rootCeil_bounds (n := n) (p := 1000) (by omega) (by decide)
  have hK : Hpar n ≤ K :=
    (show rootCeil n 1000 ≤ rootCeil n 1000 ^ 4 by
      simpa using Nat.pow_le_pow_right hp (by decide : 1 ≤ 4)).trans (h4.trans hnK)
  have hbase : K ≤ K^(w+3) := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < K) (by omega : 1 ≤ w+3)
  have hsample : blockSampleCount n (D.q i) (Hpar n) ≤ K^(w+3) := by
    calc
      _ ≤ K^w * K * K^2 := Nat.mul_le_mul
        (Nat.mul_le_mul (hq.trans (Nat.pow_le_pow_left hnK w)) hK) (Nat.pow_le_pow_left hell 2)
      _ = _ := by rw [← pow_succ,← pow_add]
  have hs : D.solverSize n i ≤ K^(w+3) := by
    unfold solverSize
    omega
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  calc
    _ ≤ K*K^(w+3) := Nat.mul_le_mul (by omega) hs
    _ = K^(w+4) := by rw [pow_succ' K (w+3)]
    _ = _ := by rw [Nat.mul_comm (w+4),pow_mul]

theorem solverBits_le (D : Family M) (y : D.Tape n) (i : Fin D.ℓ)
    (hn : 32 ≤ n) (hq : D.q i ≤ n^w) :
    D.solverBits y i ≤ minorBits n (minorRatio (D.sampled y i)) + (w+3)*ell n := by
  have hs := D.solverSize_log i hn hq
  rw [show w+4 = w+3+1 by omega,Nat.add_mul,one_mul] at hs
  unfold solverBits minorBits
  omega

end XYSort.Family
end

-- Solutions.FamilyMinors
section
namespace XYSort.Family
open Finset Blocks NormalSolve
variable {M q n H k a b w : ℕ} {G : Type} [Fintype G] {A : Plan M G}
    {good : Finset (Fin M)} {time : G → Fin M} {g : Fin M → Fin q → ℤ}
    {c : Fin M → G → ℤ} {D : Family M}
theorem OfPlan.count (plan : D.OfPlan A n H a good c) :
    (∑ i, D.q i) ≤ A.P.card + a * Fintype.card G := by
  obtain ⟨l,R,rfl⟩ := plan
  exact A.total_cols H a R.id R.inj

theorem OfPlan.precision (plan : D.OfPlan A n H a good c)
    (h : Valid A n H k a good time g c)
    (hn : 32 ≤ n) (hg : ∀ t ∈ good, ∀ j, (g t j).natAbs ≤ n^b)
    (hc : ∀ t ∈ good, Forest.mass (c t) ≤ n^4) (ha : a*n^4 ≤ n^b)
    (size : 2*q + a * Fintype.card G ≤ n^w) (y : D.Tape n) :
    (∑ i, D.solverBits y i) ≤
      ((w+5)*D.ℓ + (w+b)*(A.P.card + ∑ i, D.q i))*ell n := by
  have total : A.P.card + ∑ i, D.q i ≤ n^w := by
    have := plan.count
    have := h.basis.size
    omega
  have minor : (∑ i, minorBits n (minorRatio (D.sampled y i))) ≤
      (2*D.ℓ + (w+b)*(A.P.card + ∑ i, D.q i))*ell n := by
    obtain ⟨l,R,rfl⟩ := plan
    let rows := fun (i : Fin l) (x : Fin (blockSampleCount n (A.cols H a (R.id i)).card (Hpar n))) =>
      R.row i (y i x)
    have hr : ∀ i j, rows i j ∈ good := fun i j => (mem_sdiff.mp (R.mem i (y i j))).1
    have lab : ∀ i j, A.block H (rows i j) = R.id i := fun i j => R.label i (y i j)
    have z := h.minor_bound (by omega) R.id R.inj rows hr lab hg hc ha total
    rw [Fintype.card_fin] at z
    exact z
  calc
    _ ≤ ∑ i, (minorBits n (minorRatio (D.sampled y i)) + (w+3)*ell n) := by
      refine sum_le_sum fun i _ => D.solverBits_le y i hn ?_
      have elem : D.q i ≤ ∑ j, D.q j := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
      omega
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
      apply (Nat.add_le_add_right minor _).trans_eq
      ring

end XYSort.Family
end

-- Solutions.PlanSizes
section
namespace XYSort
open Finset
/-- Coefficient and dimension bounds for the original integer rows of a
comparison plan. The last bound counts the pivot columns twice, once in
the common pivot matrix and once among the block columns. -/
theorem plan_sizes {n M q : ℕ} {G : Type} [Fintype G]
    {good : Finset (Fin M)} {g : Fin M → Fin q → ℤ} {c : Fin M → G → ℤ}
    (hn : 4096 ≤ n) (size : q + Fintype.card G < n^50)
    (mass : ∀ i ∈ good, Forest.mass (g i) + Forest.mass (c i) ≤ n^4) :
    (∀ i ∈ good, ∀ j, (g i j).natAbs ≤ n^50) ∧
    (∀ i ∈ good, Forest.mass (c i) ≤ n^4) ∧
    digitRounds*n^4 ≤ n^50 ∧
    2*q + digitRounds*Fintype.card G ≤ n^51 := by
  have hpos : 0 < n := by omega
  have ha : digitRounds ≤ n := (by decide : digitRounds ≤ 4096).trans hn
  refine ⟨?_,fun i hi => (Nat.le_add_left _ _).trans (mass i hi),?_,?_⟩
  · intro i hi j
    have he : (g i j).natAbs ≤ Forest.mass (g i) :=
      single_le_sum (f := fun k => (g i k).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ j)
    exact he.trans (((Nat.le_add_right _ _).trans (mass i hi)).trans
      (Nat.pow_le_pow_right hpos (by decide : 4 ≤ 50)))
  · calc
      digitRounds*n^4 ≤ n*n^4 := Nat.mul_le_mul_right _ ha
      _ = n^5 := (pow_succ' n 4).symm
      _ ≤ n^50 := Nat.pow_le_pow_right hpos (by decide)
  · calc
      2*q + digitRounds*Fintype.card G ≤ n*q + n*Fintype.card G :=
        Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ ha)
      _ = n*(q + Fintype.card G) := (Nat.mul_add _ _ _).symm
      _ ≤ n*n^50 := Nat.mul_le_mul_left _ size.le
      _ = n^51 := (pow_succ' n 50).symm

end XYSort
end

-- Solutions.SourceLinear
section
namespace XYSort.Cross
open Filter
private theorem root_eighth {n p : ℕ} (hn : 256 ≤ n) (hp : 16 ≤ p) :
    rootCeil n p ^ 8 ≤ n := by
  have ht := (rootCeil_bounds (by omega : 16 ≤ n) (by omega : 8 ≤ p)).2.2.1
  by_cases u : rootCeil n p ≤ 2
  · exact (Nat.pow_le_pow_left u 8).trans hn
  have e : 2 ≤ rootCeil n p - 1 := by omega
  calc
    _ ≤ (2*(rootCeil n p-1))^8 := Nat.pow_le_pow_left (by omega) _
    _ ≤ ((rootCeil n p-1)*(rootCeil n p-1))^8 := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ e) _
    _ = (rootCeil n p-1)^16 := by ring
    _ ≤ _ := (Nat.pow_le_pow_right (by omega) hp).trans ht.le

/-- The light and heavy contributions to the source budget are each at most
    n for all sufficiently large n. -/
theorem source_two_le : ∀ᶠ n : ℕ in atTop, sourceLimit n ≤ 2*n := by
  filter_upwards [eventually_ge_atTop 256, eventually_polylog (160^4*16) 8 (by positivity),
    eventually_polylog 256 2 (by positivity)] with n hn hp hs
  have he : 0 < ell n := Nat.clog_pos (by decide) (by omega : 1 < 2*n)
  have hc := clog_four n
  have hl := Nat.log_le_clog 2 (4*n)
  have hr : roundCount n ≤ 5*ell n := by unfold roundCount; omega
  obtain ⟨hr1, _, hr2⟩ := lightR_range (show 0 < n by omega)
  have hh : Hpar n ^ 8 ≤ n := root_eighth hn (by decide : 16 ≤ 1000)
  have vol : volumeLimit n ≤ n := by
    unfold volumeLimit
    apply (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp
    calc
      _ ≤ (32*(5*ell n)*ell n*lightR n*(Hpar n)^2)^4 :=
        Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hr)))) _
      _ = (160^4*(ell n)^8)*((lightR n)^2)^2*(Hpar n)^8 := by ring
      _ ≤ (160^4*(ell n)^8)*(4*n)^2*n :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr2 _)) hh
      _ = ((160^4*16)*(ell n)^8)*n^3 := by ring
      _ ≤ n*n^3 := Nat.mul_le_mul_right _ hp
      _ = n^4 := by ring
  have sm : 8 * Nat.log 2 (4*n) ≤ lightR n := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    calc
      _ ≤ (16*ell n)^2 := Nat.pow_le_pow_left (by omega) _
      _ = 256*(ell n)^2 := by ring
      _ ≤ n := hs
      _ ≤ _ := hr1
  have hdiv : 8*n*Nat.log 2 (4*n) / lightR n ≤ n := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < lightR n from Nat.succ_pos _)
    exact (Nat.div_mul_le_self _ _).trans (by
      rw [Nat.mul_comm 8, Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ sm)
  unfold sourceLimit
  omega

end XYSort.Cross
end

-- Solutions.EncodedSize
section
namespace XYSort.Cross
open Finset Filter Signed Blocks
variable {n M K : ℕ} {P Q : Fin M → IndexPair n}
  {D : HeavyData n M K} {X : RoundTape n} {F : Family M}
theorem Encoded.precision (enc : Encoded P Q X D F)
    (hn : 4096 ≤ n) (hs : sourceLimit n ≤ 2*n) (red : F.Reduces P Q) :
    (∑ i, F.q i) ≤ 30002*n ∧ F.ℓ ≤ 30002*n ∧
    ∀ y : F.Tape n, (∑ i, F.solverBits y i) ≤ 5000000*n*ell n := by
  obtain ⟨good,G,Φ,sys,A,h,plan⟩ := enc
  have p : A.P.card ≤ 2*n := h.basis.size.trans (sys.inputCount.le.trans hs)
  have v : (∑ i, F.q i) ≤ 30002*n := by
    apply plan.count.trans
    rw [Fintype.card_coe,digitRounds]
    have := sys.gapCount
    omega
  have count : F.ℓ ≤ ∑ i, F.q i := by
    simpa using (sum_le_sum (s := univ) (f := fun _ => (1 : ℕ)) (g := F.q) (fun i _ => red.colpos i))
  refine ⟨v,count.trans v,?_⟩
  intro y
  obtain ⟨hg,hc,ha,hw⟩ := plan_sizes hn sys.size sys.mass
  apply (plan.precision h (by omega) hg hc ha hw y).trans
  apply Nat.mul_le_mul_right
  omega

end XYSort.Cross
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

-- Solutions.PrefixHash
section
namespace XYSort.PrefixHash
open Finset Filter
variable {D M n : ℕ} {P : Finset ℕ}
/-- Distinct prime factors of a nonzero D-bit number contribute at least
a factor of two each. -/
theorem prime_factor_count {v : ℕ} (hv : 0 < v) (hd : v < 2^D) :
    v.primeFactors.card ≤ D := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    _ = ∏ _ ∈ v.primeFactors, 2 := (prod_const _).symm
    _ ≤ ∏ p ∈ v.primeFactors, p :=
      prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    _ ≤ v := Nat.le_of_dvd hv (Nat.prod_primeFactors_dvd v)
    _ ≤ _ := hd.le

/-- The full prime power dividing the central binomial coefficient is at
most 2m for each prime. The coefficient itself is at least 2^m. -/
private theorem central_count {m L : ℕ} (hm : 4 ≤ m) (hL : 2*m ≤ 2^L) :
    m ≤ L * (Nat.centralBinom m).primeFactors.card := by
  have hm' : 0 < 2*m := by omega
  have low : 2^m ≤ Nat.centralBinom m := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^m)
    calc
      2^m * 2^m = 4^m := by rw [← mul_pow]; rfl
      _ ≤ m * Nat.centralBinom m := (Nat.four_pow_lt_mul_centralBinom m hm).le
      _ ≤ _ := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    _ ≤ _ := low
    _ = ∏ p ∈ (Nat.centralBinom m).primeFactors, p ^ (Nat.centralBinom m).factorization p :=
      Nat.prod_primeFactors_pow_factorization (Nat.centralBinom_ne_zero m)
    _ ≤ ∏ _ ∈ (Nat.centralBinom m).primeFactors, 2^L := by
      apply prod_le_prod (fun _ _ => Nat.zero_le _)
      intro p _
      rw [Nat.centralBinom_eq_two_mul_choose]
      exact (Nat.pow_factorization_choose_le hm').trans hL
    _ = _ := by rw [prod_const,pow_mul]

/-- A concrete interval lower bound, obtained from the central binomial
coefficient without a prime number theorem. Primes below n account for at
most n of its distinct factors. -/
theorem prime_list_lower (hn : 8 ≤ n) (hlarge : 144 * (ell n)^2 ≤ n) :
    n^3 ≤ (12 * ell n * (primes n).card)^2 := by
  let u := Nat.sqrt (n^3)
  let m := u / 2
  have hn0 : 0 < n := by omega
  have hu : n ≤ u := Nat.le_sqrt.mpr
    (by rw [← sq]; exact Nat.pow_le_pow_right hn0 (by decide))
  have hm : 4 ≤ m := by unfold m; omega
  have hmu : 2*m ≤ u := Nat.mul_div_le _ _
  have htop : u ≤ n^2 := by
    apply (Nat.pow_le_pow_iff_left (show 2 ≠ 0 by decide)).mp
    rw [sq u,pow_two (n^2),← pow_add]
    exact (Nat.sqrt_le _).trans (Nat.pow_le_pow_right hn0 (by decide))
  have hell : n ≤ 2^ell n := (show n ≤ 2*n by omega).trans (Nat.le_pow_clog (by decide) _)
  have hcnt : m ≤ 2*ell n * (Nat.centralBinom m).primeFactors.card := by
    apply central_count hm
    rw [Nat.mul_comm 2 (ell n),pow_mul]
    exact (hmu.trans htop).trans (Nat.pow_le_pow_left hell 2)
  have sub : (Nat.centralBinom m).primeFactors ⊆ range n ∪ primes n := by
    intro p hp
    by_cases h : p < n
    · exact mem_union_left _ (mem_range.mpr h)
    obtain ⟨pp,pd,hz⟩ := Nat.mem_primeFactors.mp hp
    have hle : p ≤ 2*m := by
      by_contra! hlt
      have pos := pp.factorization_pos_of_dvd hz pd
      rw [Nat.centralBinom_eq_two_mul_choose,Nat.factorization_choose_eq_zero_of_lt hlt] at pos
      omega
    exact mem_union_right _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨le_of_not_gt h,hle.trans hmu⟩,pp⟩)
  have hc := (card_le_card sub).trans (card_union_le _ _)
  rw [card_range] at hc
  have bound : m ≤ 2*ell n*(n+(primes n).card) := hcnt.trans (Nat.mul_le_mul_left _ hc)
  have absorb : 12*ell n*n ≤ u := by
    apply Nat.le_sqrt.mpr
    calc
      _ = 144*(ell n)^2*n^2 := by ring
      _ ≤ n*n^2 := Nat.mul_le_mul_right _ hlarge
      _ = _ := by ring
  have hs : u+1 ≤ 3*m := by unfold m at *; omega
  have enough : u+1 ≤ 12 * ell n * (primes n).card := by
    linarith only [hs,absorb,bound]
  exact (Nat.lt_succ_sqrt' _).le.trans (Nat.pow_le_pow_left enough _)

theorem eventually_prime_list_lower :
    ∀ᶠ n : ℕ in atTop, n^3 ≤ (12 * ell n * (primes n).card)^2 := by
  filter_upwards [eventually_ge_atTop 8,eventually_polylog 144 2 (by decide)] with n hn he
  exact prime_list_lower hn he

theorem eventually_primes_nonempty : ∀ᶠ n : ℕ in atTop, (primes n).Nonempty := by
  filter_upwards [eventually_prime_list_lower,eventually_ge_atTop 1] with n hp hn
  by_contra h
  rw [not_nonempty_iff_eq_empty.mp h,card_empty,mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] at hp
  exact (Nat.pow_pos (show 0 < n by omega)).not_ge hp

end XYSort.PrefixHash
end

-- Solutions.PrimeTrial
section
namespace XYSort
open Finset
open scoped Classical
variable {ι α : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type}
    [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] [DecidableEq α]
theorem fiber_fraction (i : ι) (f : X i → α) (d : α) :
    ((univ.filter fun w : ∀ j, X j => f (w i) ≠ d).card:ℝ) / Fintype.card (∀ j, X j) =
    ((univ.filter fun w => f w ≠ d).card:ℝ) / Fintype.card (X i) := by
  let Y := ∀ j : {j // j ≠ i}, X j
  let e := Equiv.piSplitAt i X
  have cnt : (univ.filter fun w : ∀ j, X j => f (w i) ≠ d).card =
      (univ.filter fun w => f w ≠ d).card * Fintype.card Y := by
    rw [card_filter,card_filter,sum_mul]
    refine (Equiv.sum_comp e (fun w => if f w.1 ≠ d then (1:ℕ) else 0)).trans ?_
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro w _
    change (∑ _x : Y, if f w ≠ d then (1:ℕ) else 0) = _
    simp only [sum_const,card_univ,smul_eq_mul]
    exact Nat.mul_comm _ _
  have pos : (Fintype.card Y:ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  rw [cnt,Fintype.card_congr e,Fintype.card_prod,Nat.cast_mul,Nat.cast_mul]
  exact mul_div_mul_right _ _ pos

theorem random_fiber [Nonempty ι] (f : ∀ i, X i → α) (d : α)
    (bad : Finset ι) {r : ℝ} (hr : 0 ≤ r)
    (ok : ∀ i ∉ bad, ((univ.filter fun w => f i w ≠ d).card:ℝ) / Fintype.card (X i) ≤ r) :
    ((univ.filter fun w : ι × (∀ j, X j) => f w.1 (w.2 w.1) ≠ d).card:ℝ) /
      Fintype.card (ι × (∀ j, X j)) ≤ (bad.card:ℝ) / Fintype.card ι + r := by
  let W := ∀ j, X j
  let c (i : ι) := (univ.filter fun w : W => f i (w i) ≠ d).card
  have cnt : (univ.filter fun w : ι × W => f w.1 (w.2 w.1) ≠ d).card = ∑ i, c i := by
    simp only [card_filter,Fintype.sum_prod_type,c]
  have each (i) : (c i:ℝ) / Fintype.card W ≤ (if i ∈ bad then 1 else 0) + r := by
    by_cases h : i ∈ bad
    · rw [if_pos h]
      have h1 : c i ≤ Fintype.card W := card_le_univ _
      have h2 := Nat.cast_le (α:=ℝ) |>.mpr h1
      exact (div_le_one_of_le₀ h2 (by positivity)).trans (le_add_of_nonneg_right hr)
    · rw [if_neg h,zero_add]
      exact (fiber_fraction (X:=X) i (f i) d).le.trans (ok i h)
  have total := sum_le_sum (s:=univ) fun i _ => each i
  simp only [div_eq_mul_inv] at total
  rw [← sum_mul,← div_eq_mul_inv,sum_add_distrib,sum_boole,filter_mem_eq_inter,univ_inter,
    sum_const,card_univ,nsmul_eq_mul] at total
  have pos : (0:ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rw [cnt,Fintype.card_prod,Nat.cast_mul,Nat.cast_sum,mul_comm,← div_div]
  rw [div_le_iff₀ pos,add_mul,div_mul_cancel₀ _ pos.ne',mul_comm r]
  exact total

end XYSort
end

-- Solutions.DecodedArrays
section
namespace XYSort.RAM
theorem decodedTime_eq (n : ℕ) :
    decodedTime n = 29*n^2 + 5*ell n + 5*scales n + 33 := by
  unfold decodedTime arrayTime keyTime scaleTime logTime decodeTime ell scales
  omega

theorem decodedTime_le {n : ℕ} (hn : 4 ≤ n) : decodedTime n ≤ 42*n^2 := by
  have he : ell n ≤ n^2 := Nat.clog_le_of_le_pow
    ((show 2*n ≤ n^2 by nlinarith).trans Nat.lt_two_pow_self.le)
  have hs : scales n ≤ n^2 := Nat.clog_le_of_le_pow
    ((sampleLength_le (by omega : 2 ≤ n)).trans Nat.lt_two_pow_self.le)
  rw [decodedTime_eq]
  nlinarith

theorem decodedArrays_segment {P : Program} (seg : Segment P 0 (decodedArrays.code 0)) :
    Segment P 0 (twoArrays.code 0) := by
  rw [decodedArrays,Cmd.code] at seg
  exact seg.append_code.1

variable {n t : ℕ} (P : Program) (X Y : Fin n → ℝ)
theorem exec_decodedArrays (hP : 15 ≤ P.factor) (hn : 4 ≤ n)
    (tape : ℕ → Fin (radix P n)) :
    ∃ z, Exec P X Y tape decodedArrays (initial n) (decodedTime n) z ∧
      z.reg 0 = n ∧ z.reg 1 = 1+3*n^2 ∧ z.reg 4 = sampleLength n ∧
      z.reg 5 = scales n ∧ z.reg 6 = n^2 ∧
      (∀ i < n^2, z.mem (1+i) = (tape (5*i+4)).val) ∧
      (∀ i < n^2, z.mem (1+n^2+i) = (tape (keyTime n+(5*i+2))).val) ∧
      (∀ i : Fin (n^2), z.mem (1+2*n^2+i.val) = destination i
        (decodeQueries (scales n) (fun j : Fin (n^2) => tape (keyTime n+(5*j.val+2))) i)) ∧
      ∃ r, Exec P X Y tape twoArrays (initial n) (arrayTime n) r ∧
        ∀ j, j < 1+2*n^2 ∨ 1+3*n^2 ≤ j → z.mem j = r.mem j := by
  obtain ⟨r,first,r0,key,query⟩ := exec_twoArrays P X Y hP tape
  let tail := dropTape tape (arrayTime n)
  obtain ⟨s,setup,s0,s4,s5,mem⟩ := exec_scaleSetup P X Y hP hn tail r r0
  let words := fun j : Fin (n^2) => tape (keyTime n+(5*j.val+2))
  obtain ⟨z,loop,z0,z1,z4,z5,z6,out,rest⟩ := exec_decodeArray P X Y hP hn
    (dropTape tail (scaleTime n)) s words s0 s5 (fun i => by rw [mem]; exact query _ i.isLt)
  have same (j : ℕ) (hj : j < 1+2*n^2 ∨ 1+3*n^2 ≤ j) : z.mem j = r.mem j := by
    rw [rest j hj,mem]
  exact ⟨z,.seq first (.seq setup loop),z0,z1,z4.trans s4,z5,z6,
    fun i hi => (same _ (Or.inl (by omega))).trans (key i hi),
    fun i hi => (same _ (Or.inl (by omega))).trans (query i hi),
    out,r,first,same⟩

/-- The entire second array, including unused query words. -/
noncomputable def allQueryWords (w : Words P n t) (i : Fin (n^2)) :=
  arrayWord P X Y w (1+n^2+i.val)

/-- Exact machine-state specification on every tape. The first sampleLength
destinations agree with the query distribution already used in Claim 3.2.
The other destinations are computed but need not be used. -/
theorem run_decodedArrays (hP : 15 ≤ P.factor) (hn : 4 ≤ n)
    (seg : Segment P 0 (decodedArrays.code 0)) (w : Words P n t) :
    let z := run P X Y (padWords P w) (decodedTime n)
    let r := run P X Y (padWords P w) (arrayTime n)
    z.pc = decodedArrays.size ∧ z.reg 0 = n ∧ z.reg 1 = 1+3*n^2 ∧
    z.reg 4 = sampleLength n ∧ z.reg 5 = scales n ∧ z.reg 6 = n^2 ∧
    (∀ j, j < 1+2*n^2 ∨ 1+3*n^2 ≤ j → z.mem j = r.mem j) ∧
    (∀ p : Cell n, z.mem (1+(indexCell n p).val) = (selectionKeys P X Y w p).val) ∧
    (∀ i : Fin (n^2), z.mem (1+n^2+i.val) = (allQueryWords P X Y w i).val) ∧
    (∀ i : Fin (n^2), z.mem (1+2*n^2+i.val) =
      destination i (decodeQueries (scales n) (allQueryWords P X Y w) i)) ∧
    (∀ i : Fin (sampleLength n), z.mem (1+2*n^2+i.val) =
      destination i (decodeQueries (scales n) (queryWords P X Y w) i)) := by
  let tape := padWords P w
  obtain ⟨z,all,z0,z1,z4,z5,z6,_,query,out,r,arr,same⟩ :=
    exec_decodedArrays P X Y hP hn tape
  have full := all.runFrom_eq seg
  have part := arr.runFrom_eq (decodedArrays_segment seg)
  rw [show (initial n).atPC 0 = start n by rfl,runFrom_start,Nat.zero_add] at full part
  have raw (j : ℕ) (hj : j < 1+2*n^2) : z.mem j = (arrayWord P X Y w j).val := by
    rw [same _ (Or.inl hj)]
    change _ = (run P X Y tape (arrayTime n)).mem j
    rw [part]; rfl
  have eq : allQueryWords P X Y w = fun j : Fin (n^2) => tape (keyTime n+(5*j.val+2)) := by
    funext j
    exact Fin.ext ((raw (1+n^2+j.val) (by omega)).symm.trans (query _ j.isLt))
  rw [← eq] at out
  dsimp only
  rw [full,part]
  refine ⟨rfl,z0,z1,z4,z5,z6,same,?_,?_,out,?_⟩
  · intro p
    exact raw _ (by have := (indexCell n p).isLt; omega)
  · intro i
    exact raw _ (by omega)
  · intro i
    exact out (Fin.castLE (sampleLength_le (by omega : 2 ≤ n)) i)

end XYSort.RAM
end

-- Solutions.ChargedBuckets
section
namespace XYSort.Charged
open Finset
variable {n d s : ℕ} [NeZero d]
theorem group_total (x : Cell n → Fin d) (assign : Cell n → ℕ) (s : ℕ) :
    ∑ k ∈ range (s+1), (group x assign k).card ≤ n^2 := by
  have disjoint : (↑(range (s+1)) : Set ℕ).PairwiseDisjoint (group x assign) := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro p hi hj
    exact ne ((mem_filter.mp hi).2.2.symm.trans (mem_filter.mp hj).2.2)
  rw [← card_biUnion disjoint]
  simpa [Cell,Fintype.card_prod,pow_two] using card_le_univ ((range (s+1)).biUnion (group x assign))

theorem assemble_eq (X Y : Fin n → ℝ) (x : Cell n → Fin d)
    (E : Fin s → Cell n) (assign : Cell n → ℕ) :
    (assemble X Y x E assign).1 = Bucket.assemble x (trueRank X Y) E assign := by
  simp [assemble,Bucket.assemble,List.flatMap_map,part,group,sort_eq,sumCmp_eq]

theorem assemble_cost (X Y : Fin n → ℝ) (x : Cell n → Fin d)
    (E : Fin s → Cell n) (assign : Cell n → ℕ) (m : ℕ)
    (size : ∀ k, (group x assign k).card ≤ m) :
    (assemble X Y x E assign).2 ≤ n^2 * Nat.clog 2 m := by
  have total := Nat.mul_le_mul_right (Nat.clog 2 m) (group_total x assign s)
  rw [sum_mul] at total
  apply le_trans _ total
  simp only [assemble,List.map_map,← List.sum_toFinset _ List.nodup_range,List.toFinset_range]
  apply sum_le_sum
  intro k _
  apply (sort_cost_clog (sumCmp X Y) (group x assign k).toList).trans
  rw [length_toList]
  exact Nat.mul_le_mul_left _ (Nat.clog_mono_right 2 (size k))

variable {x : Cell n → Fin d} {E : Fin s → Cell n}
theorem assemble_checked (X Y : Fin n → ℝ) (mono : StrictMono (trueRank X Y ∘ E))
    (all : ∀ v, x v = 0 ↔ ∃ i, E i = v) (assign : Cell n → ℕ)
    (pass : ∀ p, x p ≠ 0 → Bucket.check (Bucket.enumAnswer (trueRank X Y) E p) s (assign p) = true) :
    (assemble X Y x E assign).1 = bucketOutput x (trueRank X Y) := by
  rw [assemble_eq,Bucket.assemble_eq (trueRank_inj X Y) mono all _ pass]

end XYSort.Charged
end

-- Solutions.ChargedSample
section
namespace XYSort.Charged
open Finset
variable {n d s : ℕ} [NeZero d]
theorem sampleArray_sorted (X Y : Fin n → ℝ) (x : Cell n → Fin d) :
    StrictMono (trueRank X Y ∘ sampleArray X Y x) := by
  intro i j h
  exact List.pairwise_iff_get.mp (sumSort_strict X Y _ (sampleCells_nodup x)) _ _
    ((Fin.cast_lt_cast (sampleSort_length X Y x).symm).mpr h)

theorem sampleArray_all (X Y : Fin n → ℝ) (x : Cell n → Fin d) (p : Cell n) :
    x p = 0 ↔ ∃ i, sampleArray X Y x i = p := by
  have mem : p ∈ (sampleSort X Y x).1 ↔ x p = 0 :=
    (sort_perm _ _).mem_iff.trans (mem_sampleCells x p)
  rw [← mem,List.mem_iff_get]
  exact ⟨fun ⟨i,h⟩ => ⟨Fin.cast (sampleSort_length X Y x) i,h⟩,
    fun ⟨i,h⟩ => ⟨Fin.cast (sampleSort_length X Y x).symm i,h⟩⟩

/-- Choosing the sample length from §3 keeps the number of comparisons
needed to sort the entire sample at most n². -/
theorem sampleSort_cost (hn : 2 ≤ n) (X Y : Fin n → ℝ) (x : Cell n → Fin d)
    (hsize : sampleSize x = sampleLength n) :
    (sampleSort X Y x).2 ≤ n^2 := by
  obtain ⟨he,_,hs,_⟩ := parameter_bounds hn
  have he' : 0 < ell n := by omega
  have hd : 2 * (2 * ell n) ≤ sampleDenom n := by
    rw [sampleDenom,Lpar,← pow_mul]
    have hr := Nat.pow_le_pow_right he' (show 3 ≤ 2*4 by decide)
    have h4 := Nat.pow_le_pow_left he 2
    apply le_trans _ hr
    rw [show (3:ℕ) = 2+1 by decide,pow_succ]
    exact le_trans (show 2 * (2 * ell n) ≤ 2^2 * ell n by omega) (Nat.mul_le_mul_right _ h4)
  apply (sort_cost_clog (sumCmp X Y) (sampleCells x)).trans
  rw [sampleCells_length,hsize]
  apply (Nat.mul_le_mul_left _ hs).trans
  have le : 2 * (sampleLength n * (2 * ell n)) ≤ n^2+1 := by
    rw [mul_left_comm]
    exact (Nat.mul_le_mul_left _ hd).trans (Nat.div_mul_le_self _ _)
  have := Nat.pow_le_pow_left hn 2
  omega

theorem bucket_log (n : ℕ) :
    Nat.clog 2 ((Lpar n)^5) ≤ 20 * (Nat.log 2 (Nat.log 2 n) + 1) := by
  let m := Nat.log 2 n
  let k := Nat.log 2 m
  have h₁ : ell n ≤ m+2 := by
    apply Nat.clog_le_of_le_pow
    have : n < 2^(m+1) := Nat.lt_pow_succ_log_self (by decide) _
    rw [show m+2 = m+1+1 from rfl,pow_succ]
    omega
  have h₂ : ell n ≤ 2^(k+2) := by
    have : m < 2^(k+1) := Nat.lt_pow_succ_log_self (by decide) _
    rw [show k+2 = k+1+1 from rfl,pow_succ]
    omega
  have h : Nat.clog 2 ((Lpar n)^5) ≤ (k+2) * (2*5) := by
    apply Nat.clog_le_of_le_pow
    rw [pow_mul,Lpar,← pow_mul (ell n)]
    exact Nat.pow_le_pow_left h₂ _
  change _ ≤ 20 * (k+1)
  omega

/-- The guesses may be arbitrary. The verified searches and the subsequent
within-bucket sorts always produce the target list. -/
theorem finish_eq (X Y : Fin n → ℝ) (x : Cell n → Fin d) (G : Cell n → Finset (Cell n)) :
    let r := trueRank X Y
    let assign := Bucket.searchAssignment x r (trueRank_inj X Y) (Lpar n) G
    (assemble X Y x (sampleArray X Y x) assign).1 = bucketOutput x r := by
  intro r assign
  have mono := sampleArray_sorted X Y x
  have all := sampleArray_all X Y x
  exact assemble_checked X Y mono all assign (fun p _ =>
    Bucket.searchAssignment_pass (trueRank_inj X Y) mono all (Lpar n) G p)

end XYSort.Charged
end

-- Solutions.ModularBasis
section
namespace XYSort.Blocks
open Finset Matrix
variable {M q n : ℕ} {good P : Finset (Fin M)}
    {g : Fin M → Fin q → ℤ} {α : Fin M → Fin M → ℚ}
/-- An adjugate column annihilating earlier rows annihilates their span. -/
private theorem annihilate_span {p : ℕ} [Fact p.Prime]
    (c : P → Fin q) (a : P → ZMod p) (S : Set (Fin q → ZMod p))
    (hz : ∀ x ∈ S, ∑ k : P, x (c k) * a k = 0)
    (x : Fin q → ZMod p) (hx : x ∈ Submodule.span (ZMod p) S) :
    ∑ k : P, x (c k) * a k = 0 := by
  induction hx using Submodule.span_induction with
  | mem x h => exact hz x h
  | zero => simp
  | add x y _ _ hx hy => simp only [Pi.add_apply,add_mul,sum_add_distrib,hx,hy,add_zero]
  | smul b x _ hx => simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,← mul_sum,hx,mul_zero]

/-- A single nonzero integer controls the entire greedy pivot scan.
Modulo any prime avoiding this integer, the same rows are selected. -/
theorem modular_basis (h : PivotBasis (ratRows g) good P α)
    (hn : 2 ≤ n) (hq : q ≤ n^50)
    (hg : ∀ t ∈ good, ∀ j, (g t j).natAbs ≤ n^50) :
    ∃ z : ℕ, 0 < z ∧ z ≤ 2^(100*q*ell n) ∧
      ∀ p : ℕ, ∀ [Fact p.Prime], ¬ p ∣ z → ∀ t ∈ good,
      t ∈ P ↔ (fun j => (g t j : ZMod p)) ∉ Submodule.span (ZMod p)
        ((fun i j => (g i j : ZMod p)) '' ↑(P.filter fun j => j < t)) := by
  obtain ⟨c,hu,_⟩ := pivot_inverse h
  let U := Matrix.of (fun i j : P => g i (c j))
  have nz : U.det ≠ 0 := by
    have hd : (U.det : ℝ) ≠ 0 := by
      rw [Int.cast_det]
      exact ((isUnit_iff_isUnit_det _).mp hu).ne_zero
    exact fun he => hd (by rw [he,Int.cast_zero])
  have hp : Fintype.card P ≤ q := by rw [Fintype.card_coe]; exact h.size
  have bound := (pivot_height hn hp hq U (fun i j => hg _ (h.subset i.property) (c j))).1
  let V (t : Fin M) (j : P) := ∑ k : P, g t (c k) * U.adjugate k j
  have dual (i j : P) : V i j = if i = j then U.det else 0 := by
    have e := congrArg (fun A : Matrix P P ℤ => A i j) (mul_adjugate U)
    simpa only [U,V,of_apply,mul_apply,Matrix.smul_apply,smul_eq_mul,one_apply,mul_ite,mul_one,mul_zero]
      using e
  refine ⟨U.det.natAbs,Int.natAbs_pos.mpr nz,bound,?_⟩
  intro p inst avoid t ht
  have hd : (U.det : ZMod p) ≠ 0 := by
    rwa [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd,Int.natCast_dvd]
  let row (i : Fin M) (j : Fin q) := (g i j : ZMod p)
  let S := row '' (↑(P.filter fun j => j < t) : Set (Fin M))
  change t ∈ P ↔ row t ∉ Submodule.span (ZMod p) S
  constructor
  · intro htp hm
    let j : P := ⟨t,htp⟩
    have hz : ∀ x ∈ S, ∑ k : P, x (c k) * (U.adjugate k j : ZMod p) = 0 := by
      rintro _ ⟨i,hi,rfl⟩
      obtain ⟨hip,hit⟩ := mem_filter.mp hi
      have ne : (⟨i,hip⟩ : P) ≠ j := fun e => hit.ne (congrArg Subtype.val e)
      have e := dual ⟨i,hip⟩ j
      rw [if_neg ne] at e
      simpa only [V,row,Int.cast_sum,Int.cast_mul,Int.cast_zero] using
        congrArg (Int.cast : ℤ → ZMod p) e
    have bad := annihilate_span c (fun k => (U.adjugate k j : ZMod p)) S hz _ hm
    have e : (V j j : ZMod p) = 0 := by
      simpa only [V,row,Int.cast_sum,Int.cast_mul] using bad
    rw [dual,if_pos rfl] at e
    exact hd e
  · intro hnot
    by_contra htp
    have expansion (i : Fin q) : (g t i : ℚ) = ∑ j : P, α t j * (g j i : ℚ) := by
      rw [sum_coe_sort P (fun j => α t j * (g j i : ℚ))]
      simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,ratRows]
        using congrFun (h.expansion t ht).symm i
    have coeff (j : P) : (V t j : ℚ) = α t j * (U.det : ℚ) := by
      calc
        _ = ∑ i : P, α t i * (V i j : ℚ) := by
          simp only [V,Int.cast_sum,Int.cast_mul,expansion,sum_mul,mul_sum,mul_assoc]
          rw [sum_comm]
        _ = _ := by simp [dual]
    have clear (i : Fin q) : U.det * g t i = ∑ j : P, V t j * g j i := by
      apply (Int.cast_injective (α := ℚ))
      simp only [Int.cast_sum,Int.cast_mul,coeff,expansion,mul_sum]
      exact sum_congr rfl fun j _ => by ring
    have he : (U.det : ZMod p) • row t = ∑ j : P, (V t j : ZMod p) • row j := by
      funext i
      simpa only [row,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,Int.cast_mul,Int.cast_sum] using
        congrArg (Int.cast : ℤ → ZMod p) (clear i)
    have hm : (U.det : ZMod p) • row t ∈ Submodule.span (ZMod p) S := by
      rw [he]
      refine Submodule.sum_mem _ fun j _ => ?_
      by_cases hj : j.val < t
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j.val,mem_filter.mpr
          ⟨j.property,hj⟩,rfl⟩)
      have late : t < j.val :=
        lt_of_le_of_ne (le_of_not_gt hj) (fun e => htp (e.symm ▸ j.property))
      have e := coeff j
      rw [h.causal t j (Or.inr late),zero_mul] at e
      have zero : V t j = 0 := by exact_mod_cast e
      rw [zero,Int.cast_zero,zero_smul]
      exact Submodule.zero_mem _
    apply hnot
    have done := Submodule.smul_mem _ (U.det : ZMod p)⁻¹ hm
    rwa [smul_smul,inv_mul_cancel₀ hd,one_smul] at done

end XYSort.Blocks
end

-- Solutions.PivotTests
section
namespace XYSort
open Finset Module
variable {m q : ℕ} {K : Type} [Field K]
/-- Testing the remaining rows against an orthogonal vector never incorrectly
retains a dependent row. -/
theorem dependent_row_zero (g : Fin m → Fin q → K) (P : Finset (Fin m)) (t : Fin m)
    (h : g t ∈ Submodule.span K (g '' ↑P)) (w : orthogonalRows g P) :
    ∑ i, g t i * w.val i = 0 := by
  obtain ⟨c,hc⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' K).mp h
  have hw : ∀ j ∈ P, ∑ i, g j i * w.val i = 0 := w.property
  have eq (i : Fin q) : g t i = ∑ j ∈ P, c j * g j i := by
    simpa [Finset.sum_apply] using congrFun hc.symm i
  simp_rw [eq,sum_mul,mul_assoc]
  rw [sum_comm]
  apply sum_eq_zero
  intro j hj
  rw [← mul_sum,hw j hj,mul_zero]

/-- A row outside the earlier span admits an orthogonal witness with product one. -/
theorem independent_row_witness (g : Fin m → Fin q → K) (P : Finset (Fin m)) (t : Fin m)
    (h : g t ∉ Submodule.span K (g '' ↑P)) :
    ∃ w : orthogonalRows g P, ∑ i, g t i * w.val i = 1 := by
  let S := Submodule.span K (g '' ↑P)
  obtain ⟨f,hf,ht⟩ := (0 : S →ₗ[K] K).exists_extend_of_notMem h 1
  let e := Pi.basisFun K (Fin q)
  let w (i : Fin q) := f (e i)
  have eq (a : Fin q → K) : ∑ i, a i * w i = f a := by
    simpa [w,e,map_sum] using congrArg f (e.sum_repr a)
  have hw : w ∈ orthogonalRows g P := by
    intro j hj
    have hj' : g j ∈ S := Submodule.subset_span ⟨j,hj,rfl⟩
    exact (eq _).trans (LinearMap.congr_fun hf ⟨g j,hj'⟩)
  exact ⟨⟨w,hw⟩,(eq _).trans ht⟩

private theorem test_count {V : Type} [AddCommGroup V] [Module K V]
    (F : V →ₗ[K] K) (a : V) (ha : F a = 1) (r : ℕ) :
    Nat.card {w : Fin r → V // ∀ i, F (w i) = 0} * (Nat.card K)^r =
      Nat.card (Fin r → V) := by
  let E : (Fin r → V) ≃ {w : Fin r → V // ∀ i, F (w i) = 0} × (Fin r → K) :=
    { toFun := fun w =>
        (⟨fun i => w i - F (w i) • a,fun i => by simp [ha]⟩,fun i => F (w i))
      invFun := fun z i => z.1.val i + z.2 i • a
      left_inv := by
        intro w
        funext i
        simp
      right_inv := by
        intro z
        apply Prod.ext
        · apply Subtype.ext
          funext i
          simp [z.1.property,ha]
        · funext i
          simp [z.1.property,ha] }
  have he := Nat.card_congr E.symm
  rw [Nat.card_prod,Nat.card_fun (α := Fin r) (β := K),Nat.card_eq_fintype_card (α := Fin r),
    Fintype.card_fin] at he
  exact he

/-- §5.2. Over a finite field of size p, the probability that all r independent
uniform orthogonal tests miss a fixed new pivot is exactly p^(-r). -/
theorem orthogonal_test_count [Finite K] (g : Fin m → Fin q → K)
    (P : Finset (Fin m)) (t : Fin m)
    (h : g t ∉ Submodule.span K (g '' ↑P)) (r : ℕ) :
    Nat.card {w : Fin r → orthogonalRows g P // ∀ j, ∑ i, g t i * (w j).val i = 0} *
      (Nat.card K)^r = Nat.card (Fin r → orthogonalRows g P) := by
  obtain ⟨w,hw⟩ := independent_row_witness g P t h
  exact test_count ((rowTest (g t)).comp (orthogonalRows g P).subtype) w hw r

end XYSort
end

-- Solutions.PivotScan
section
namespace XYSort
open Finset
open scoped Classical
variable {M q : ℕ} {K : Type} [Field K]
/-- It suffices to test successfully at the true pivot prefixes.
Dependent rows give zero for every choice of the orthogonal tests. -/
theorem pivotScan_ok [Fintype K] (g : Fin M → Fin q → K) (good P : Finset (Fin M)) (hp : P ⊆ good)
    (h : ∀ t ∈ good, t ∈ P ↔ g t ∉ Submodule.span K (g '' ↑(P.filter fun j => j < t)))
    (x : (S : Finset (Fin M)) → Fin 20 → orthogonalRows g S)
    (ok : ∀ t ∈ P, ∃ r, (∑ i, g t i * (x (P.filter fun j => j < t) r).val i) ≠ 0) :
    pivotScan g good x = P := by
  have step (j : Fin M) :
      (j ∈ good ∧ ∃ r, (∑ i, g j i * (x (P.filter fun k => k < j) r).val i) ≠ 0) ↔
        j ∈ P := by
    refine ⟨?_,fun hj => ⟨hp hj,ok j hj⟩⟩
    rintro ⟨hj,r,hr⟩
    exact (h j hj).mpr fun hs => hr (dependent_row_zero g _ j hs _)
  have hprefix (t : ℕ) (ht : t ≤ M) :
      pivotPrefix g good x t = P.filter fun j => j.val < t := by
    induction t with
    | zero => simp [pivotPrefix]
    | succ t ih =>
      have lt : t < M := ht
      let j : Fin M := ⟨t,lt⟩
      have ih' : pivotPrefix g good x t = P.filter fun k => k < j := ih lt.le
      rw [pivotPrefix,ih',dif_pos lt]
      dsimp only
      rw [if_congr (step j) rfl rfl]
      split <;> rename_i hj <;> ext k <;> simp only [mem_insert,mem_filter] <;>
        by_cases hk : k = j
      all_goals simp [hk,hj,j,Fin.lt_def]
      all_goals
        have hne : k.val ≠ t := fun e => hk (Fin.ext e)
        omega
  exact (hprefix M le_rfl).trans (filter_true_of_mem fun j _ => j.isLt)

end XYSort
end

-- Solutions.PivotTestTape
section
namespace XYSort
open Finset
open scoped Classical
variable {M q : ℕ} {K : Type} [Field K]
def Miss (g : Fin M → Fin q → K) (P : Finset (Fin M)) (x : TestTape g) : Prop :=
  ∃ t ∈ P, ∀ r, (∑ i, g t i * (x (P.filter fun j => j < t) r).val i) = 0

/-- Splitting off one coordinate preserves the fraction of successful inputs
for any event determined solely by that coordinate. -/
private theorem coordinate_count {ι : Type} [Fintype ι] [DecidableEq ι]
    (X : ι → Type) [∀ j, Fintype (X j)] (i : ι) (p : X i → Prop) [DecidablePred p]
    (d : ℕ) (h : Nat.card {w // p w} * d = Nat.card (X i)) :
    (univ.filter fun x : ∀ j, X j => p (x i)).card * d =
      Fintype.card (∀ j, X j) := by
  let e := Equiv.piSplitAt i X
  let f := (e.subtypeEquiv (p := fun x => p (x i)) (q := fun z => p z.1)
    (fun _ => Iff.rfl)).trans Equiv.prodSubtypeFstEquivSubtypeProd
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    Nat.card_congr f, Nat.card_congr e, Nat.card_prod, Nat.card_prod, mul_right_comm, h]

/-- On the full tape, a missed pivot must occur at one of the true prefixes.
The union bound needs no independence between the prefix failure events. -/
theorem miss_bound [Fintype K] (g : Fin M → Fin q → K) (P : Finset (Fin M))
    (indep : ∀ t ∈ P, g t ∉ Submodule.span K (g '' ↑(P.filter fun j => j < t))) :
    ((univ.filter (Miss g P)).card:ℝ) / Fintype.card (TestTape g) ≤
      (P.card:ℝ) / (Fintype.card K:ℝ)^20 := by
  let bad := fun t => univ.filter fun x : TestTape g =>
    ∀ r, (∑ i, g t i * (x (P.filter fun j => j < t) r).val i) = 0
  have one (t) (ht : t ∈ P) :
      (bad t).card * (Fintype.card K)^20 = Fintype.card (TestTape g) := by
    have h := orthogonal_test_count g (P.filter fun j => j < t) t (indep t ht) 20
    rw [Nat.card_eq_fintype_card (α := K)] at h
    exact coordinate_count (fun S => Fin 20 → orthogonalRows g S)
      (P.filter fun j => j < t) (fun w => ∀ r, (∑ i, g t i * (w r).val i) = 0) _ h
  have sub : univ.filter (Miss g P) ⊆ P.biUnion bad := by
    intro x hx
    obtain ⟨hu,t,ht,hmiss⟩ := mem_filter.mp hx
    exact mem_biUnion.mpr ⟨t,ht,mem_filter.mpr ⟨hu,hmiss⟩⟩
  have bound : (univ.filter (Miss g P)).card * (Fintype.card K)^20 ≤
      P.card * Fintype.card (TestTape g) := by
    calc
      _ ≤ (∑ t ∈ P, (bad t).card) * (Fintype.card K)^20 :=
        Nat.mul_le_mul_right _ ((card_le_card sub).trans card_biUnion_le)
      _ = ∑ _t ∈ P, Fintype.card (TestTape g) := by rw [sum_mul]; exact sum_congr rfl one
      _ = _ := by simp
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)
    (pow_pos (Nat.cast_pos.mpr Fintype.card_pos) _)]
  exact_mod_cast bound

end XYSort
end

-- Solutions.PivotExperiment
section
namespace XYSort.Pivot
open Finset Blocks PrefixHash
open scoped Classical
noncomputable section
variable {n M q : ℕ} {good P : Finset (Fin M)}
    {g : Fin M → Fin q → ℤ} {α : Fin M → Fin M → ℚ}
theorem trial_bound [Nonempty (Prime n)] (h : PivotBasis (ratRows g) good P α)
    (hn : 2 ≤ n) (hq : q ≤ n^50)
    (hg : ∀ t ∈ good, ∀ j, (g t j).natAbs ≤ n^50) :
    ((univ.filter (fun w : Draw n g => trial good w ≠ P)).card:ℝ) /
      Fintype.card (Draw n g) ≤
      ((100*q*ell n+1:ℕ):ℝ) / (primes n).card + (q:ℝ)/(n:ℝ)^20 := by
  obtain ⟨z,hz,sz,ok⟩ := modular_basis h hn hq hg
  let bad := univ.filter fun p : Prime n => p.val ∣ z
  have exc : bad.card ≤ 100*q*ell n+1 := by
    have v : z < 2^(100*q*ell n+1) := sz.trans_lt
      (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
    apply le_trans _ (prime_factor_count hz v)
    apply card_le_card_of_injOn (fun p : Prime n => p.val)
    · intro p hp
      exact Nat.mem_primeFactors.mpr ⟨primes_prime _ p.property,(mem_filter.mp hp).2,hz.ne'⟩
    · exact Subtype.val_injective.injOn
  have goodrate (p : Prime n) (hp : p ∉ bad) :
      ((univ.filter fun w => scan g good p w ≠ P).card:ℝ) /
      Fintype.card (TestTape (reduced g p)) ≤ (q:ℝ)/(n:ℝ)^20 := by
    have he := ok p.val (fun h => hp (mem_filter.mpr ⟨mem_univ _,h⟩))
    have sub : (univ.filter fun w => scan g good p w ≠ P) ⊆
        univ.filter (Miss (reduced g p) P) := by
      intro w hw
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      by_contra no
      apply (mem_filter.mp hw).2
      apply pivotScan_ok _ _ _ h.subset he w
      intro t ht
      by_contra! hall
      exact no ⟨t,ht,hall⟩
    have prob := miss_bound (reduced g p) P (fun t ht => (he t (h.subset ht)).mp ht)
    rw [ZMod.card] at prob
    apply le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card sub)) (by positivity))
    apply prob.trans
    have pn : n ≤ p.val := (mem_Icc.mp (mem_filter.mp p.property).1).1
    have pos : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
    apply (div_le_div_of_nonneg_right (Nat.cast_le.mpr h.size) (by positivity)).trans
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ pos.le (Nat.cast_le.mpr pn) _)
  have mix := random_fiber (scan (n:=n) g good) P bad (by positivity) goodrate
  rw [Fintype.card_coe] at mix
  exact mix.trans (add_le_add (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr exc) (by positivity)) le_rfl)

end
end XYSort.Pivot
end

-- Solutions.PivotMajority
section
namespace XYSort
open Finset
variable {α : Type} [DecidableEq α]
theorem majority40_eq_some_iff (f : Fin 40 → α) (a : α) :
    majority40 f = some a ↔ (univ.filter (fun i => f i ≠ a)).card < 20 := by
  have total := card_filter_add_card_filter_not (s := univ) (fun i => f i = a)
  rw [card_univ,Fintype.card_fin] at total
  change (univ.filter (fun i => f i = a)).card + (univ.filter (fun i => f i ≠ a)).card = 40 at total
  constructor
  · intro h
    unfold majority40 at h
    have good := List.find?_some h
    simp only [decide_eq_true_eq] at good
    omega
  · intro h
    have good : 20 < (univ.filter (fun i => f i = a)).card := by omega
    cases eq : majority40 f with
    | none =>
      obtain ⟨i,hi⟩ := card_pos.mp (Nat.zero_lt_of_lt good)
      have mem : a ∈ List.ofFn f := List.mem_ofFn.mpr ⟨i,(mem_filter.mp hi).2⟩
      exact (List.find?_eq_none.mp eq a mem (decide_eq_true good)).elim
    | some b =>
      unfold majority40 at eq
      have hb := List.find?_some eq
      simp only [decide_eq_true_eq] at hb
      by_cases he : b = a
      · rw [he]
      have sub : univ.filter (fun i => f i = b) ⊆ univ.filter (fun i => f i ≠ a) := by
        intro i hi
        exact mem_filter.mpr ⟨mem_univ _,fun ha => he ((mem_filter.mp hi).2.symm.trans ha)⟩
      exact (not_lt.mpr (card_le_card sub) (h.trans hb)).elim

variable {Ω : Type} [Fintype Ω] [Nonempty Ω]
omit [Nonempty Ω] in
private theorem half_fail_count {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (hι : Fintype.card ι = 2*k) (f : Ω → α) (correct : α)
    (fail : Finset (ι → Ω))
    (prop : ∀ x ∈ fail, k ≤ (univ.filter (fun i => f (x i) ≠ correct)).card) :
    fail.card ≤ 2^(2*k) * ((univ.filter (fun i => f i ≠ correct)).card^k * (Fintype.card Ω)^k) := by
  classical
  let B := univ.filter (fun i => f i ≠ correct)
  let S := (univ : Finset ι).powersetCard k
  let E := fun T : Finset ι =>
    Fintype.piFinset (fun i => if i ∈ T then B else univ)
  have sub : fail ⊆ S.biUnion E := by
    intro x hx
    obtain ⟨T,ht,size⟩ := exists_subset_card_eq (prop x hx)
    refine mem_biUnion.mpr ⟨T,mem_powersetCard.mpr ⟨subset_univ _,size⟩,
      Fintype.mem_piFinset.mpr fun i => ?_⟩
    split
    · rename_i hi
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (ht hi)).2⟩
    · exact mem_univ _
  have cardE (T) (ht : T ∈ S) : (E T).card = B.card^k * (Fintype.card Ω)^k := by
    have ht' := (mem_powersetCard.mp ht).2
    have total := card_filter_add_card_filter_not (s := univ) (fun i => i ∈ T)
    rw [filter_mem_eq_inter,univ_inter,ht',card_univ,hι] at total
    have hc : (univ.filter (fun i => i ∉ T)).card = k := by omega
    unfold E
    rw [Fintype.card_piFinset]
    simp only [apply_ite Finset.card,card_univ]
    rw [prod_ite,prod_const,prod_const,filter_mem_eq_inter,univ_inter,ht',hc]
  have cardS : S.card ≤ 2^(2*k) := by
    have t : S ⊆ (univ : Finset ι).powerset :=
      fun T _ => mem_powerset.mpr (subset_univ T)
    simpa only [card_powerset,card_univ,hι] using card_le_card t
  apply ((card_le_card sub).trans card_biUnion_le).trans
  rw [sum_congr rfl cardE,sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ cardS

theorem majority40_bound (f : Ω → α) (correct : α) :
    let r := ((univ.filter (fun i => f i ≠ correct)).card : ℝ) / Fintype.card Ω
    ((univ.filter (fun x : Fin 40 → Ω => majority40 (f ∘ x) ≠ some correct)).card : ℝ) /
      Fintype.card (Fin 40 → Ω) ≤ 2^40 * r^20 := by
  classical
  let B := univ.filter (fun i => f i ≠ correct)
  let fail := univ.filter (fun x : Fin 40 → Ω => majority40 (f ∘ x) ≠ some correct)
  have count : fail.card ≤ 2^40 * (B.card^20 * (Fintype.card Ω)^20) := by
    apply half_fail_count (k := 20) (Fintype.card_fin 40) f correct fail
    intro x hx
    exact le_of_not_gt (mt (majority40_eq_some_iff (f ∘ x) correct).mpr (mem_filter.mp hx).2)
  have hp : 0 < (Fintype.card Ω:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  change (fail.card : ℝ) / Fintype.card (Fin 40 → Ω) ≤
    2^40 * ((B.card:ℝ) / Fintype.card Ω)^20
  apply (div_le_div_of_nonneg_right (Nat.cast_le.mpr count) (Nat.cast_nonneg _)).trans
  rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,
    Nat.cast_pow,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,div_pow,mul_div_assoc]
  rw [show (Fintype.card Ω:ℝ)^40 = (Fintype.card Ω:ℝ)^20 * (Fintype.card Ω:ℝ)^20
      from pow_add _ 20 20,mul_div_mul_right _ _ (pow_ne_zero _ hp.ne')]

end XYSort
end

-- Solutions.PivotProbability
section
namespace XYSort.Cross
open Filter Finset PrefixHash
private theorem root_sixteenth {n p : ℕ} (hn : 65536 ≤ n) (hp : 32 ≤ p) :
    rootCeil n p ^ 16 ≤ n := by
  have ht := (rootCeil_bounds (by omega : 16 ≤ n) (by omega : 8 ≤ p)).2.2.1
  by_cases h : rootCeil n p ≤ 2
  · exact (Nat.pow_le_pow_left h 16).trans hn
  have e : 2 ≤ rootCeil n p - 1 := by omega
  calc
    _ ≤ (2*(rootCeil n p - 1))^16 := Nat.pow_le_pow_left (by omega) _
    _ ≤ ((rootCeil n p - 1)*(rootCeil n p - 1))^16 :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_right _ e) _
    _ = (rootCeil n p - 1)^32 := by ring
    _ ≤ _ := (Nat.pow_le_pow_right (by omega) hp).trans ht.le

/-- Both classes of retained inputs fit in half the n^(3/4) budget.
Taking integer powers avoids any loss from rounding the sample size. -/
theorem source_fourth : ∀ᶠ n : ℕ in atTop, (sourceLimit n)^4 ≤ n^3 := by
  filter_upwards [eventually_ge_atTop 65536, eventually_polylog (320^8*4^4) 16 (by positivity),
    eventually_polylog (32^4) 4 (by positivity)] with n hn hp hs
  have he : 0 < ell n := Nat.clog_pos (by decide) (by omega : 1 < 2*n)
  have hc := clog_four n
  have hl : Nat.log 2 (4*n) ≤ 2*ell n := (Nat.log_le_clog 2 (4*n)).trans (by omega)
  have hr : roundCount n ≤ 5*ell n := by unfold roundCount; omega
  obtain ⟨hr1, _, hr2⟩ := lightR_range (show 0 < n by omega)
  have vol : (2*volumeLimit n)^4 ≤ n^3 := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    unfold volumeLimit
    calc
      _ ≤ ((2*(32*(5*ell n)*ell n*lightR n*(Hpar n)^2))^4)^2 :=
        Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.mul_le_mul_left _
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hr))))) _) _
      _ = (320^8*(ell n)^16)*((lightR n)^2)^4*(Hpar n)^16 := by ring
      _ ≤ (320^8*(ell n)^16)*(4*n)^4*n :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr2 _)) (root_sixteenth hn (by decide : 32 ≤ 1000))
      _ = ((320^8*4^4)*(ell n)^16)*n^5 := by ring
      _ ≤ n*n^5 := Nat.mul_le_mul_right _ hp
      _ = _ := by ring
  let t := 8*n*Nat.log 2 (4*n) / lightR n
  have big : (2*t)^4 ≤ n^3 := by
    have ht : t*lightR n ≤ 8*n*(2*ell n) :=
      (Nat.div_mul_le_self _ _).trans (Nat.mul_le_mul_left _ hl)
    have hpos : 0 < lightR n := Nat.succ_pos _
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (lightR n)^4)
    calc
      _ = (2*(t*lightR n))^4 := by ring
      _ ≤ (2*(8*n*(2*ell n)))^4 := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ ht) _
      _ = (32^4*(ell n)^4)*n^4 := by ring
      _ ≤ n*n^4 := Nat.mul_le_mul_right _ hs
      _ = n^3*n^2 := by ring
      _ ≤ n^3*((lightR n)^2)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr1 _)
      _ = _ := by ring
  change (volumeLimit n + t)^4 ≤ _
  rcases le_total (volumeLimit n) t with h | h
  · exact (Nat.pow_le_pow_left (by omega : volumeLimit n + t ≤ 2*t) _).trans big
  · exact (Nat.pow_le_pow_left (by omega : volumeLimit n + t ≤ 2*volumeLimit n) _).trans vol

private theorem pivot_numeric {n q P : ℕ} (hn : 0 < n) (he : 0 < ell n)
    (hq : q^4 ≤ n^3) (hp : n^3 ≤ (12 * ell n * P)^2)
    (hl : (4*102*12)^4 * (ell n)^8 ≤ n) :
    2^40 * (100*q*ell n + 1 + q)^20 * n^10 ≤ P^20 := by
  let r := max q 1
  have hr : r^4 ≤ n^3 := by
    rcases max_choice q 1 with h|h
    · simpa only [r,h] using hq
    · simpa only [r,h,one_pow] using (Nat.one_le_pow 3 n hn)
  have hb : 100*q*ell n + 1 + q ≤ 102*r*ell n := by
    have h₁ : q ≤ r := le_max_left _ _
    have h₂ : 1 ≤ r := le_max_right _ _
    have h₃ := Nat.le_mul_of_pos_right r he
    have h₄ := Nat.mul_le_mul_right (ell n) h₁
    rw [Nat.mul_assoc,Nat.mul_assoc]
    omega
  have hfour : (4*(100*q*ell n + 1 + q))^4 * n^2 ≤ P^4 := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (12*ell n)^4)
    calc
      _ ≤ (12*ell n)^4 * ((4*(102*r*ell n))^4*n^2) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
          (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hb) _))
      _ = ((4*102*12)^4 * (ell n)^8) * r^4 * n^2 := by ring
      _ ≤ n * n^3 * n^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul hl hr)
      _ = (n^3)^2 := by ring
      _ ≤ ((12*ell n*P)^2)^2 := Nat.pow_le_pow_left hp _
      _ = _ := by ring
  calc
    _ = ((4*(100*q*ell n + 1 + q))^4 * n^2)^5 := by
      rw [mul_pow,← pow_mul,← pow_mul,mul_pow]; rfl
    _ ≤ (P^4)^5 := Nat.pow_le_pow_left hfour _
    _ = _ := by rw [← pow_mul]

/-- With forty independent trials, the contribution from twenty or more
bad pivot trials is at most n⁻¹⁰, uniformly in the retained source count. -/
theorem pivot_probability : ∀ᶠ n : ℕ in atTop, ∀ q ≤ sourceLimit n,
    (2:ℝ)^40 * (((100*q*ell n+1:ℕ):ℝ) / (primes n).card + (q:ℝ) / (n:ℝ)^20)^20 ≤
      1 / (n:ℝ)^10 := by
  filter_upwards [eventually_ge_atTop 2,source_fourth,eventually_prime_list_lower,
    eventually_primes_nonempty,eventually_polylog ((4*102*12)^4) 8 (by positivity)]
    with n hn hs hp hpr hl
  intro q hq
  have hn' : 0 < n := by omega
  have he : 0 < ell n := Nat.clog_pos (by decide) (by omega)
  have hP := card_pos.mpr hpr
  have hc : (primes n).card ≤ n^20 := by
    apply (card_filter_le _ _).trans
    rw [Nat.card_Icc]
    have hsqrt := Nat.sqrt_le_self (n^3)
    have hpow : n^3 ≤ n^20 := Nat.pow_le_pow_right hn' (by decide)
    omega
  have h := pivot_numeric hn' he ((Nat.pow_le_pow_left hq 4).trans hs) hp hl
  have hdiv : (q:ℝ) / (n:ℝ)^20 ≤ (q:ℝ) / (primes n).card :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast hc)
  apply le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (add_le_add_right hdiv _) 20) (by positivity))
  rw [← add_div,div_pow,← mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [one_mul]
  exact_mod_cast h

end XYSort.Cross
end

-- Solutions.PivotStage
section
namespace XYSort
open Finset Filter Blocks Signed
open scoped Classical
set_option synthInstance.maxSize 512
namespace Pivot
noncomputable section
variable {n M q : ℕ} {g : Fin M → Fin q → ℤ}
theorem find_pivots :
    ∀ᶠ n : ℕ in atTop, ∀ {M q : ℕ} {good P : Finset (Fin M)}
      {g : Fin M → Fin q → ℤ} {α : Fin M → Fin M → ℚ},
      PivotBasis (ratRows g) good P α → q ≤ Cross.sourceLimit n →
      (∀ t ∈ good, ∀ j, (g t j).natAbs ≤ n^50) → Accurate n g good P := by
  filter_upwards [Cross.pivot_probability,PrefixHash.eventually_primes_nonempty,
    Cross.source_two_le,eventually_ge_atTop 2] with n bound nonempty size hn
  intro M q good P g α h hq hg
  obtain ⟨p,hp⟩ := nonempty
  let _ : Nonempty (Prime n) := ⟨⟨p,hp⟩⟩
  have dim : q ≤ n^50 := calc
    _ ≤ 2*n := hq.trans size
    _ ≤ n^2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ hn
    _ ≤ n^50 := Nat.pow_le_pow_right (by omega) (by decide)
  have one := trial_bound h hn dim hg
  refine ⟨inferInstance,?_⟩
  apply (majority40_bound (trial (n:=n) (g:=g) good) P).trans
  apply le_trans _ (bound q hq)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) one _) (by positivity)

end
end Pivot
namespace Cross
theorem pivot_recovery :
    ∀ᶠ n : ℕ in atTop, ∀ {M K : ℕ} {P Q : Fin M → IndexPair n} {X : RoundTape n}
      {D : HeavyData n M K} {F : Family M}, Encoded P Q X D F → PivotRecovery P Q X D F := by
  filter_upwards [Pivot.find_pivots,eventually_ge_atTop 4096] with n solve hn
  rintro M K P Q X D F ⟨good,G,Φ,sys,A,h,plan⟩
  exact ⟨good,G,Φ,sys,A,h,plan,solve h.basis sys.inputCount.le (plan_sizes hn sys.size sys.mass).1⟩

end Cross
end XYSort
end

-- Solutions.WordCollision
section
namespace XYSort
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {B d : ℕ}
namespace Collision
def same (B : ℕ) (p : V × V) : Finset (V → Fin B) :=
  univ.filter fun w => p.1 ≠ p.2 ∧ w p.1 = w p.2

/-- In a collision the second entry determines the first. Replacing the
first by a fresh word therefore gives an injection into all tapes. -/
theorem same_count (B : ℕ) (p : V × V) :
    (same B p).card * B ≤ Fintype.card (V → Fin B) := by
  let T := same B p ×ˢ (univ : Finset (Fin B))
  let f := fun z : (V → Fin B) × Fin B => Function.update z.1 p.1 z.2
  have h : T.card ≤ (univ : Finset (V → Fin B)).card := by
    apply card_le_card_of_injOn f (fun _ _ => mem_univ _)
    rintro ⟨x,b⟩ hx ⟨y,c⟩ hy he
    obtain ⟨ne,hx'⟩ := (mem_filter.mp (mem_product.mp hx).1).2
    obtain ⟨_,hy'⟩ := (mem_filter.mp (mem_product.mp hy).1).2
    change Function.update x p.1 b = Function.update y p.1 c at he
    have other (i : V) (hi : i ≠ p.1) : x i = y i := by
      simpa [hi] using congrFun he i
    apply Prod.ext
    · funext i
      by_cases hi : i = p.1
      · subst i; exact hx'.trans ((other p.2 ne.symm).trans hy'.symm)
      · exact other i hi
    · simpa using congrFun he p.1
  simpa only [T,card_product,card_univ,Fintype.card_fin] using h

theorem count (V : Type) [Fintype V] [DecidableEq V] (B : ℕ) :
    (univ.filter fun w : V → Fin B => ¬ Function.Injective w).card * B ≤
      (Fintype.card V)^2 * Fintype.card (V → Fin B) := by
  have sub : (univ.filter fun w : V → Fin B => ¬ Function.Injective w) ⊆
      univ.biUnion (same B (V:=V)) := by
    intro w hw
    have h := (mem_filter.mp hw).2
    unfold Function.Injective at h
    push Not at h
    obtain ⟨i,j,he,hne⟩ := h
    exact mem_biUnion.mpr ⟨(i,j),mem_univ _,mem_filter.mpr ⟨mem_univ _,hne,he⟩⟩
  calc
    _ ≤ (∑ p : V × V, (same B p).card) * B :=
      Nat.mul_le_mul_right _ ((card_le_card sub).trans card_biUnion_le)
    _ = ∑ p : V × V, (same B p).card * B := sum_mul _ _ _
    _ ≤ ∑ _p : V × V, Fintype.card (V → Fin B) := sum_le_sum fun p _ => same_count _ p
    _ = _ := by simp [Fintype.card_prod,pow_two]

end Collision
/-- Simultaneous birthday bound for independent uniform words.
The bound remains valid for empty and singleton index sets. -/
theorem word_collision (hb : 0 < B) :
    ((univ.filter fun w : V → Fin B => ¬ Function.Injective w).card : ℝ) /
      Fintype.card (V → Fin B) ≤ (Fintype.card V:ℝ)^2 / B := by
  have words : (0:ℝ) < Fintype.card (V → Fin B) := by
    rw [Fintype.card_fun,Fintype.card_fin]; positivity
  apply (div_le_div_iff₀ words (Nat.cast_pos.mpr hb)).mpr
  exact_mod_cast Collision.count V B

variable [NeZero d]
/-- A permutation carrying U to W carries their tape events to each other. -/
private theorem permute_subset_le (d : ℕ) [NeZero d]
    (U W : Finset V) (h : U.card = W.card) :
    (univ.filter (fun x : V → Fin d => (univ.filter fun v => x v = 0) = U)).card ≤
    (univ.filter (fun x : V → Fin d => (univ.filter fun v => x v = 0) = W)).card := by
  obtain ⟨e,he⟩ := Equiv.Perm.exists_map_finset_eq U W h
  apply card_le_card_of_injOn (fun x => x ∘ e.symm)
  · intro x hx
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [← he,← (mem_filter.mp hx).2]
    ext v
    constructor
    · intro hv
      exact mem_map.mpr ⟨e.symm v,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2⟩,
        e.apply_symm_apply v⟩
    · intro hv
      obtain ⟨u,hu,rfl⟩ := mem_map.mp hv
      exact mem_filter.mpr ⟨mem_univ _,by simpa using (mem_filter.mp hu).2⟩
  · intro x _ y _ hxy
    funext v
    simpa using congrFun hxy (e v)

theorem equiprobable_subsets (U W : Finset V) (h : U.card = W.card) :
    (univ.filter (fun x : V → Fin d => (univ.filter fun v => x v = 0) = U)).card =
    (univ.filter (fun x : V → Fin d => (univ.filter fun v => x v = 0) = W)).card :=
  le_antisymm (permute_subset_le d U W h) (permute_subset_le d W U h.symm)

end XYSort
end

-- Solutions.UniformSubset
section
namespace XYSort
open Finset
variable {X W J Y : Type} [DecidableEq J] [DecidableEq Y] [Fintype Y]
/-- Two finite experiments with constant fiber sizes induce the same
distribution on their common set of outcomes. -/
private theorem uniform_transfer (U : Finset X) (T : Finset W) (R : Finset J)
    (f : X → J) (g : W → J)
    (hf : ∀ x ∈ U, f x ∈ R) (hg : ∀ w ∈ T, g w ∈ R)
    (fu : ∀ i ∈ R, ∀ j ∈ R, (U.filter fun x => f x = i).card = (U.filter fun x => f x = j).card)
    (gu : ∀ i ∈ R, ∀ j ∈ R, (T.filter fun w => g w = i).card = (T.filter fun w => g w = j).card)
    (pos : U.Nonempty) (bad : Finset X) :
    ∃ E ⊆ T, E.card * U.card ≤ bad.card * T.card ∧
      ∀ w ∈ T, w ∉ E → ∃ x ∈ U, f x = g w ∧ x ∉ bad := by
  classical
  obtain ⟨x,hx⟩ := pos
  let y := f x
  have hy := hf x hx
  let A := R.filter fun j => ∀ x ∈ U, f x = j → x ∈ bad
  let m := (U.filter fun x => f x = y).card
  let k := (T.filter fun w => g w = y).card
  have sub : A ⊆ R := filter_subset _ _
  have left : U.card = R.card * m := by
    rw [card_eq_sum_card_fiberwise (f := f) (t := R) (fun z hz => hf z hz)]
    exact (sum_congr rfl (fun i hi => fu i hi y hy)).trans (by simp [m])
  have right : T.card = R.card * k := by
    rw [card_eq_sum_card_fiberwise (f := g) (t := R) (fun z hz => hg z hz)]
    exact (sum_congr rfl (fun i hi => gu i hi y hy)).trans (by simp [k])
  have small : A.card * m ≤ bad.card := by
    have count : (U.filter fun x => f x ∈ A).card = A.card * m := by
      rw [← sum_card_fiberwise_eq_card_filter]
      exact (sum_congr rfl (fun i hi => fu i (sub hi) y hy)).trans (by simp [m])
    rw [← count]
    apply card_le_card
    intro a ha
    obtain ⟨hu,hm⟩ := mem_filter.mp ha
    exact (mem_filter.mp hm).2 a hu rfl
  refine ⟨T.filter fun w => g w ∈ A,filter_subset _ _,?_,?_⟩
  · have count : (T.filter fun w => g w ∈ A).card = A.card * k := by
      rw [← sum_card_fiberwise_eq_card_filter]
      exact (sum_congr rfl (fun i hi => gu i (sub hi) y hy)).trans (by simp [k])
    rw [count,left,right]
    exact (show A.card * k * (R.card * m) = A.card * m * (R.card * k) by ring).trans_le
      (Nat.mul_le_mul_right _ small)
  intro w hw hn
  by_contra! h
  exact hn (mem_filter.mpr ⟨hw,mem_filter.mpr ⟨hg w hw,h⟩⟩)

private theorem prod_fiber (U : Finset X) (f : X → J) (i : J) (y : Y) :
    ((U ×ˢ univ).filter fun p => (f p.1,p.2) = (i,y)).card =
      (U.filter fun x => f x = i).card := by
  have eq : ((U ×ˢ (univ : Finset Y)).filter fun p => (f p.1,p.2) = (i,y)) =
      (U.filter fun x => f x = i) ×ˢ ({y} : Finset Y) := by
    ext p
    simp only [mem_filter,mem_product,mem_univ,and_true,mem_singleton,Prod.mk.injEq,and_assoc]
  rw [eq,card_product,card_singleton,mul_one]

variable {n d B : ℕ} [NeZero d] [Nonempty Y]
/-- Use the s smallest keys when all n² independent words differ. Any
good labeling of that same subset suffices. This transfers the *joint*
failure event, including queries chosen on the sorted sample. -/
theorem random_subset_transfer (hb : 0 < B) (hd : 2 ≤ d)
    (pos : (samples n d).Nonempty)
    (bad : Finset ((Cell n → Fin d) × Y)) :
    let Ω := samples n d
    let s := (n^2+1)/d
    ∃ E : Finset ((Cell n → Fin B) × Y),
      (E.card:ℝ) / Fintype.card ((Cell n → Fin B) × Y) ≤
        (bad.card:ℝ) / ((Ω.card:ℝ) * Fintype.card Y) + (n:ℝ)^4/B ∧
      ∀ w y, (w,y) ∉ E → Function.Injective w ∧
        ∃ x ∈ Ω, chosenCells x = firstWords s w ∧ (x,y) ∉ bad := by
  intro Ω s
  let U := univ.filter fun w : Cell n → Fin B => Function.Injective w
  let C := univ.filter fun w : Cell n → Fin B => ¬Function.Injective w
  let R := (univ : Finset (Cell n)).powersetCard s
  let f := fun p : (Cell n → Fin d) × Y => (chosenCells p.1,p.2)
  let g := fun p : (Cell n → Fin B) × Y => (firstWords s p.1,p.2)
  have size : Fintype.card (Cell n) = n^2 := by simp [Cell,Fintype.card_prod,pow_two]
  have hs : s ≤ Fintype.card (Cell n) := by
    rw [size]
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega : 0 < d)).mpr
      (lt_mul_of_one_lt_right (by positivity) hd))
  have hf : ∀ p ∈ Ω ×ˢ univ, f p ∈ R ×ˢ univ := by
    intro p hp
    exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,(mem_filter.mp
      (mem_product.mp hp).1).2⟩,mem_univ _⟩
  have hg : ∀ p ∈ U ×ˢ univ, g p ∈ R ×ˢ univ := by
    intro p hp
    exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,
      firstWords_card _ hs (mem_filter.mp (mem_product.mp hp).1).2⟩,mem_univ _⟩
  have labels (I : Finset (Cell n)) (hI : I ∈ R) :
      Ω.filter (fun x => chosenCells x = I) =
        univ.filter (fun x : Cell n → Fin d => chosenCells x = I) := by
    ext x
    simp only [Ω,samples,mem_filter,mem_univ,true_and,and_iff_right_iff_imp]
    intro hx
    change (chosenCells x).card = s
    rw [hx]; exact (mem_powersetCard.mp hI).2
  have pos' : (Ω ×ˢ (univ : Finset Y)).Nonempty := pos.product univ_nonempty
  have eqs := uniform_transfer (Ω ×ˢ univ) (U ×ˢ univ) (R ×ˢ univ) f g hf hg
  have aux := eqs (by
    rintro ⟨i,y⟩ hi ⟨j,z⟩ hj
    have hi' := (mem_product.mp hi).1
    have hj' := (mem_product.mp hj).1
    unfold f
    rw [prod_fiber,prod_fiber,labels _ hi',labels _ hj']
    exact equiprobable_subsets (d := d) i j ((mem_powersetCard.mp hi').2.trans
      (mem_powersetCard.mp hj').2.symm)) (by
    rintro ⟨i,y⟩ hi ⟨j,z⟩ hj
    unfold g
    rw [prod_fiber,prod_fiber]
    simp only [U,filter_filter]
    exact firstWords_uniform B s i j ((mem_powersetCard.mp (mem_product.mp hi).1).2.trans
      (mem_powersetCard.mp (mem_product.mp hj).1).2.symm)) pos' bad
  obtain ⟨E,_,prob,good⟩ := aux
  refine ⟨E ∪ (C ×ˢ univ),?_,?_⟩
  · have hp : (0:ℝ) < Ω.card := Nat.cast_pos.mpr (card_pos.mpr pos)
    have hy : (0:ℝ) < Fintype.card Y := Nat.cast_pos.mpr Fintype.card_pos
    have hw : (0:ℝ) < Fintype.card (Cell n → Fin B) := by
      rw [Fintype.card_fun,Fintype.card_fin]; positivity
    have h := (Nat.cast_le (α := ℝ)).mpr (card_union_le E (C ×ˢ (univ : Finset Y)))
    rw [Nat.cast_add,card_product,card_univ,Nat.cast_mul] at h
    rw [Fintype.card_prod,Nat.cast_mul]
    apply (div_le_div_of_nonneg_right h (mul_pos hw hy).le).trans
    rw [add_div,mul_div_mul_right _ _ hy.ne']
    apply add_le_add
    · apply (div_le_div_iff₀ (mul_pos hw hy) (mul_pos hp hy)).mpr
      rw [card_product,card_product,card_univ] at prob
      exact_mod_cast prob.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (card_le_univ U)))
    · have hc := word_collision (V := Cell n) hb
      rw [size,Nat.cast_pow,← pow_mul] at hc
      exact hc
  intro w y he
  have inj : Function.Injective w := by
    by_contra no
    exact he (mem_union_right _ (mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,no⟩,mem_univ _⟩))
  obtain ⟨⟨x,z⟩,hx,eq,out⟩ := good (w,y)
    (mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,inj⟩,mem_univ _⟩) (fun h => he (mem_union_left _ h))
  obtain ⟨eq,rfl⟩ := Prod.mk.inj eq
  exact ⟨inj,x,(mem_product.mp hx).1,eq,out⟩

end XYSort
end

-- Solutions.ArrayDraws
section
namespace XYSort.RAM
open Finset
variable {n t : ℕ} (P : Program) (X Y : Fin n → ℝ)
/-- The two decoded views of the memory after 10n²+8 machine steps
suffice for the initial sample and all the dyadic query choices. The map
selecting the smallest keys is still a mathematical operation. -/
theorem array_draws [NeZero (sampleDenom n)]
    (hP : 15 ≤ P.factor) (hn : 4 ≤ n) (ht : arrayTime n ≤ t)
    (seg : Segment P 0 (twoArrays.code 0))
    (pos : (samples n (sampleDenom n)).Nonempty)
    (bad : Finset ((Cell n → Fin (sampleDenom n)) × (Fin (sampleLength n) → Query (scales n)))) :
    let Ω := samples n (sampleDenom n)
    let s := sampleLength n
    let b := scales n
    ∃ E : Finset (Words P n t),
      (E.card:ℝ) / Fintype.card (Words P n t) ≤
        (bad.card:ℝ) / ((Ω.card:ℝ) * Fintype.card (Fin s → Query b)) + 2/(n:ℝ)^6 ∧
      ∀ w ∉ E, Function.Injective (selectionKeys P X Y w) ∧
        ∃ x ∈ Ω, chosenCells x = firstWords s (selectionKeys P X Y w) ∧
          (x,decodeQueries b (queryWords P X Y w)) ∉ bad := by
  intro Ω s b
  let B := radix P n
  let _ : NeZero (2^(scales n)) := ⟨(Nat.two_pow_pos _).ne'⟩
  have hn' : 2 ≤ n := by omega
  have fit : Fintype.card (Query b) ≤ B :=
    (query_size hn).trans (radix_power_lt P n (a := 5) (by omega)).le
  obtain ⟨A,prob,ok⟩ := random_subset_transfer (radix_pos P n) (parameter_bounds hn').2.1 pos bad
  let W := univ.filter fun p : (Cell n → Fin B) × (Fin s → Fin B) =>
    (p.1,decodeQueries b p.2) ∈ A
  refine ⟨univ.filter fun w : Words P n t => (selectionKeys P X Y w,queryWords P X Y w) ∈ W,?_,?_⟩
  · rw [raw_arrays P X Y hP hn' ht seg W]
    exact (concrete_word fit A).trans ((add_le_add_left prob _).trans
      (by rw [add_assoc]; exact add_le_add_right (query_overhead P hP hn) _))
  intro w hw
  exact ok _ _ fun h =>
    hw (mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,h⟩⟩)

end XYSort.RAM
end

-- Solutions.TapeToBuckets
section
namespace XYSort.RAM
open Finset Filter Signed Cross
/-- First compiled stage followed by the mathematical model construction
and the search guarantees. Here the sample and query choices come from a
single tape in the submitted model. Later random stages retain their
conditional finite probability statements. -/
theorem tape_to_buckets (C : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ inst : NeZero (sampleDenom n),
    let Ω := @samples n (sampleDenom n) inst
    let s := sampleLength n
    let b := scales n
    ∀ (P : Program) (t : ℕ), 15 ≤ P.factor → arrayTime n ≤ t →
    Segment P 0 (twoArrays.code 0) → ∀ X Y : Fin n → ℝ,
      ∃ ε, Perturbation X Y C ε ∧
      ∃ E : (Cell n → Fin (sampleDenom n)) → Fin s → Cell n,
      (∀ x ∈ Ω, StrictMono (trueRank X Y ∘ E x) ∧ ∀ v, x v = 0 ↔ ∃ i, E x i = v) ∧
      ∃ bad : Finset (Words P n t),
      (bad.card:ℝ) / Fintype.card (Words P n t) ≤
        3/(n:ℝ)^9 + 1/(n:ℝ)^10 + 2/(n:ℝ)^6 ∧
      ∀ w ∉ bad,
        let y := decodeQueries b (queryWords P X Y w)
        Function.Injective (selectionKeys P X Y w) ∧
        ∃ x ∈ Ω, chosenCells x = firstWords s (selectionKeys P X Y w) ∧
        (∀ k, (bucket x (trueRank X Y) k).card ≤ (Lpar n)^5) ∧
        GoodSample x (trueRank X Y) (Lpar n) ∧
        ∃ R : Fin (matchingCount n) → Finset (Cell n × Cell n),
          QueryPartition (trueRank X Y) (E x) y R ∧ AcceptsModel X Y R ∧
          let M := ∑ t, (R t).card
          let a := fun p : Input n => if p.1 then perturbY Y ε p.2 else perturbX X ε p.2
          ∃ (tag : Fin M → Fin (matchingCount n)) (P Q : Fin M → IndexPair n),
            (∀ i, 0 < gap P Q a i) ∧ Monotone (gap P Q a) ∧
            (∀ r : Cell n → ℕ, (∑ t, ((R t).filter fun e => r e.2 < r e.1).card) =
              (univ.filter fun i => r (P i) < r (Q i)).card) ∧
            ∃ (K : ℕ) (D : HeavyData n M K), HeavyOK tag P Q (lightR n) D ∧
            ∃ B : Finset (RoundTape n),
              (B.card : ℝ) / Fintype.card (RoundTape n) ≤ 3/(n:ℝ)^9 ∧
              ∀ T ∉ B, ∃ F : Family M, Encoded P Q T D F ∧ SearchGuarantee X Y x (E x) P Q F := by
  filter_upwards [sample_to_buckets C,eventually_ge_atTop 4] with n stage hn
  obtain ⟨inst,pos,main⟩ := stage
  refine ⟨inst,?_⟩
  intro Ω s b P t hP ht seg X Y
  obtain ⟨ε,hε,E,enum,B,prob,ok⟩ := main X Y
  obtain ⟨F,size,trial⟩ := array_draws P X Y hP hn ht seg pos B
  refine ⟨ε,hε,E,enum,F,size.trans (add_le_add_left prob _),?_⟩
  intro w hw
  obtain ⟨inj,x,hx,same,pass⟩ := trial w hw
  exact ⟨inj,x,hx,same,ok x hx _ pass⟩

end XYSort.RAM
end

-- Solutions.SolvedBlocks
section
namespace XYSort
open Finset Filter Signed Cross
variable {n d s M : ℕ} [NeZero d]
namespace Charged
theorem finish_spec (hn : 2 ≤ n) (X Y : Fin n → ℝ) (x : Cell n → Fin d)
    (size : sampleSize x = sampleLength n)
    (small : ∀ k, (bucket x (trueRank X Y) k).card ≤ (Lpar n)^5)
    (G : Cell n → Finset (Cell n))
    (hc : (∑ p, (Bucket.findBucket x (trueRank X Y) (trueRank_inj X Y)
        (Lpar n) p (G p)).2) ≤ 376 * budget n) :
    FinishSpec X Y x G := by
  unfold FinishSpec
  intro r assign ans
  have mono := sampleArray_sorted X Y x
  have all := sampleArray_all X Y x
  have cost : ans.2 ≤ 20*budget n := by
    have groups (k : ℕ) : group x assign k = bucket x r k := by
      ext p
      simp only [group,mem_filter,mem_univ,true_and,mem_bucket]
      by_cases hp : x p = 0
      · simp [hp]
      · have pass := Bucket.searchAssignment_pass (trueRank_inj X Y) mono all (Lpar n) G p
        have eq : assign p = _ := (Bucket.check_iff (Bucket.enum_cut mono all p) _).mp pass
        rw [eq]
    apply (assemble_cost X Y x _ assign ((Lpar n)^5) (fun k => by
      rw [groups]; exact small k)).trans
    exact (Nat.mul_le_mul_left _ (bucket_log n)).trans_eq (by unfold budget; ring)
  have sort : (sampleSort X Y x).2 ≤ budget n :=
    (sampleSort_cost hn X Y x size).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have eq : ans.1 = bucketOutput x r := finish_eq X Y x G
  refine ⟨(Nat.add_le_add (Nat.add_le_add sort hc) cost).trans (by omega),eq,?_⟩
  intro P hP tape z hz ids
  rw [eq] at ids
  exact RAM.exec_emit_bucket P X Y hP tape z x hz ids

end Charged
theorem SearchGuarantee.solved {X Y : Fin n → ℝ} {x : Cell n → Fin d}
    {E : Fin s → Cell n} {P Q : Fin M → IndexPair n} {F : Family M}
    (h : SearchGuarantee X Y x E P Q F) (hn : 16 ≤ n)
    (size : sampleSize x = sampleLength n)
    (small : ∀ k, (bucket x (trueRank X Y) k).card ≤ (Lpar n)^5) :
    SolvedBlocks X Y x P Q F := by
  obtain ⟨red,_,bad,prob,ok⟩ := h
  refine ⟨red,bad,prob,?_⟩
  intro y hy
  obtain ⟨v,meet,sz,k,term⟩ := F.blocks_terminate hn red y
  obtain ⟨A,B,nonneg,inj,realize,close,bits,hash,guess,trie,search,_⟩ := ok y hy v meet sz
  exact ⟨v,k,term,meet,sz,A,B,nonneg,inj,realize,close,bits,hash,guess,trie,
    Charged.finish_spec (by omega) X Y x size small _ search⟩

end XYSort
end

-- Solutions.TapeToSolver
section
namespace XYSort.RAM
open Finset Filter Signed Cross


end XYSort.RAM
end

section
open XYSort XYSort.RAM
open Finset Filter Signed Cross
/-- The random tape now supplies the actual three arrays. For the later
samples we retain separate finite probability bounds. The block solver is
the recursive dyadic algorithm. Reconstruction uses one pivot determinant.
There is no assertion here about the time of executing the middle stages. -/
theorem solution (C : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ inst : NeZero (sampleDenom n),
    let Ω := @samples n (sampleDenom n) inst
    let s := sampleLength n
    let b := scales n
    decodedTime n ≤ 42*n^2 ∧
    ∀ (P : Program) (t : ℕ), 15 ≤ P.factor → decodedTime n ≤ t →
    Segment P 0 (decodedArrays.code 0) → ∀ X Y : Fin n → ℝ,
      ∃ ε, Perturbation X Y C ε ∧
      ∃ E : (Cell n → Fin (sampleDenom n)) → Fin s → Cell n,
      (∀ x ∈ Ω, StrictMono (trueRank X Y ∘ E x) ∧ ∀ v, x v = 0 ↔ ∃ i, E x i = v) ∧
      ∃ bad : Finset (Words P n t),
      (bad.card:ℝ) / Fintype.card (Words P n t) ≤
        3/(n:ℝ)^9 + 1/(n:ℝ)^10 + 2/(n:ℝ)^6 ∧
      ∀ w ∉ bad,
        let y := decodeQueries b (queryWords P X Y w)
        let z := run P X Y (padWords P w) (decodedTime n)
        z.pc = decodedArrays.size ∧ z.reg 0 = n ∧ z.reg 4 = s ∧ z.reg 5 = b ∧
        (∀ i : Fin s, z.mem (1+2*n^2+i.val) = destination i (y i)) ∧
        (∀ p : Cell n, z.mem (1+(indexCell n p).val) = (selectionKeys P X Y w p).val) ∧
        Function.Injective (selectionKeys P X Y w) ∧
        ∃ x ∈ Ω, chosenCells x = firstWords s (selectionKeys P X Y w) ∧
        (∀ k, (bucket x (trueRank X Y) k).card ≤ (Lpar n)^5) ∧
        GoodSample x (trueRank X Y) (Lpar n) ∧
        ∃ R : Fin (matchingCount n) → Finset (Cell n × Cell n),
          QueryPartition (trueRank X Y) (E x) y R ∧ AcceptsModel X Y R ∧
          let M := ∑ j, (R j).card
          let a := fun p : Input n => if p.1 then perturbY Y ε p.2 else perturbX X ε p.2
          ∃ (tag : Fin M → Fin (matchingCount n)) (P Q : Fin M → IndexPair n),
            (∀ i, 0 < gap P Q a i) ∧ Monotone (gap P Q a) ∧
            (∀ r : Cell n → ℕ, (∑ j, ((R j).filter fun e => r e.2 < r e.1).card) =
              (univ.filter fun i => r (P i) < r (Q i)).card) ∧
            ∃ (K : ℕ) (D : HeavyData n M K), HeavyOK tag P Q (lightR n) D ∧
            ∃ B : Finset (RoundTape n),
              (B.card : ℝ) / Fintype.card (RoundTape n) ≤ 3/(n:ℝ)^9 ∧
              ∀ T ∉ B, ∃ F : Family M, Encoded P Q T D F ∧ PivotRecovery P Q T D F ∧
                (∀ y : F.Tape n, (∑ i, F.solverBits y i) ≤ 5000000*n*ell n) ∧
                SolvedBlocks X Y x P Q F := by
  filter_upwards [tape_to_buckets C,eventually_ge_atTop 4096,source_two_le,pivot_recovery] with n prev hn slim recover
  obtain ⟨inst,h⟩ := prev
  refine ⟨inst,?_⟩
  intro Ω s b
  have hn4 : 4 ≤ n := by omega
  refine ⟨decodedTime_le hn4,?_⟩
  intro P t hf ht seg X Y
  have time : arrayTime n ≤ t := (Nat.le_add_right _ _).trans ht
  obtain ⟨ε,hε,E,enum,bad,prob,good⟩ := h P t hf time (decodedArrays_segment seg) X Y
  refine ⟨ε,hε,E,enum,bad,prob,?_⟩
  intro w hw y z
  obtain ⟨pc,r0,_,r4,r5,_,_,keys,_,_,dest⟩ := run_decodedArrays P X Y hf hn4 seg w
  obtain ⟨inj,x,hx,same,small,gs,R,part,accept,tag,A,B,orient,mono,cnt,K,D,heavy,
    exc,hprob,blocks⟩ := good w hw
  refine ⟨pc,r0,r4,r5,dest,keys,inj,x,hx,same,small,gs,R,part,accept,tag,A,B,orient,mono,cnt,
    K,D,heavy,exc,hprob,?_⟩
  intro T hT
  obtain ⟨F,enc,spec⟩ := blocks T hT
  exact ⟨F,enc,recover enc,(enc.precision hn slim spec.1).2.2,spec.solved (by omega) (mem_filter.mp hx).2 small⟩
end
