-- Prove2me | solution 1 for XYSort.RAM.Endpt.Build.constructor_correct
-- status  : ACCEPTED   (prove)
-- author  : @orz
-- created : 2026-12-16T10:04:38.896482+00:00
-- url     : https://prove2.me/submissions/23e0f913-b8ad-4777-a72f-6c9565c26af9

import Definitions.hex_5f.hex_c9.Def_XYSortInterfaces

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

-- Solutions.MatchedScale
section
namespace XYSort
open Finset
variable {n L : ℕ}
theorem mem_lineScales (hn : 0 < n) (records : Fin n → List ℕ) (r s : ℕ) :
    s ∈ lineScales records r ↔ n ≤ 4 * r^2 * (∑ i, (records i).count s) := by
  refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨?_,h⟩⟩
  by_contra hnone
  have hz : ∑ i, (records i).count s = 0 := by
    refine sum_eq_zero fun i hi => List.count_eq_zero_of_not_mem (fun hs => ?_)
    exact hnone (mem_biUnion.mpr ⟨i,hi,List.mem_toFinset.mpr hs⟩)
  rw [hz,mul_zero] at h
  exact hn.not_ge h

end XYSort
end

-- Solutions.PrefixScale
section
namespace XYSort
theorem prefixBits_mono (D t : ℕ) : Monotone (prefixBits D t) :=
  fun _ _ h => Nat.div_le_div_right h

theorem prefixBits_shorten {D r t a b : ℕ} (hrt : r ≤ t) (ht : t ≤ D)
    (eq : prefixBits D t a = prefixBits D t b) : prefixBits D r a = prefixBits D r b := by
  unfold prefixBits at *
  rw [show D-r = (D-t)+(t-r) by omega,Nat.pow_add,← Nat.div_div_eq_div_mul,
    ← Nat.div_div_eq_div_mul,eq]

theorem lcp_le (D a b : ℕ) : lcp D a b ≤ D := Nat.findGreatest_le D

theorem lcp_eq {D a b : ℕ} (ha : a < 2^D) (hb : b < 2^D) :
    prefixBits D (lcp D a b) a = prefixBits D (lcp D a b) b := by
  apply Nat.findGreatest_spec (P := fun t => prefixBits D t a = prefixBits D t b) (Nat.zero_le D)
  simp [prefixBits,Nat.div_eq_of_lt ha,Nat.div_eq_of_lt hb]

theorem le_lcp {D t a b : ℕ} (ht : t ≤ D) (eq : prefixBits D t a = prefixBits D t b) :
    t ≤ lcp D a b :=
  Nat.le_findGreatest (P := fun t => prefixBits D t a = prefixBits D t b) ht eq

theorem shifted_fits {d a : ℕ} (ha : a < 2^d) : a + thirdShift (d+3) < 2^(d+3) := by
  unfold thirdShift
  rw [Nat.pow_add]
  omega

end XYSort
end

-- Solutions.ScaleCandidates
section
namespace XYSort
open Finset
theorem scaleCandidates_lt {d a b h : ℕ} (hh : h ∈ scaleCandidates d a b) : h < d :=
  (mem_filter.mp hh).2.1

variable {n d : ℕ}
theorem cellCandidates_lt {A B : Fin n → ℤ} {p q : Cell n} {h : ℕ}
    (hh : h ∈ cellCandidates d A B p q) : h < d := scaleCandidates_lt hh

end XYSort
end

-- Solutions.BuildRecords
section
namespace XYSort
open Finset
variable {n d L D : ℕ} [NeZero d]
theorem scaleRecords_lt {x : Cell n → Fin d} {a : Cell n → ℕ} {A B : Fin n → ℤ}
    {p : Cell n} {h : ℕ} (hh : h ∈ scaleRecords x a A B L D p) : h < D := by
  obtain ⟨q,_,hq⟩ := List.mem_flatMap.mp hh
  exact cellCandidates_lt (mem_toList.mp hq)

end XYSort
end

-- Solutions.DyadicSplit
section
namespace XYSort
open Finset
variable {j k l m x : ℕ}
/-- Intersecting dyadic intervals are nested, with the smaller exponent
determining the contained interval. -/
theorem dyadic_nested (h : j ≤ l) (hx : x ∈ dyadicI j k) (hy : x ∈ dyadicI l m) :
    dyadicI j k ⊆ dyadicI l m := by
  have he (a : ℕ) : a * 2^l = (a * 2^(l-j)) * 2^j := by
    rw [Nat.mul_assoc,← pow_add,Nat.sub_add_cancel h]
  obtain ⟨hl,hr⟩ := mem_Ico.mp hx
  obtain ⟨hl',hr'⟩ := mem_Ico.mp hy
  rw [he] at hl' hr'
  have low : m * 2^(l-j) ≤ k := by
    by_contra! hk
    exact hr.not_ge ((Nat.mul_le_mul_right _ hk).trans hl')
  have high : k+1 ≤ (m+1) * 2^(l-j) := by
    by_contra! hk
    exact hr'.not_ge ((Nat.mul_le_mul_right _ (Nat.le_of_lt_succ hk)).trans hl)
  intro y hy
  obtain ⟨h1,h2⟩ := mem_Ico.mp hy
  rw [dyadicI, mem_Ico, he m, he (m+1)]
  exact ⟨(Nat.mul_le_mul_right _ low).trans h1,h2.trans_le (Nat.mul_le_mul_right _ high)⟩

end XYSort
end

-- Solutions.TriePieces
section
namespace XYSort.Trie
open Finset
def Starts (T : Pieces) (x : ℕ) := ∃ j k, (j,k) ∈ T ∧ k*2^j = x

variable {D j k l m x : ℕ} {T : Pieces}
theorem left_mem (j k : ℕ) : k*2^j ∈ dyadicI j k := by
  exact mem_Ico.mpr ⟨le_rfl,Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.two_pow_pos _)⟩

theorem mem_iff_div : x ∈ dyadicI j k ↔ x / 2^j = k := by
  constructor
  · intro h
    exact Nat.div_eq_of_lt_le (mem_Ico.mp h).1 (mem_Ico.mp h).2
  · rintro rfl
    exact mem_Ico.mpr ⟨Nat.div_mul_le_self _ _,
      (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mp (Nat.lt_succ_self _)⟩

theorem candidates_card (D : ℕ) (depths : Finset ℕ) :
    (candidates D depths).card ≤ depths.card * (height D + 1) := by
  apply card_image_le.trans
  rw [card_product,card_range]

variable {depths : Finset ℕ}
theorem height_bound (h : (k+1)*2^j ≤ D+1) : j ≤ height D := by
  have he : 2^j ≤ (k+1)*2^j := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (he.trans (h.trans (Nat.le_pow_clog (by decide) _)))

end XYSort.Trie
end

-- Solutions.TrieEdges
section
namespace XYSort.Trie
open Finset
variable {lo hi x j k l m : ℕ}
theorem edge_cover (ha : lo ≤ x) (hb : x ≤ hi) :
    ∃ j k, (j,k) ∈ edge lo hi ∧ x ∈ dyadicI j k := by
  refine ⟨largest lo hi x, x / 2^(largest lo hi x),?_,mem_iff_div.mpr rfl⟩
  exact mem_image.mpr ⟨x,mem_Icc.mpr ⟨ha,hb⟩,rfl⟩

theorem edge_bounds (hp : (j,k) ∈ edge lo hi) :
    lo ≤ k*2^j ∧ (k+1)*2^j ≤ hi+1 := by
  obtain ⟨x,hx,he⟩ := mem_image.mp hp
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  obtain ⟨hl,hr⟩ := mem_Icc.mp hx
  have h0 : Fits lo hi x 0 := by simp [Fits,hl,hr]
  exact Nat.findGreatest_spec (Nat.zero_le (height hi)) h0

/-- A strictly larger dyadic interval containing this piece cannot fit. -/
theorem edge_maximal (hp : (j,k) ∈ edge lo hi)
    (sub : dyadicI j k ⊆ dyadicI l m)
    (hl : lo ≤ m*2^l) (hr : (m+1)*2^l ≤ hi+1) : l ≤ j := by
  obtain ⟨x,hx,he⟩ := mem_image.mp hp
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  have hm := mem_iff_div.mp (sub (mem_iff_div.mpr (rfl : x / 2^(largest lo hi x) = _)))
  have hf : Fits lo hi x l := by unfold Fits; rw [hm]; exact ⟨hl,hr⟩
  exact Nat.le_findGreatest (height_bound hr) hf

theorem edge_unique (hp : (j,k) ∈ edge lo hi) (hq : (l,m) ∈ edge lo hi)
    (hx : x ∈ dyadicI j k) (hy : x ∈ dyadicI l m) : (j,k) = (l,m) := by
  have eq : j = l := by
    rcases le_total j l with h|h
    · exact le_antisymm h (edge_maximal hp (dyadic_nested h hx hy)
        (edge_bounds hq).1 (edge_bounds hq).2)
    · exact le_antisymm (edge_maximal hq (dyadic_nested h hy hx)
        (edge_bounds hp).1 (edge_bounds hp).2) h
  subst l
  exact Prod.ext rfl ((mem_iff_div.mp hx).symm.trans (mem_iff_div.mp hy))

/-- Either the parent sticks out to the left, or it sticks out to the right.
This forces the corresponding extremal block number at the given height. -/
theorem edge_extreme (hp : (j,k) ∈ edge lo hi) :
    k = (lo-1) / 2^j + 1 ∨ k = (hi+1) / 2^j - 1 := by
  obtain ⟨hl,hr⟩ := edge_bounds hp
  have hk := Nat.mod_add_div k 2
  rcases Nat.mod_two_eq_zero_or_one k with h|h
  · have hleft : (k/2)*2^(j+1) = k*2^j := by
      rw [show k/2 * 2^(j+1) = (2*(k/2)) * 2^j by ring, show 2*(k/2) = k by omega]
    have hright : (k/2+1)*2^(j+1) = (k+2)*2^j := by
      rw [show (k/2+1)*2^(j+1) = (2*(k/2)+2) * 2^j by ring,show 2*(k/2)+2 = k+2 by omega]
    have he : hi+1 < (k+2)*2^j := by
      by_contra! hfit
      have sub : dyadicI j k ⊆ dyadicI (j+1) (k/2) := by
        intro y hy
        rw [dyadicI,mem_Ico,hleft,hright]
        exact ⟨(mem_Ico.mp hy).1,lt_of_lt_of_le (mem_Ico.mp hy).2
          (Nat.mul_le_mul_right _ (Nat.le_succ _))⟩
      exact (Nat.lt_succ_self j).not_ge (edge_maximal hp sub (hl.trans_eq hleft.symm)
        (hright.trans_le hfit))
    right
    rw [Nat.div_eq_of_lt_le hr he,Nat.add_sub_cancel]
  · have hodd : 0 < k := by omega
    have hleft : (k/2)*2^(j+1) = (k-1)*2^j := by
      rw [show k/2 * 2^(j+1) = (2*(k/2)) * 2^j by ring, show 2*(k/2) = k-1 by omega]
    have hright : (k/2+1)*2^(j+1) = (k+1)*2^j := by
      rw [show (k/2+1)*2^(j+1) = (2*(k/2)+2) * 2^j by ring,show 2*(k/2)+2 = k+1 by omega]
    have he : (k-1)*2^j < lo := by
      by_contra! hfit
      have sub : dyadicI j k ⊆ dyadicI (j+1) (k/2) := by
        intro y hy
        rw [dyadicI,mem_Ico,hleft,hright]
        exact ⟨(Nat.mul_le_mul_right _ (Nat.sub_le k 1)).trans (mem_Ico.mp hy).1,
          (mem_Ico.mp hy).2⟩
      exact (Nat.lt_succ_self j).not_ge (edge_maximal hp sub (hfit.trans_eq hleft.symm)
        (hright.trans_le hr))
    left
    have heq : (lo-1) / 2^j = k-1 := by
      apply Nat.div_eq_of_lt_le
      · omega
      · rw [Nat.sub_add_cancel hodd]
        omega
    omega

theorem edge_card (lo hi : ℕ) : (edge lo hi).card ≤ 2 * (height hi + 1) := by
  let J := range (height hi + 1)
  let L := J.image (fun j => (j,(lo-1) / 2^j + 1))
  let R := J.image (fun j => (j,(hi+1) / 2^j - 1))
  have sub : edge lo hi ⊆ L ∪ R := by
    rintro ⟨j,k⟩ hp
    have hj : j ∈ J := mem_range.mpr (Nat.lt_succ_of_le (height_bound (edge_bounds hp).2))
    rcases edge_extreme hp with e|e
    · exact mem_union_left _ (mem_image.mpr ⟨j,hj,Prod.ext rfl e.symm⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨j,hj,Prod.ext rfl e.symm⟩)
  refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
  rw [two_mul,← card_range (height hi+1)]
  exact Nat.add_le_add card_image_le card_image_le

end XYSort.Trie
end

-- Solutions.PrefixCandidates
section
namespace XYSort
open Finset
open scoped Classical
variable {V : Type*} {S : Finset V} {a : V → ℕ} {D t x y : ℕ}
theorem prefixCandidates_subset (S : Finset V) (a : V → ℕ) (D t x : ℕ) :
    prefixCandidates S a D t x ⊆ S := by
  intro i hi
  simp only [prefixCandidates, firstBy, lastBy, prefixRange, mem_union, mem_filter] at hi
  rcases hi with ((h|h)|(h|h)) <;> exact h.1.1

end XYSort
end

-- Solutions.Depths
section
namespace XYSort
open Finset
theorem depths_card (D : ℕ) (H : Finset ℕ) : (depths D H).card ≤ 3*H.card := by
  apply card_biUnion_le.trans
  apply (sum_le_sum (g := fun _ => 3) (fun _ _ => card_le_three)).trans
  simp [mul_comm]

end XYSort
end

-- Solutions.TriePaths
section
namespace XYSort.Trie
open Finset
variable {x j k : ℕ}
/-- Three depths are generated per possible scale, each with one left
endpoint per tree height. -/
theorem scale_candidates_card (D : ℕ) (H : Finset ℕ) :
    (candidates D (depths D H)).card ≤ 3 * H.card * (height D + 1) :=
  (candidates_card _ _).trans (Nat.mul_le_mul_right _ (depths_card D H))

end XYSort.Trie
end

-- Solutions.TrieSearch
section
namespace XYSort.Trie
open Finset
theorem balanced (Q : Finset ℕ) (hq : 1 < Q.card) :
    let m := (Q ∩ dyadicI (splitLevel Q hq) (splitIndex Q hq)).card
    Q.card ≤ 3*m ∧ 3*m ≤ 2*Q.card :=
  (mem_filter.mp ((anchors Q (splitLevel Q hq)).min'_mem (splitLevel_ok Q hq))).2

end XYSort.Trie
end

-- Solutions.TrieNodes
section
namespace XYSort.Trie
open Finset
theorem lcp_self (D x : ℕ) : lcp D x x = D :=
  le_antisymm (lcp_le _ _ _) (le_lcp le_rfl rfl)

theorem lcp_symm (D x y : ℕ) : lcp D x y = lcp D y x := by
  simp only [lcp,eq_comm]

variable {D x y z : ℕ} {S : Finset ℕ}
theorem lcp_chain_le (hx : x < 2^D) (hy : y < 2^D) (hz : z < 2^D) :
    min (lcp D x y) (lcp D y z) ≤ lcp D x z := by
  apply le_lcp ((min_le_left _ _).trans (lcp_le _ _ _))
  exact (prefixBits_shorten (min_le_left _ _) (lcp_le _ _ _) (lcp_eq hx hy)).trans
    (prefixBits_shorten (min_le_right _ _) (lcp_le _ _ _) (lcp_eq hy hz))

/-- Replacing x by a closer key preserves the first mismatch with y. -/
theorem lcp_of_lt (hx : x < 2^D) (hy : y < 2^D) (hz : z < 2^D)
    (h : lcp D x y < lcp D x z) : lcp D z y = lcp D x y := by
  have lo := lcp_chain_le hz hx hy
  rw [lcp_symm D z x] at lo
  have hi := lcp_chain_le hx hz hy
  omega

end XYSort.Trie
end

-- Solutions.TrieCanonical
section
namespace XYSort.Trie
open Finset
variable {S : Finset ℕ} {D t y z j k : ℕ}
theorem low_le (S : Finset ℕ) (y : ℕ) : low S y ≤ y := by
  by_cases hz : y = 0
  · simp [low,hz]
  rw [low,if_neg hz]
  exact (Finset.sup_lt_iff (show (⊥ : ℕ) < y from Nat.pos_of_ne_zero hz)).mpr
    (fun _ hx => (mem_filter.mp hx).2)

/-- All nodes before y are strictly shallower than its incoming edge. -/
theorem before_low (hz : z ∈ S) (hzy : z < y) : z < low S y := by
  rw [low,if_neg (by omega : y ≠ 0)]
  exact Nat.lt_succ_of_le (le_sup (f := id) (mem_filter.mpr ⟨hz,hzy⟩))

theorem low_le_iff (h0 : 0 ∈ S) :
    low S y ≤ t ↔ ∀ z ∈ S, t ≤ z → y ≤ z := by
  constructor
  · intro ht z hz htz
    exact le_of_not_gt fun hzy => (before_low hz hzy).not_ge (ht.trans htz)
  · intro hmin
    by_cases hy : y = 0
    · simp [low,hy]
    have ht : 0 < t := lt_of_not_ge (fun hz => hy (Nat.eq_zero_of_le_zero (hmin 0 h0 hz)))
    rw [low,if_neg hy]
    apply (Finset.sup_lt_iff (show (⊥ : ℕ) < t from ht)).mpr
    intro z hz
    obtain ⟨hs,hl⟩ := mem_filter.mp hz
    exact lt_of_not_ge (fun htz => hl.not_ge (hmin z hs htz))

end XYSort.Trie
end

-- Solutions.TrieDictionary
section
namespace XYSort.Trie
open Finset
variable {S : Finset ℕ} {D x y z t r : ℕ}
theorem read_eq {T : Finset Record} {k : ℕ × ℕ} (r : Option ℕ)
    (h : ∀ y, (k,y) ∈ T ↔ r = some y) : read T k = r := by
  unfold read
  dsimp only
  split
  next yes =>
    let R := T.filter (fun e => e.1 = k)
    obtain ⟨⟨a,b⟩,hp,eq⟩ := mem_image.mp ((R.image Prod.snd).min'_mem (yes.image _))
    obtain ⟨he,hk⟩ := mem_filter.mp hp
    change a = k at hk
    subst a
    exact (congrArg some eq.symm).trans ((h b).mp he).symm
  next no =>
    cases r with
    | none => rfl
    | some y => exact (no ⟨(k,y),mem_filter.mpr ⟨(h y).mpr rfl,rfl⟩⟩).elim

theorem edge_mem {key : ℕ} {b : ℕ} :
    ((t,key),b) ∈ edgeRecords S D y r ↔
      b = r ∧ key = prefixBits D t y ∧ Starts (edge (low (nodes S D y) r) r) t := by
  constructor
  · intro h
    obtain ⟨⟨j,k⟩,hp,he⟩ := mem_image.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := he
    exact ⟨rfl,rfl,j,k,hp,rfl⟩
  · rintro ⟨rfl,rfl,j,k,hp,rfl⟩
    exact mem_image.mpr ⟨(j,k),hp,rfl⟩

theorem mem_dictionary {key : ℕ} :
    ((t,key),r) ∈ dictionary S D ↔
    ∃ y ∈ S, r ∈ nodes S D y ∧ key = prefixBits D t y ∧
      Starts (edge (low (nodes S D y) r) r) t := by
  constructor
  · intro h
    obtain ⟨y,hy,h⟩ := mem_biUnion.mp h
    obtain ⟨s,hs,h⟩ := mem_biUnion.mp h
    obtain ⟨rfl,eq,hp⟩ := edge_mem.mp h
    exact ⟨y,hy,hs,eq,hp⟩
  · rintro ⟨y,hy,hr,eq,hp⟩
    exact mem_biUnion.mpr ⟨y,hy,mem_biUnion.mpr ⟨r,hr,edge_mem.mpr ⟨rfl,eq,hp⟩⟩⟩

theorem node_bound (h : r ∈ nodes S D y) : r ≤ D := by
  simp only [nodes,mem_insert,mem_image] at h
  rcases h with rfl|rfl|⟨x,_,rfl⟩
  · exact Nat.zero_le _
  · rfl
  · exact lcp_le _ _ _

theorem edge_least {N : Finset ℕ} (h : Starts (edge (low N r) r) t) :
    t ≤ r ∧ ∀ s ∈ N, t ≤ s → r ≤ s := by
  obtain ⟨j,k,hp,rfl⟩ := h
  obtain ⟨lo,hi⟩ := edge_bounds hp
  have := (mem_Ico.mp (left_mem j k)).2
  refine ⟨by omega,?_⟩
  intro s hs hts
  by_contra! lt
  rw [low,if_neg (by omega)] at lo
  have up : s ≤ (N.filter (· < r)).sup id := le_sup (f := id) (mem_filter.mpr ⟨hs,lt⟩)
  omega

end XYSort.Trie
end

-- Solutions.TrieConsistent
section
namespace XYSort.Trie
open Finset
variable {S : Finset ℕ} {D y z t r s : ℕ}
private theorem nodes_transfer (bound : ∀ x ∈ S, x < 2^D) (hy : y ∈ S) (hz : z ∈ S)
    (h : r ≤ lcp D y z) (hr : r ∈ nodes S D y) : r ∈ nodes S D z := by
  simp only [nodes,mem_insert,mem_image] at hr ⊢
  rcases h.eq_or_lt with h|h
  · exact .inr (.inr ⟨y,hy,(lcp_symm D z y).trans h.symm⟩)
  rcases hr with hr | hr | ⟨x,hx,rfl⟩
  · exact .inl hr
  · exact .inr (.inl hr)
  · exact .inr (.inr ⟨x,hx,lcp_of_lt (bound y hy) (bound x hx) (bound z hz) h⟩)

/-- The two paths have exactly the same retained nodes through their LCP. -/
theorem nodes_common (bound : ∀ x ∈ S, x < 2^D) (hy : y ∈ S) (hz : z ∈ S)
    (h : r ≤ lcp D y z) : r ∈ nodes S D y ↔ r ∈ nodes S D z :=
  ⟨nodes_transfer bound hy hz h, nodes_transfer bound hz hy (h.trans_eq (lcp_symm D y z))⟩

theorem low_common (bound : ∀ x ∈ S, x < 2^D) (hy : y ∈ S) (hz : z ∈ S)
    (h : r ≤ lcp D y z) : low (nodes S D y) r = low (nodes S D z) r := by
  have same : (nodes S D y).filter (· < r) = (nodes S D z).filter (· < r) := by
    ext i
    by_cases hi : i < r
    · simp only [mem_filter,hi,and_true,nodes_common bound hy hz (hi.le.trans h)]
    · simp [hi]
  rw [low,low,same]

/-- A matching prefix determines the next node, its identifier, and the
beginning of its incoming edge independently of the matching leaf. -/
theorem path_consistency (bound : ∀ x ∈ S, x < 2^D) (hy : y ∈ S) (hz : z ∈ S)
    (ht : t ≤ D) (eq : prefixBits D t y = prefixBits D t z)
    (hr : r ∈ nodes S D y) (htr : t ≤ r) (hmin : ∀ i ∈ nodes S D y, t ≤ i → r ≤ i)
    (hs : s ∈ nodes S D z) (hts : t ≤ s) (hmin' : ∀ i ∈ nodes S D z, t ≤ i → s ≤ i) :
    r = s ∧ low (nodes S D y) r = low (nodes S D z) s ∧
      prefixBits D r y = prefixBits D s z := by
  have lcpnode : lcp D y z ∈ nodes S D y :=
    mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ hz))
  have hru := hmin _ lcpnode (le_lcp ht eq)
  have hsu := hmin' _ ((nodes_common bound hy hz le_rfl).mp lcpnode) (le_lcp ht eq)
  have e : r = s := le_antisymm (hmin _ ((nodes_common bound hy hz hsu).mpr hs) hts)
    (hmin' _ ((nodes_common bound hy hz hru).mp hr) htr)
  subst s
  exact ⟨rfl,low_common bound hy hz hru,
    prefixBits_shorten hru (lcp_le _ _ _) (lcp_eq (bound y hy) (bound z hz))⟩

end XYSort.Trie
end

-- Solutions.BucketSearch
section
namespace XYSort.Bucket
open Finset
variable {P : ℕ → Bool} {s r lo hi : ℕ}
variable {n d : ℕ} [NeZero d]
theorem sampleEntry_spec (x : Cell n → Fin d) (a : Cell n → ℕ) (ha : Function.Injective a)
    (i : Fin (sampleSize x)) :
    x (sampleEntry x a ha i) = 0 ∧ sampleRank x a (sampleEntry x a ha i) = i.val :=
  Classical.choose_spec (sampleRank_existsUnique ha i.isLt).exists

end XYSort.Bucket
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

end XYSort.RAM
end

-- Solutions.OutputLoop
section
namespace XYSort.RAM
variable {n base i : ℕ}
theorem indexCell_div (x : Cell n) : (indexCell n x).val / n = x.1.val := by
  rw [indexCell_val,Nat.mul_comm,Nat.mul_add_div (Nat.zero_lt_of_lt x.2.isLt),
    Nat.div_eq_of_lt x.2.isLt,Nat.add_zero]

theorem indexCell_rem (x : Cell n) : (indexCell n x).val % n = x.2.val := by
  rw [indexCell_val,Nat.mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt x.2.isLt]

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

-- Solutions.CountInterface
section
namespace XYSort.RAM.Count
open Finset
def At (s : Data) (a : ℕ) (xs : List ℕ) := ∀ i (h : i < xs.length), s.mem (a+i) = xs[i]

end XYSort.RAM.Count
end

-- Solutions.Carry
section
namespace XYSort.Carry
open Finset
def carry (s a b : ℕ) := if 2^s - 1 - suffix s b < suffix s a then 1 else 0

theorem suffix_lt (s a : ℕ) : suffix s a < 2^s := Nat.mod_lt _ (Nat.two_pow_pos _)

/-- The sum of complementary suffixes is all ones, even when s is zero. -/
theorem complementary {s D b : ℕ} (hs : s ≤ D) (hb : b < 2^D) :
    suffix s (complement D b) = 2^s - 1 - suffix s b := by
  let x := suffix s (complement D b) + suffix s b + 1
  have hi : x < 2^s + 2^s := by
    unfold x
    have h1 := suffix_lt s (complement D b)
    have h2 := suffix_lt s b
    omega
  have re : (complement D b + b + 1) = 2^D := by unfold complement; omega
  have eq : x % 2^s = 0 := by
    unfold x suffix
    rw [← Nat.mod_add_mod, Nat.mod_add_mod (complement D b),
        Nat.add_mod_mod, Nat.mod_add_mod, re]
    exact Nat.dvd_iff_mod_eq_zero.mp (Nat.pow_dvd_pow 2 hs)
  have h : 2^s ≤ x := by
    by_contra! h
    rw [Nat.mod_eq_of_lt h] at eq
    unfold x at eq
    omega
  rw [Nat.mod_eq_sub_mod h,Nat.mod_eq_of_lt (show x - 2^s < 2^s by omega)] at eq
  unfold x at h eq
  omega

theorem div_sum (s a b : ℕ) :
    (a + b) / 2^s = a / 2^s + b / 2^s + carry s a b := by
  rw [Nat.add_div (Nat.two_pow_pos s)]
  have hb := suffix_lt s b
  have h : 2^s ≤ suffix s a + suffix s b ↔ 2^s - 1 - suffix s b < suffix s a := by omega
  unfold suffix at h
  rw [if_congr h rfl rfl]
  rfl

variable {I : Type} [Fintype I]
/-- Only the low s%ℓ bits of the next block are needed for an unaligned suffix. -/
def partialLow (ℓ s a : ℕ) := suffix (s%ℓ) (block ℓ (s/ℓ) a)

theorem partial_low_eq {ℓ : ℕ} (hl : 0 < ℓ) (s a : ℕ) :
    partialLow ℓ s a = segment (s/ℓ*ℓ) (s%ℓ) a :=
  Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (Nat.mod_lt s hl).le)

variable {n : ℕ}
/-- Portion of the block from position s to its high end. Padding the
summands with zero bits also handles the shorter top block. -/
def partialHigh (ℓ s a : ℕ) := block ℓ (s/ℓ) a / 2^(s%ℓ)

theorem partial_high_eq {ℓ : ℕ} (hl : 0 < ℓ) (s a : ℕ) :
    partialHigh ℓ s a = segment s (ℓ - s%ℓ) a := by
  have hk : 2^ℓ = 2^(s%ℓ) * 2^(ℓ - s%ℓ) := by
    rw [← Nat.pow_add,Nat.add_sub_of_le (Nat.mod_lt s hl).le]
  unfold partialHigh block segment
  rw [hk,Nat.mod_mul_right_div_self,Nat.div_div_eq_div_mul,← Nat.pow_add,
      Nat.mul_comm (s/ℓ),Nat.div_add_mod]

def oneBit (ℓ s a : ℕ) := partialHigh ℓ s a % 2

theorem oneBit_eq {ℓ : ℕ} (hl : 0 < ℓ) (s a : ℕ) :
    oneBit ℓ s a = a / 2^s % 2 := by
  rw [oneBit,partial_high_eq hl,segment]
  have e : 1 ≤ ℓ - s%ℓ := Nat.sub_pos_of_lt (Nat.mod_lt s hl)
  exact Nat.mod_mod_of_dvd _ (by simpa using Nat.pow_dvd_pow 2 e)

theorem append_mod (q a s w : ℕ) :
    ((a / 2^(s+w) % q) * 2^w + segment s w a) % q = a / 2^s % q := by
  rw [Nat.pow_add,← Nat.div_div_eq_div_mul,← Nat.mod_add_mod,Nat.mod_mul_mod,
      Nat.mod_add_mod,Nat.mul_comm _ (2^w),segment,Nat.div_add_mod]

end XYSort.Carry
end

-- Solutions.SuffixOrder
section
namespace XYSort.RAM.WT
open Carry
variable {s : Data} {r m w t : ℕ} {x : ℕ → ℕ}
private theorem get_id {xs : List ℕ} {a i : ℕ} (perm : xs.Perm (List.range m))
    (idx : Index s a xs) (hi : i < m) :
    ∃ p : Fin xs.length, xs.get p = i ∧ s.mem (a+i) = p.val := by
  obtain ⟨p,eq⟩ := List.mem_iff_get.mp (perm.mem_iff.mpr (List.mem_range.mpr hi))
  exact ⟨p,eq,by rw [←eq]; exact idx p.val p.isLt⟩

theorem rank_lt (h : Ranks s r m w t x) {k i j : ℕ} (hk : k ≤ t) (hij : i < j) (hj : j < m) :
    s.mem (r+k*m+j) < s.mem (r+k*m+i) ↔ suffix (k*w) (x j) < suffix (k*w) (x i) := by
  obtain ⟨xs,perm,sorted,idx⟩ := h k hk
  obtain ⟨p,ep,hp⟩ := get_id perm idx (hij.trans hj)
  obtain ⟨q,eq,hq⟩ := get_id perm idx hj
  rw [hp,hq]
  constructor
  · intro lt
    have H := List.pairwise_iff_get.mp sorted q p lt
    rw [ep,eq] at H
    exact H.resolve_right fun e => hij.asymm e.2
  · intro lt
    rcases lt_trichotomy q p with l|e|l
    · exact l
    · exact (hij.ne (ep.symm.trans ((congrArg xs.get e.symm).trans eq))).elim
    · have H := List.pairwise_iff_get.mp sorted p q l
      rw [ep,eq] at H
      exact (lt.not_ge (H.elim le_of_lt fun e => e.1.le)).elim

theorem rank_bound (h : Ranks s r m w t x) {k i : ℕ} (hk : k ≤ t) (hi : i < m) :
    s.mem (r+k*m+i) < m := by
  obtain ⟨xs,perm,_,idx⟩ := h k hk
  obtain ⟨p,_,hp⟩ := get_id perm idx hi
  rw [hp]
  exact p.isLt.trans_eq (perm.length_eq.trans List.length_range)

end XYSort.RAM.WT
end

-- Solutions.BoundaryRead
section
namespace XYSort.RAM.WT
set_option maxHeartbeats 650000 in
theorem boundary_correct {n : ℕ} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) (r w t i j low : ℕ) (x : ℕ → ℕ)
    (hw : 0 < w) (hi : i < n) (hj : j < n) (hl : low < t*w)
    (hr : r+(t+1)*(3*n) < radix P n) (base : MS.Base n s)
    (rm : s.reg 24 = 3*n) (rw' : s.reg 25 = w) (ri : s.reg 27 = i)
    (rl : s.reg 28 = low) (rj : s.reg 29 = n+j) (rr : s.reg 30 = r)
    (h : Ranks s r (3*n) w t x)
    (comp : x (2*n+j) = Carry.complement (t*w) (x (n+j)))
    (fit : x (n+j) < 2^(t*w)) :
    ∃ u ≤ 20, ∃ z, Exec P X Y tape boundaryCmd s u z ∧ z.mem = s.mem ∧
      (∀ j, j < 2 ∨ j = 9 ∨ 21 < j ∧ j ≠ 31 → z.reg j = s.reg j) ∧
      z.reg 31 = Carry.carry (low/w*w) (x i) (x (n+j)) := by
  have hk : low/w < t := (Nat.div_lt_iff_lt_mul hw).mpr hl
  have hrow := Nat.mul_le_mul_right (3*n) (show low/w+1 ≤ t+1 by omega)
  rw [Nat.succ_mul] at hrow
  have hb := Nat.le_mul_of_pos_right (low/w) (show 0 < 3*n by omega)
  have hk' : low/w < radix P n := by omega
  have hd : low/w*(3*n) < radix P n := by omega
  have ha : r+low/w*(3*n) < radix P n := by omega
  have h6 : n+j+n = 2*n+j := by omega
  have hc : 2*n+j < radix P n := by omega
  have hai : r+low/w*(3*n)+i < radix P n := by omega
  have haj : r+low/w*(3*n)+(2*n+j) < radix P n := by omega
  have hm : 3*n < radix P n := by omega
  have hbi := (rank_bound h hk.le (show i < 3*n by omega)).trans hm
  have hbj := (rank_bound h hk.le (show 2*n+j < 3*n by omega)).trans hm
  let u := calculate P X Y tape s boundaryRead
  have run : Exec P X Y tape (straight boundaryRead) s 8 u :=
    straight_exec P X Y boundaryRead tape s
  have keep (a : ℕ) (ha : a < 2 ∨ a = 9 ∨ 21 < a ∧ a ≠ 31) : u.reg a = s.reg a := by
    simp [u,boundaryRead,calculate,Prim.eval,Data.write,show a ≠ 2 by omega,
      show a ≠ 3 by omega,show a ≠ 4 by omega,show a ≠ 5 by omega,show a ≠ 6 by omega,
      show a ≠ 7 by omega,show a ≠ 8 by omega,show a ≠ 10 by omega]
  have loads : u.reg 8 = s.mem (r+low/w*(3*n)+i) ∧
      u.reg 10 = s.mem (r+low/w*(3*n)+(2*n+j)) := by
    constructor <;> simp (config := {decide := true}) only
      [u,boundaryRead,calculate,Prim.eval,Data.write,Op.eval,if_false,if_true,
       base.1,rm,rw',ri,rl,rj,rr,h6,Nat.mod_eq_of_lt hk',Nat.mod_eq_of_lt hd,
       Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hc,Nat.mod_eq_of_lt hai,Nat.mod_eq_of_lt haj,
       Nat.mod_eq_of_lt hbi,Nat.mod_eq_of_lt hbj]
  have test := rank_lt h hk.le (show i < 2*n+j by omega) (by omega)
  rw [← loads.1,← loads.2,comp,Carry.complementary (Nat.mul_le_mul_right w hk.le) fit] at test
  unfold Carry.carry
  rw [if_congr test.symm rfl rfl]
  by_cases lt : u.reg 10 < u.reg 8
  · refine ⟨11,by decide,u.write (radix P n) 31 1,.seq run (.ifFalse lt.not_ge (.prim _)),
      rfl,?_,?_⟩
    · intro a ha
      exact (show (u.write (radix P n) 31 1).reg a = u.reg a from if_neg (by omega)).trans (keep a ha)
    · change 1 % radix P n = _
      rw [Nat.mod_eq_of_lt (by omega),if_pos lt]
  · refine ⟨10,by decide,u.write (radix P n) 31 0,.seq run (.ifTrue (le_of_not_gt lt) (.prim _)),
      rfl,?_,?_⟩
    · intro a ha
      exact (show (u.write (radix P n) 31 0).reg a = u.reg a from if_neg (by omega)).trans (keep a ha)
    · change 0 % radix P n = _
      rw [Nat.zero_mod,if_neg lt]

end XYSort.RAM.WT
end

-- Solutions.OneResidue
section
namespace XYSort.RAM.WT
open Carry
set_option maxHeartbeats 1600000 in
theorem read_correct {n : ℕ} (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
    (s : Data) (a b m w t q i low : ℕ) (x : ℕ → ℕ)
    (hw : 0 < w) (hq : 0 < q) (hi : i < m) (hl : low < t*w)
    (ha : a+t*m < radix P n) (hb : b+(t+1)*m < radix P n)
    (hwq : q*2^w < radix P n) (base : MS.Base n s)
    (ra : s.reg 22 = a) (rb : s.reg 23 = b) (rm : s.reg 24 = m)
    (rw' : s.reg 25 = w) (rq : s.reg 26 = q) (ri : s.reg 27 = i)
    (rl : s.reg 28 = low) (hd : Digits s a m w t x) (hr : Residues s b m w t q x) :
    ∃ u ≤ 40, ∃ z, Exec P X Y tape readCmd s u z ∧ z.mem = s.mem ∧ MS.Stable s z 21 ∧
      z.reg 2 = x i / 2^low % q ∧ z.reg 3 = oneBit w low (x i) ∧
      z.reg 4 = partialLow w low (x i) := by
  refine ⟨21,by decide,_,straight_exec P X Y readList tape s,rfl,?_,?_⟩
  · intro j hj
    simp only [readList,calculate,Prim.eval,Data.write,
      show j ≠ 2 by omega, show j ≠ 3 by omega, show j ≠ 4 by omega,
      show j ≠ 5 by omega, show j ≠ 6 by omega, show j ≠ 7 by omega,
      show j ≠ 8 by omega, show j ≠ 10 by omega, show j ≠ 11 by omega,
      show j ≠ 12 by omega, show j ≠ 13 by omega, show j ≠ 14 by omega,
      show j ≠ 15 by omega, show j ≠ 16 by omega, show j ≠ 17 by omega,
      show j ≠ 18 by omega, show j ≠ 19 by omega, show j ≠ 20 by omega, if_false]
  have kk : low/w < t := (Nat.div_lt_iff_lt_mul hw).mpr hl
  have e : (low/w+1)*m ≤ t*m := Nat.mul_le_mul_right m kk
  have em := e
  rw [Nat.succ_mul] at em
  rw [Nat.succ_mul t] at hb
  have hm : 0 < m := by omega
  have l : low/w+1 ≤ (low/w+1)*m := Nat.le_mul_of_pos_right _ hm
  have c5 : low/w < radix P n := by omega
  have c7 : low/w*m < radix P n := by omega
  have c8 : a+low/w*m < radix P n := by omega
  have c10 : a+low/w*m+i < radix P n := by omega
  have c11 : low/w+1 < radix P n := by omega
  have c11m : (low/w+1)*m < radix P n := by omega
  have c11b : b+(low/w+1)*m < radix P n := by omega
  have c11i : b+(low/w+1)*m+i < radix P n := by omega
  have ww : 2^w < radix P n := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hq) hwq
  have wsmall : w < 2^w := Nat.lt_two_pow_self
  have cq : q < radix P n := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos w)) hwq
  have c20 : 2 < radix P n := lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0<2) hw) ww
  have rr := Nat.mod_lt low hw
  have c6 : low%w < radix P n := by omega
  have c15 : w-low%w < radix P n := by omega
  have hsub : w+radix P n - low%w = w-low%w+radix P n := by omega
  have c14 : 2^(low%w) < radix P n :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) rr.le) ww
  have hp : 2^(w-low%w) ≤ 2^w := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
  have c16 := hp.trans_lt ww
  have hs : stored w q (x i) (low/w+1) < q := Nat.mod_lt _ hq
  have c12 := hs.trans cq
  have hdig : block w (low/w) (x i) < 2^w := Nat.mod_lt _ (Nat.two_pow_pos _)
  have c13 := hdig.trans ww
  have hh : block w (low/w) (x i) / 2^(low%w) < 2^(w-low%w) := by
    change partialHigh w low (x i) < _
    rw [partial_high_eq hw]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have c17 := hh.trans c16
  have hcap := ((Nat.mul_le_mul_right (2^(w-low%w)) (Nat.succ_le_of_lt hs)).trans
    (Nat.mul_le_mul_left q hp)).trans_lt hwq
  rw [Nat.succ_mul] at hcap
  have c18 : stored w q (x i) (low/w+1)*2^(w-low%w) < radix P n :=
    (Nat.le_add_right _ _).trans_lt hcap
  have c19 : stored w q (x i) (low/w+1)*2^(w-low%w)+
      block w (low/w) (x i) / 2^(low%w) < radix P n := by omega
  have ans : (stored w q (x i) (low/w+1)*2^(w-low%w)+
      block w (low/w) (x i) / 2^(low%w))%q = x i/2^low%q := by
    change (_ + partialHigh w low (x i))%q = _
    have es : low/w * w + low%w = low := by rw [Nat.mul_comm,Nat.div_add_mod]
    unfold stored
    rw [partial_high_eq hw,Nat.succ_mul,show low/w*w+w=low+(w-low%w) by omega]
    exact append_mod q (x i) low (w-low%w)
  have c2 := (Nat.mod_lt (x i/2^low) hq).trans cq
  have c3 := (Nat.mod_lt (block w (low/w) (x i) / 2^(low%w)) (by decide : 0<2)).trans c20
  have c4 := (Nat.mod_lt (block w (low/w) (x i)) (Nat.two_pow_pos (low%w))).trans c14
  simp (config := {decide := true}) only [readList,calculate,Prim.eval,Data.write,Op.eval,
    if_false,if_true,ra,rb,rm,rw',rq,ri,rl,base.2.1,Nat.shiftLeft_eq,one_mul,hsub,
    Nat.add_mod_right,hd _ kk _ hi,hr _ (Nat.succ_le_of_lt kk) _ hi,
    Nat.mod_eq_of_lt c5,Nat.mod_eq_of_lt c6,Nat.mod_eq_of_lt c7,Nat.mod_eq_of_lt c8,
    Nat.mod_eq_of_lt c10,Nat.mod_eq_of_lt c11,Nat.mod_eq_of_lt c11m,Nat.mod_eq_of_lt c11b,
    Nat.mod_eq_of_lt c11i,Nat.mod_eq_of_lt c12,Nat.mod_eq_of_lt c13,Nat.mod_eq_of_lt c14,
    Nat.mod_eq_of_lt c15,Nat.mod_eq_of_lt c16,Nat.mod_eq_of_lt c17,Nat.mod_eq_of_lt c18,
    Nat.mod_eq_of_lt c19,Nat.mod_eq_of_lt c20,ans,Nat.mod_eq_of_lt c2,Nat.mod_eq_of_lt c3,
    Nat.mod_eq_of_lt c4,oneBit,partialHigh,partialLow,suffix,and_self]

end XYSort.RAM.WT
end

-- Solutions.BlockCarry
section
namespace XYSort.RAM.WT
open Carry
theorem tail_carry {w : ℕ} (hw : 0 < w) (s a b : ℕ) :
    (partialLow w s a + partialLow w s b + carry (s/w*w) a b) / 2^(s%w) = carry s a b := by
  let l := s/w*w
  let d := s%w
  have e : l+d = s := by dsimp [l,d]; rw [Nat.mul_comm,Nat.div_add_mod]
  have eq (x : ℕ) : x / 2^l = partialLow w s x + 2^d * (x / 2^s) := by
    rw [partial_low_eq hw,Carry.segment]
    have hh : x / 2^s = x / 2^l / 2^d := by
      rw [Nat.div_div_eq_div_mul,← Nat.pow_add,e]
    rw [hh]
    exact (Nat.mod_add_div (x / 2^l) (2^d)).symm
  have sum := div_sum l a b
  rw [eq a,eq b,eq (a+b),div_sum s] at sum
  have low : partialLow w s (a+b) < 2^d := suffix_lt _ _
  let u := partialLow w s a + partialLow w s b + carry l a b
  have form : u = partialLow w s (a+b) + 2^d * carry s a b := by
    dsimp only [u]
    rw [Nat.mul_add,Nat.mul_add] at sum
    omega
  change u / 2^d = _
  rw [form,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt low,Nat.zero_add]

theorem lookup_residue (q low a b : ℕ) :
    (a / 2^low % q + b / 2^low % q + carry low a b) % q =
       (a+b)/2^low % q := by
  rw [div_sum, Nat.add_mod (a / 2^low + b / 2^low), Nat.add_mod (a / 2^low), Nat.add_mod (_ % q + _ % q)]

theorem lookup_one_bit (w low a b : ℕ) (hw : 0 < w) :
    (oneBit w low a + oneBit w low b + carry low a b) % 2 =
      (a+b)/2^low % 2 := by
  rw [oneBit_eq hw,oneBit_eq hw,lookup_residue]

theorem carry_le (s a b : ℕ) : carry s a b ≤ 1 := by
  unfold carry; split <;> decide

theorem bits_le (s w a : ℕ) : oneBit w s a < 2 := Nat.mod_lt _ (by decide)

end XYSort.RAM.WT
end

-- Solutions.FinishCarry
section
namespace XYSort.RAM.WT
open Carry
theorem finish_correct {n : ℕ} (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
    (s : Data) (w q low a b : ℕ) (hw : 0 < w) (hq : 0 < q)
    (hwB : 2*2^w+2 < radix P n) (hqB : 2*q+2 < radix P n)
    (base : MS.Base n s) (rw' : s.reg 25=w) (rq : s.reg 26=q) (rl : s.reg 28=low)
    (rc : s.reg 31=carry (low/w*w) a b)
    (ra : s.reg 32=a/2^low%q) (rba : s.reg 33=oneBit w low a)
    (rla : s.reg 34=partialLow w low a) (rb : s.reg 2=b/2^low%q)
    (rbb : s.reg 3=oneBit w low b) (rlb : s.reg 4=partialLow w low b) :
    ∃ u ≤ 30, ∃ z, Exec P X Y tape finishCmd s u z ∧ z.mem = s.mem ∧ MS.Stable s z 21 ∧
      z.reg 2 = (a+b)/2^low%q ∧ z.reg 3 = (a+b)/2^low%2 := by
  refine ⟨12,by decide,_,straight_exec P X Y finishList tape s,rfl,?_,?_⟩
  · intro j hj
    simp only [finishList,calculate,Prim.eval,Data.write,show j ≠ 2 by omega,
      show j ≠ 3 by omega,show j ≠ 5 by omega,show j ≠ 6 by omega,
      show j ≠ 7 by omega,if_false]
  have hw2 : w < 2^w := Nat.lt_two_pow_self
  have hrem := Nat.mod_lt low hw
  have hpow : 2^(low%w) ≤ 2^w := Nat.pow_le_pow_right (by decide) hrem.le
  have hla : partialLow w low a < 2^(low%w) := suffix_lt _ _
  have hlb : partialLow w low b < 2^(low%w) := suffix_lt _ _
  have hc := carry_le (low/w*w) a b
  have hl := carry_le low a b
  have ha := Nat.mod_lt (a/2^low) hq
  have hb := Nat.mod_lt (b/2^low) hq
  have hba := bits_le low w a
  have hbb := bits_le low w b
  have c5 : low%w < radix P n := by omega
  have c5' : 2^(low%w) < radix P n := by omega
  have c6 : partialLow w low a + partialLow w low b < radix P n := by omega
  have c6' : partialLow w low a + partialLow w low b + carry (low/w*w) a b < radix P n := by omega
  have c6'' : carry low a b < radix P n := by omega
  have c2 : a/2^low%q + b/2^low%q < radix P n := by omega
  have c2' : a/2^low%q + b/2^low%q + carry low a b < radix P n := by omega
  have c2'' := (Nat.mod_lt ((a+b)/2^low) hq).trans (show q < radix P n by omega)
  have c7 : 2 < radix P n := by omega
  have c3 : oneBit w low a + oneBit w low b < radix P n := by omega
  have c3' : oneBit w low a + oneBit w low b + carry low a b < radix P n := by omega
  have c3'' := (Nat.mod_lt ((a+b)/2^low) (by decide : 0<2)).trans c7
  simp (config := {decide := true}) only [finishList,calculate,Prim.eval,Data.write,Op.eval,
    if_false,if_true,rw',rq,rl,rc,ra,rba,rla,rb,rbb,rlb,base.2.1,Nat.shiftLeft_eq,one_mul,
    Nat.mod_eq_of_lt c5,Nat.mod_eq_of_lt c5',Nat.mod_eq_of_lt c6,Nat.mod_eq_of_lt c6',
    tail_carry hw,Nat.mod_eq_of_lt c6'',Nat.mod_eq_of_lt c2,Nat.mod_eq_of_lt c2',
    lookup_residue,Nat.mod_eq_of_lt c2'',Nat.mod_eq_of_lt c7,Nat.mod_eq_of_lt c3,
    Nat.mod_eq_of_lt c3',lookup_one_bit w low a b hw,Nat.mod_eq_of_lt c3'',and_self]

end XYSort.RAM.WT
end

-- Solutions.SumRead
section
namespace XYSort.RAM.WT
open Carry MS
def LookupRegs (s : Data) (n a b r w q i j low : ℕ) :=
  Base n s ∧ s.reg 22 = a ∧ s.reg 23 = b ∧ s.reg 24 = 3*n ∧ s.reg 25 = w ∧
  s.reg 26 = q ∧ s.reg 27 = i ∧ s.reg 28 = low ∧ s.reg 29 = n+j ∧ s.reg 30 = r

theorem Tables.move {s z : Data} {n a b r w t q : ℕ} {x : ℕ → ℕ}
    (tab : Tables s n a b r w t q x) (mem : z.mem = s.mem) :
    Tables z n a b r w t q x := by
  unfold Tables Digits Residues Ranks Index at *
  rw [mem]
  exact tab

set_option maxHeartbeats 1200000 in
theorem sum_correct {n : ℕ} (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
    (s : Data) (a b r w t q i j low : ℕ) (x : ℕ → ℕ)
    (hw : 0 < w) (hq : 0 < q) (hi : i < n) (hj : j < n) (hl : low < t*w)
    (ha : a+t*(3*n) < radix P n) (hb : b+(t+1)*(3*n) < radix P n)
    (hr : r+(t+1)*(3*n) < radix P n)
    (hwq : q*2^w < radix P n) (hwB : 2*2^w+2 < radix P n) (hqB : 2*q+2 < radix P n)
    (regs : LookupRegs s n a b r w q i j low) (tab : Tables s n a b r w t q x) :
    ∃ u ≤ 134, ∃ z, Exec P X Y tape sumCmd s u z ∧ z.mem = s.mem ∧ Stable s z 34 ∧
      z.reg 2 = (x i+x (n+j))/2^low%q ∧ z.reg 3 = (x i+x (n+j))/2^low%2 := by
  obtain ⟨base,ra,rb,rm,rw',rq,ri,rl,rj,rr⟩ := regs
  obtain ⟨u,hu,y,exy,my,sy,cy⟩ := boundary_correct P X Y tape s r w t i j low x
    hw hi hj hl hr base rm rw' ri rl rj rr tab.2.2.1 (tab.2.2.2.1 j hj) (tab.2.2.2.2 j hj)
  have by' : Base n y := ⟨(sy 0 (by decide)).trans base.1,
    (sy 1 (by decide)).trans base.2.1,(sy 9 (by decide)).trans base.2.2⟩
  have ty := tab.move my
  obtain ⟨v,hv,d,exd,md,sd,cd,bd,ld⟩ := read_correct P X Y (dropTape tape u)
    y a b (3*n) w t q i low x hw hq (by omega) hl ha hb hwq by'
    ((sy 22 (by decide)).trans ra) ((sy 23 (by decide)).trans rb)
    ((sy 24 (by decide)).trans rm) ((sy 25 (by decide)).trans rw')
    ((sy 26 (by decide)).trans rq) ((sy 27 (by decide)).trans ri)
    ((sy 28 (by decide)).trans rl) ty.1 ty.2.1
  let tape' := dropTape (dropTape tape u) v
  let e := calculate P X Y tape' d saveList
  have exe : Exec P X Y tape' (straight saveList) d 4 e := straight_exec P X Y saveList tape' d
  have me : e.mem = d.mem := rfl
  have se (k : ℕ) (hk : k ≠ 27 ∧ k ≠ 32 ∧ k ≠ 33 ∧ k ≠ 34) : e.reg k = d.reg k := by
    simp only [e,saveList,calculate,Prim.eval,Data.write,hk.1,hk.2.1,hk.2.2.1,hk.2.2.2,if_false]
  have keep (k : ℕ) (hk : k<2 ∨ k=9 ∨ 21<k ∧ k≠27 ∧ k≠31 ∧ k≠32 ∧ k≠33 ∧ k≠34) :
      e.reg k = s.reg k := (se k (by omega)).trans ((sd k (by omega)).trans (sy k (by omega)))
  have be : Base n e := ⟨(keep 0 (by decide)).trans base.1,(keep 1 (by decide)).trans base.2.1,
    (keep 9 (by decide)).trans base.2.2⟩
  have e25 := (keep 25 (by decide)).trans rw'
  have e26 := (keep 26 (by decide)).trans rq
  have e28 := (keep 28 (by decide)).trans rl
  have e31 := (se 31 (by decide)).trans ((sd 31 (by decide)).trans cy)
  have d9 := (sd 9 (by decide)).trans by'.2.2
  have d29 := (sd 29 (by decide)).trans ((sy 29 (by decide)).trans rj)
  have l1 := Nat.le_mul_of_pos_left (3*n) (show 0<t+1 by omega)
  have cj : n+j < radix P n := by omega
  have cr := (Nat.mod_lt (x i / 2 ^ low) hq).trans (show q < radix P n by omega)
  have cb := (bits_le low w (x i)).trans (show 2 < radix P n by omega)
  have cl : partialLow w low (x i) < radix P n :=
    (suffix_lt _ _).trans_le ((Nat.pow_le_pow_right (by decide : 0<2) (Nat.mod_lt low hw).le).trans
      (show 2^w ≤ radix P n by omega))
  have saved : e.reg 27 = n+j ∧ e.reg 32 = x i/2^low%q ∧ e.reg 33 = oneBit w low (x i) ∧
      e.reg 34 = partialLow w low (x i) := by
    simp (config := {decide := true}) only [e,saveList,calculate,Prim.eval,Data.write,Op.eval,if_true,
      if_false,cd,bd,ld,d29,d9,Nat.add_zero,Nat.mod_eq_of_lt cj,Nat.mod_eq_of_lt cr,
      Nat.mod_eq_of_lt cb,Nat.mod_eq_of_lt cl,and_self]
  have te := ty.move (me.trans md)
  obtain ⟨p,hp,f,exf,mf,sf,cf,bf,lf⟩ := read_correct P X Y (dropTape tape' 4)
    e a b (3*n) w t q (n+j) low x hw hq (by omega) hl ha hb hwq be
    ((keep 22 (by decide)).trans ra) ((keep 23 (by decide)).trans rb)
    ((keep 24 (by decide)).trans rm) e25 e26 saved.1 e28 te.1 te.2.1
  have bf' : Base n f := ⟨(sf 0 (by decide)).trans be.1,(sf 1 (by decide)).trans be.2.1,
      (sf 9 (by decide)).trans be.2.2⟩
  obtain ⟨k,hk,z,exz,mz,sz,cz,bz⟩ := finish_correct P X Y (dropTape (dropTape tape' 4) p)
    f w q low (x i) (x (n+j)) hw hq hwB hqB bf'
    ((sf 25 (by decide)).trans e25) ((sf 26 (by decide)).trans e26)
    ((sf 28 (by decide)).trans e28) ((sf 31 (by decide)).trans e31)
    ((sf 32 (by decide)).trans saved.2.1) ((sf 33 (by decide)).trans saved.2.2.1)
    ((sf 34 (by decide)).trans saved.2.2.2) cf bf lf
  refine ⟨u+(v+(4+(p+k))), by omega,z,.seq exy (.seq exd (.seq exe (.seq exf exz))),
    mz.trans (mf.trans (me.trans (md.trans my))),?_,cz,bz⟩
  intro l h
  exact (sz l (by omega)).trans ((sf l (by omega)).trans (keep l (by omega)))

end XYSort.RAM.WT
end

-- Solutions.IndexBuild
section
namespace XYSort.RAM.WT
open Carry MS
theorem Base.stays {n k : ℕ} {s z : Data} (b : MS.Base n s) (u : Stable s z k) : MS.Base n z :=
  ⟨(u 0 (by omega)).trans b.1,(u 1 (by omega)).trans b.2.1,(u 9 (by omega)).trans b.2.2⟩

theorem augment_head {n w t j : ℕ} {x : ℕ → ℕ} (h : j < 2*n) :
    augment n w t x j = x j := if_pos h

theorem Built.frame {s z : Data} {n a w t q : ℕ} {x : ℕ → ℕ} (h : Built s n a w t q x)
    (hf : ∀ i < after n a w t, z.mem i = s.mem i) : Built z n a w t q x := by
  have pow := Nat.two_pow_pos w
  have r := h.2.2.1
  refine ⟨?_,?_,?_,h.2.2.2⟩
  · intro k hk j hj
    have le := Nat.mul_le_mul_right (3*n) (show k+1 ≤ t from hk)
    rw [Nat.succ_mul] at le
    rw [hf _ (by unfold after workAddr rankAddr resAddr; omega),h.1 _ hk _ hj]
  · intro k hk j hj
    have le := Nat.mul_le_mul_right (3*n) hk
    rw [hf _ (by unfold after workAddr rankAddr; rw [Nat.succ_mul t]; omega),h.2.1 _ hk _ hj]
  · intro k hk
    obtain ⟨xs,perm,ord,ind⟩ := r k hk
    refine ⟨xs,perm,ord,?_⟩
    intro j hj
    have lim : xs[j] < 3*n := List.mem_range.mp (perm.mem_iff.mp (List.getElem_mem hj))
    have le := Nat.mul_le_mul_right (3*n) hk
    rw [hf _ (by unfold after workAddr; rw [Nat.succ_mul t]; omega),ind j hj]

end XYSort.RAM.WT
end

-- Solutions.SmallLists
section
namespace XYSort
open Finset Filter
namespace Small
variable {n : ℕ}
end Small
theorem modelBits_eventually :
    ∀ᶠ n : ℕ in atTop, modelBits n ≤ n^2 ∧ modelBits n + 3 ≤ 120000002*n*ell n := by
  filter_upwards [eventually_polylog 120000002 1 (by decide),
    eventually_ge_atTop 120000000] with n h hn
  rw [pow_one] at h
  have he := (parameter_bounds (show 2 ≤ n by omega)).1
  have h₁ : 120000002*n*ell n ≤ n^2 := by
    rw [mul_right_comm,pow_two]
    exact Nat.mul_le_mul_right _ h
  have h₂ := Nat.mul_le_mul hn he
  have h₃ : modelBits n + 3 ≤ 120000002*n*ell n := by
    rw [modelBits,if_pos hn,mul_assoc,mul_assoc]
    omega
  exact ⟨(Nat.le_add_right _ 3).trans (h₃.trans h₁),h₃⟩

end XYSort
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

end XYSort.RAM
end

-- Solutions.DualBuild
section
namespace XYSort.RAM.WT
open MS
theorem start_le (n a w t : ℕ) : a+t*(3*n) ≤ after n a w t := by
  unfold after workAddr rankAddr resAddr
  have := Nat.two_pow_pos w
  omega

def nextFree (n a : ℕ) := after n (second n a) (ell n) (blocks n)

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

theorem dual_space {n a : ℕ} (hn : 120000000 ≤ n) :
    nextFree n a ≤ a + 3000000000*n^2 := by
  have pow := (width hn).2.1
  have nl : n ≤ n^2 := Nat.le_self_pow (by decide) _
  have el : blocks n*(3*n) ≤ 360000003*n^2 := by
    unfold blocks
    rw [show (120000000*n+6)*(3*n) = 360000000*n^2+18*n by ring]
    have e : 6*n ≤ n^2 := by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  have el' := Nat.succ_mul (blocks n) (3*n)
  unfold nextFree second after workAddr rankAddr resAddr
  have bl : blocks n ≤ 120000001*n := by unfold blocks; omega
  change (blocks n+1)*(3*n) = _ at el'
  omega

end XYSort.RAM.WT
end

-- Solutions.ModelSpace
section
namespace XYSort.RAM.WT
structure Fits (P : Program) (n a q : ℕ) : Prop where
  big : 3*2^ell n+2 < radix P n
  t : blocks n < radix P n
  d : modelBits n+3 < radix P n
  first : after n a (ell n) (blocks n) < radix P n
  b : second n a < radix P n
  last : nextFree n a < radix P n
  prod : q*2^ell n < radix P n
  twice : 2*q+2 < radix P n

theorem model_space {n a q : ℕ} {P : Program} (hn : 120000000 ≤ n) (hf : 70 ≤ P.factor)
    (ha : a ≤ n^5) (small : q ≤ n^60) : Fits P n a q := by
  have h1 : 1 ≤ n := by omega
  have sz := (width hn).2.1
  have h := radix_power_lt P n (a := 70) (by omega)
  have h25 : 3000000000*n^2 ≤ n^5 := by
    rw [show 5=3+2 by decide,Nat.pow_add]
    exact Nat.mul_le_mul_right _ ((show 3000000000 ≤ 2000^3 by decide).trans
      (Nat.pow_le_pow_left (by omega : 2000 ≤ n) 3))
  have h5 : 2*n^5 ≤ n^70 := by
    rw [show 70=65+5 by decide,Nat.pow_add]
    exact Nat.mul_le_mul_right _ ((show 2 ≤ n by omega).trans (Nat.le_self_pow (by decide) _))
  have h2 : n ≤ n^2 := Nat.le_self_pow (by decide) _
  have h60 : 4*n^60 ≤ n^70 := by
    rw [show 70=10+60 by decide,Nat.pow_add]
    exact Nat.mul_le_mul_right _ ((show 4 ≤ n by omega).trans (Nat.le_self_pow (by decide) _))
  have nn : n ≤ n^60 := Nat.le_self_pow (by decide) _
  have last := dual_space (a := a) hn
  have fr := start_le n (second n a) (ell n) (blocks n)
  have f : second n a ≤ nextFree n a := (Nat.le_add_right _ _).trans fr
  have front : after n a (ell n) (blocks n) + blocks n ≤ nextFree n a := f
  have bd : modelBits n+3 < n^5 := by
    have el : ell n ≤ 4*n := le_trans (Nat.lt_two_pow_self.le) sz.le
    have lm := Nat.mul_le_mul_left (120000000*n) el
    rw [show 120000000*n*(4*n)=480000000*n^2 by ring] at lm
    rw [modelBits,if_pos hn]
    omega
  refine ⟨by omega,by omega,by omega,by omega,by omega,by omega,?_,by omega⟩
  refine (Nat.mul_le_mul small sz.le).trans_lt (lt_of_le_of_lt ?_ h)
  rw [show 70=60+10 by decide,Nat.pow_add]
  apply Nat.mul_le_mul_left
  rw [show 10=9+1 by decide,Nat.pow_succ]
  exact Nat.mul_le_mul_right _ ((show 4 ≤ n by omega).trans (Nat.le_self_pow (by decide) _))

end XYSort.RAM.WT
end

-- Solutions.TrieBudget
section
namespace XYSort.Trie
variable {n : ℕ}
/-- The padded depth tree for the integer model has logarithmic height. -/
theorem model_height (hn : 2 ≤ n) :
    height (modelBits n + 3) + 1 ≤ 4 * ell n := by
  have he := (parameter_bounds hn).1
  have ht : 2*n ≤ 2^(ell n) := Nat.le_pow_clog (by decide) _
  let c := if 120000000 ≤ n then 120000000 else 2
  have hc : 2 ≤ c ∧ c ≤ n := by unfold c; split <;> omega
  have hn' : n ≤ 2^(ell n) := by omega
  have hu : c*n*ell n ≤ 2^(ell n) * 2^(ell n) * 2^(ell n) :=
    Nat.mul_le_mul (Nat.mul_le_mul (hc.2.trans hn') hn') Nat.lt_two_pow_self.le
  have hl := Nat.mul_le_mul (Nat.mul_le_mul hc.1 hn) he
  have bound : height (modelBits n + 3) ≤ ell n + ell n + ell n + 1 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_succ,pow_add,pow_add]
    change c*n*ell n+2+3+1 ≤ _
    omega
  omega

theorem model_candidate_bound (hn : 2 ≤ n) (H : Finset ℕ) (hH : H.card ≤ 72*(Lpar n)^22) :
    let D := modelBits n + 3
    (candidates D (depths D H)).card ≤ 2^10 * (ell n)^45 := by
  intro D
  apply (scale_candidates_card D H).trans
  apply (Nat.mul_le_mul (Nat.mul_le_mul_left 3 hH) (model_height hn)).trans
  calc
    _ = 864 * (ell n)^45 := by unfold Lpar; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide)

private theorem ell_le_double_log (n : ℕ) :
    ell n ≤ 2^(Nat.log 2 (Nat.log 2 n)+2) := by
  let m := Nat.log 2 n
  let k := Nat.log 2 m
  have h₁ : ell n ≤ m+2 := by
    apply Nat.clog_le_of_le_pow
    have : n < 2^(m+1) := Nat.lt_pow_succ_log_self (by decide) _
    rw [show m+2 = m+1+1 from rfl,pow_succ]
    omega
  have h₂ : m < 2^(k+1) := Nat.lt_pow_succ_log_self (by decide) _
  change ell n ≤ 2^(k+2)
  rw [show k+2 = k+1+1 from rfl,pow_succ]
  omega

/-- Two dictionary lookups per search round give O(log log n) lookups
for each retained list, including the case of an empty list. -/
theorem lookup_budget (hn : 2 ≤ n) (H : Finset ℕ) (hH : H.card ≤ 72*(Lpar n)^22) :
    let D := modelBits n + 3
    2 * (2 * Nat.clog 2 (candidates D (depths D H)).card + 1) ≤
      402 * (Nat.log 2 (Nat.log 2 n) + 1) := by
  intro D
  have bound : Nat.clog 2 (candidates D (depths D H)).card ≤
      10 + (Nat.log 2 (Nat.log 2 n)+2)*45 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add,pow_mul]
    exact (model_candidate_bound hn H hH).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (ell_le_double_log n) 45))
  omega

end XYSort.Trie
end

-- Solutions.QueryIndex
section
namespace XYSort.RAM.WT
open MS
set_option maxHeartbeats 900000 in
private theorem query_setup {n : ℕ} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) (src a w t q D i j k : ℕ)
    (hi : i<n) (hj : j<n) (hk : k≤D) (hDB : D < radix P n)
    (fit : after n a w t < radix P n) (small : q < radix P n)
    (base : MS.Base n s) (ra : s.reg src=a) (rt : s.reg 44=t) (rw' : s.reg 45=w)
    (rq : s.reg 46=q) (rd : s.reg 47=D) (ri : s.reg 51=i) (rj : s.reg 52=j)
    (rk : s.reg 53=k) :
    ∃ v, Exec P X Y tape (straight (querySetup src)) s 13 v ∧ v.mem=s.mem ∧
      Stable s v 37 ∧ LookupRegs v n a (resAddr n a t) (rankAddr n a t) w q i j (D-k) := by
  refine ⟨_,straight_exec P X Y (querySetup src) tape s,rfl,?_,?_⟩
  · intro l hl
    simp only [querySetup,calculate,Prim.eval,Data.write,show l ≠ 22 by omega,show l ≠ 23 by omega,
      show l ≠ 24 by omega,show l ≠ 25 by omega,show l ≠ 26 by omega,show l ≠ 27 by omega,
      show l ≠ 28 by omega,show l ≠ 29 by omega,show l ≠ 30 by omega,show l ≠ 2 by omega,if_false]
  have lt := Nat.le_mul_of_pos_right (t+1) (show 0 < 3*n by omega)
  have pow : w < 2^w := Nat.lt_two_pow_self
  unfold after workAddr rankAddr resAddr at fit
  have z3 : 3 < radix P n := by omega
  have za : a < radix P n := by omega
  have zm : 3*n < radix P n := by omega
  have zw : w < radix P n := by omega
  have zi : i < radix P n := by omega
  have zj : n+j < radix P n := by omega
  have zt1 : t+1 < radix P n := by omega
  have zl : t*(3*n) < radix P n := by omega
  have zb : a+t*(3*n) < radix P n := by omega
  have zk : (t+1)*(3*n) < radix P n := by omega
  have zr : a+t*(3*n)+(t+1)*(3*n) < radix P n := by omega
  have zs : (D+radix P n-k) % radix P n = D-k := by
    rw [show D+radix P n-k = radix P n+(D-k) by omega,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]
  simp (config := {decide := true}) only [LookupRegs,MS.Base,querySetup,calculate,Prim.eval,Op.eval,
    Data.write,if_true,if_false,base.1,base.2.1,base.2.2,ra,rt,rw',rq,rd,ri,rj,rk,Nat.add_zero,zs,
    Nat.mod_eq_of_lt z3,Nat.mod_eq_of_lt za,Nat.mod_eq_of_lt zm,Nat.mod_eq_of_lt zw,
    Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt zi,Nat.mod_eq_of_lt zj,Nat.mod_eq_of_lt zt1,
    Nat.mod_eq_of_lt zl,Nat.mod_eq_of_lt zb,Nat.mod_eq_of_lt zk,Nat.mod_eq_of_lt zr,
    rankAddr,resAddr,and_self]

theorem query_correct {n : ℕ} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) (src a w t q D i j k : ℕ) (x : ℕ → ℕ)
    (_hs : 42<src) (hw : 0<w) (hq : 0<q) (hi : i<n) (hj : j<n) (hk : k≤D)
    (hD : D<t*w) (hDB : D < radix P n) (fit : after n a w t < radix P n)
    (prod : q*2^w < radix P n) (hwB : 3*2^w+2 < radix P n) (hqB : 2*q+2 < radix P n)
    (base : MS.Base n s) (ra : s.reg src=a) (rt : s.reg 44=t) (rw' : s.reg 45=w)
    (rq : s.reg 46=q) (rd : s.reg 47=D) (ri : s.reg 51=i) (rj : s.reg 52=j)
    (rk : s.reg 53=k) (h : Built s n a w t q x) :
    ∃ u ≤ 160, ∃ z, Exec P X Y tape (queryCmd src) s u z ∧ z.mem=s.mem ∧ Stable s z 37 ∧
      z.reg 2=prefixBits D k (x i+x (n+j)) % q ∧ z.reg 3=prefixBits D k (x i+x (n+j)) % 2 := by
  obtain ⟨v,ev,mv,sv,regs⟩ := query_setup P X Y tape s src a w t q D i j k hi hj hk hDB
    fit (by omega) base ra rt rw' rq rd ri rj rk
  unfold Built at h
  unfold after workAddr rankAddr resAddr at fit
  obtain ⟨u,hu,z,ez,mz,sz,r,b⟩ := sum_correct P X Y (dropTape tape 13) v
    a (resAddr n a t) (rankAddr n a t) w t q i j (D-k) (augment n w t x)
    hw hq hi hj (by omega) (by omega) (by unfold resAddr; omega)
    (by unfold rankAddr resAddr; omega) prod (by omega) hqB regs (h.move mv)
  rw [augment_head (j:=i) (by omega),augment_head (j:=n+j) (by omega)] at r b
  refine ⟨13+u,by omega,z,.seq ev ez,mz.trans mv,?_,r,b⟩
  intro l hl
  exact (sz l (by omega)).trans (sv l hl)

theorem query43_safe : ClockSafe (queryCmd 43) := by unfold ClockSafe; decide +kernel

theorem query43_det : ClockDeterministic (queryCmd 43) := by unfold ClockDeterministic; decide +kernel

theorem query49_safe : ClockSafe (queryCmd 49) := by unfold ClockSafe; decide +kernel

theorem query49_det : ClockDeterministic (queryCmd 49) := by unfold ClockDeterministic; decide +kernel

end XYSort.RAM.WT
end

-- Solutions.PrefixIndex
section
namespace XYSort.RAM.WT
open MS Filter PrefixHash
variable {n : ℕ}
theorem read_safe (b : Bool) : ClockSafe (readAt b) := by
  cases b
  · exact query43_safe
  · exact query49_safe

theorem read_det (b : Bool) : ClockDeterministic (readAt b) := by
  cases b
  · exact query43_det
  · exact query49_det

theorem Ready.move {s z : Data} {a q : ℕ} {A B : Fin n → ℕ} (ok : Ready s a q A B)
    (mem : ∀ i < nextFree n a, z.mem i = s.mem i)
    (reg : ∀ j, j<2 ∨ j=9 ∨ 43≤j ∧ j≤49 → z.reg j=s.reg j) : Ready z a q A B := by
  have le : after n a (ell n) (blocks n) ≤ nextFree n a :=
    (Nat.le_add_right _ (blocks n)).trans ((Nat.le_add_right (second n a) _).trans
      (start_le n (second n a) (ell n) (blocks n)))
  exact ⟨⟨(reg 0 (by decide)).trans ok.base.1,(reg 1 (by decide)).trans ok.base.2.1,
    (reg 9 (by decide)).trans ok.base.2.2⟩,(reg 43 (by decide)).trans ok.r43,
    (reg 44 (by decide)).trans ok.r44,(reg 45 (by decide)).trans ok.r45,
    (reg 46 (by decide)).trans ok.r46,(reg 47 (by decide)).trans ok.r47,
    (reg 49 (by decide)).trans ok.r49,ok.pos,ok.small,
    ok.first.frame (fun i hi => mem i (hi.trans_le le)),ok.shifted.frame mem,ok.exactKeys⟩

theorem row_sum (A B : Fin n → ℕ) (p : Cell n) :
    rows A B p.1.val = A p.1 ∧ rows A B (n+p.2.val) = B p.2 := by
  simp [rows,p.1.isLt,show ¬ n+p.2.val<n by omega,p.2.isLt]

theorem Ready.query {a q : ℕ} {A B : Fin n → ℕ} {s : Data}
    (ok : Ready s a q A B) (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
    (hn : 120000000 ≤ n) (hf : 70 ≤ P.factor) (ha : a ≤ n^5)
    (b : Bool) (p : Cell n) (k : ℕ) (hk : k≤modelBits n+3)
    (ri : s.reg 51 = p.1.val) (rj : s.reg 52 = p.2.val) (rk : s.reg 53=k) :
    ∃ u ≤ 160, ∃ z, Exec P X Y tape (readAt b) s u z ∧ z.mem=s.mem ∧ Stable s z 37 ∧
      z.reg 2=representedPrefix (modelBits n+3) b k (sums A B p) % q ∧
      z.reg 3=representedPrefix (modelBits n+3) b k (sums A B p) % 2 := by
  have cap := model_space hn hf ha ok.small
  obtain ⟨hw,_,hd⟩ := width hn
  obtain ⟨ai,bj⟩ := row_sum A B p
  cases b
  · have h := query_correct P X Y tape s 43 a _ _ q _ _ _ k (rows A B) (by decide) hw ok.pos
      p.1.isLt p.2.isLt hk hd cap.d cap.first cap.prod cap.big cap.twice ok.base
      ok.r43 ok.r44 ok.r45 ok.r46 ok.r47 ri rj rk ok.first
    rw [ai,bj] at h
    exact h
  · have h := query_correct P X Y tape s 49 (second n a) _ _ q _ _ _ k
      (shiftRows n (modelBits n+3) (rows A B)) (by decide) hw ok.pos
      p.1.isLt p.2.isLt hk hd cap.d cap.last cap.prod cap.big cap.twice ok.base
      ok.r49 ok.r44 ok.r45 ok.r46 ok.r47 ri rj rk ok.shifted
    simp only [shiftRows,p.1.isLt,if_true,show ¬ n+p.2.val<n by omega,if_false,ai,bj,
      Nat.add_right_comm (A p.1) (thirdShift (modelBits n+3))] at h
    exact h

end XYSort.RAM.WT
end

-- Solutions.IndexLCP
section
namespace XYSort.RAM.WT
namespace PairQuery
variable {n : ℕ}
def Kept (s z : Data) :=
  z.mem = s.mem ∧ ∀ j, j<2 ∨ j=9 ∨ 40≤j ∧ j≠53 → z.reg j=s.reg j

theorem Kept.trans {s z u : Data} (h : Kept s z) (g : Kept z u) : Kept s u :=
  ⟨g.1.trans h.1,fun j hj => (g.2 j hj).trans (h.2 j hj)⟩

theorem Kept.ready {s z : Data} {a q : ℕ} {A B : Fin n → ℕ}
    (h : Kept s z) (ok : Ready s a q A B) : Ready z a q A B :=
  ok.move (fun i _ => congrFun h.1 i) (fun j hj => h.2 j (by omega))

def pack (n key i j l : ℕ) := ((key*n+j)*n+i)*n^3+l

private theorem append_lt {x y a b : ℕ} (hx : x < n^a) (hy : y < n^b) :
    x*n^b+y < n^(a+b) := by
  rw [Nat.pow_add]
  have h := Nat.mul_le_mul_right (n^b) (show x+1≤n^a from hx)
  rw [Nat.succ_mul] at h
  omega

private theorem packed_limit (P : Program) (_hn : 0 < n) (hf : 70 ≤ P.factor)
    {key i j l : ℕ} (keylt : key < n^60) (hi : i<n) (hj : j<n) (hl : l<n^3) :
    pack n key i j l < radix P n := by
  have a : key*n+j < n^61 := by simpa using append_lt keylt (show j<n^1 by simpa)
  have b : (key*n+j)*n+i < n^62 := by simpa using append_lt a (show i<n^1 by simpa)
  exact (append_lt b hl).trans (radix_power_lt P n (a := 65) (by omega))

def Hold (s z : Data) :=
  z.mem=s.mem ∧ ∀ k, k<2 ∨ k=9 ∨ 39≤k ∧ k≠51 ∧ k≠52 → z.reg k=s.reg k

theorem Hold.ready {s z : Data} {a q : ℕ} {A B : Fin n → ℕ}
    (h : Hold s z) (ok : Ready s a q A B) : Ready z a q A B :=
  ok.move (fun i _ => congrFun h.1 i) (fun j hj => h.2 j (by omega))

private theorem save_correct (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data)
    (p p' : Cell n) (l key : ℕ) (hf : 70≤P.factor)
    (base : MS.Base n s) (r51 : s.reg 51=p.1.val) (r52 : s.reg 52=p.2.val)
    (r61 : s.reg 61=p'.1.val) (r62 : s.reg 62=p'.2.val)
    (r38 : s.reg 38=l) (r2 : s.reg 2=key) (kl : key < n^60) (ll : l < n^3) :
    ∃ z, Exec P X Y tape (straight save) s 10 z ∧ Hold s z ∧
      z.reg 51=p'.1.val ∧ z.reg 52=p'.2.val ∧ z.reg 38=pack n key p.1.val p.2.val l := by
  refine ⟨_,straight_exec P X Y save tape s,⟨rfl,?_⟩,?_⟩
  · intro k hk
    simp only [save,calculate,Prim.eval,Data.write,show k≠3 by omega,show k≠4 by omega,
      show k≠38 by omega,show k≠51 by omega,show k≠52 by omega,if_false]
  have hn := Nat.zero_lt_of_lt p.1.isLt
  have b := packed_limit P hn hf kl p.1.isLt p.2.isLt ll
  unfold pack at b
  have c := Nat.le_mul_of_pos_right ((key*n+p.2.val)*n+p.1.val) (Nat.pow_pos (n:=3) hn)
  have d := Nat.le_mul_of_pos_right (key*n+p.2.val) hn
  have h3 := radix_power_lt P n (a:=3) (by omega)
  have h2 := radix_power_lt P n (a:=2) (by omega)
  have h4 : key*n<radix P n := by omega
  have h5 : key*n+p.2.val<radix P n := by omega
  have h6 : (key*n+p.2.val)*n<radix P n := by omega
  have h7 : (key*n+p.2.val)*n+p.1.val<radix P n := by omega
  have h8 : ((key*n+p.2.val)*n+p.1.val)*n^3<radix P n := by omega
  have hi := p'.1.isLt.trans (input_fits P)
  have hj := p'.2.isLt.trans (input_fits P)
  simp (config := {decide := true}) only [save,calculate,Prim.eval,Data.write,Op.eval,
    if_true,if_false,base.1,base.2.2,r51,r52,r61,r62,r38,r2,← sq,← Nat.pow_succ,
    Nat.add_zero,Nat.mod_eq_of_lt h2,Nat.mod_eq_of_lt h3,Nat.mod_eq_of_lt h4,
    Nat.mod_eq_of_lt h5,Nat.mod_eq_of_lt h6,Nat.mod_eq_of_lt h7,Nat.mod_eq_of_lt h8,
    Nat.mod_eq_of_lt b,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj,pack,and_self]

private theorem restore_correct (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data)
    (p : Cell n) (l key : ℕ) (hf : 70≤P.factor)
    (base : MS.Base n s) (r38 : s.reg 38=pack n key p.1.val p.2.val l)
    (kl : key < n^60) (ll : l < n^3) :
    ∃ z, Exec P X Y tape (straight restore) s 8 z ∧ Hold s z ∧
      z.reg 51=p.1.val ∧ z.reg 52=p.2.val ∧ z.reg 38=l ∧ z.reg 3=key ∧ z.reg 2=s.reg 2 := by
  refine ⟨_,straight_exec P X Y restore tape s,⟨rfl,?_⟩,?_⟩
  · intro k hk
    simp only [restore,calculate,Prim.eval,Data.write,show k≠3 by omega,show k≠4 by omega,
      show k≠38 by omega,show k≠51 by omega,show k≠52 by omega,if_false]
  have hn := Nat.zero_lt_of_lt p.1.isLt
  have b := packed_limit P hn hf kl p.1.isLt p.2.isLt ll
  unfold pack at b
  have c := Nat.le_mul_of_pos_right ((key*n+p.2.val)*n+p.1.val) (Nat.pow_pos (n:=3) hn)
  have d := Nat.le_mul_of_pos_right (key*n+p.2.val) hn
  have h3 := radix_power_lt P n (a:=3) (by omega)
  have h2 := radix_power_lt P n (a:=2) (by omega)
  have h5 : key*n+p.2.val<radix P n := by omega
  have h7 : (key*n+p.2.val)*n+p.1.val<radix P n := by omega
  have hi := p.1.isLt.trans (input_fits P)
  have hj := p.2.isLt.trans (input_fits P)
  have hk := kl.trans (radix_power_lt P n (by omega))
  have hl := ll.trans h3
  have div (x y m : ℕ) (hy : y<m) : (x*m+y)/m=x := by
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ (by omega),Nat.div_eq_of_lt hy,zero_add]
  have rem (x y m : ℕ) (hy : y<m) : (x*m+y)%m=y := by
    rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hy]
  simp (config := {decide := true}) only [restore,calculate,Prim.eval,Data.write,Op.eval,
    if_true,if_false,base.1,r38,pack,← sq,← Nat.pow_succ,div _ _ _ ll,rem _ _ _ ll,
    div _ _ _ p.1.isLt,rem _ _ _ p.1.isLt,div _ _ _ p.2.isLt,rem _ _ _ p.2.isLt,
    Nat.mod_eq_of_lt h2,Nat.mod_eq_of_lt h3,Nat.mod_eq_of_lt h5,Nat.mod_eq_of_lt h7,
    Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt hk,Nat.mod_eq_of_lt hl,and_self]

set_option maxHeartbeats 1000000 in
theorem compareAt_correct {a q : ℕ} {A B : Fin n → ℕ} {s : Data}
    (ok : Ready s a q A B) (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
    (hn : 120000000 ≤ n) (hf : 70 ≤ P.factor) (ha : a ≤ n^5)
    (b : Bool) (p p' : Cell n) (k : ℕ) (hk : k≤modelBits n+3)
    (r51 : s.reg 51=p.1.val) (r52 : s.reg 52=p.2.val) (r53 : s.reg 53=k)
    (r61 : s.reg 61=p'.1.val) (r62 : s.reg 62=p'.2.val) (ll : s.reg 38<n^3) :
    ∃ t ≤ 338, ∃ z, Exec P X Y tape (compareAt b) s t z ∧ Kept s z ∧
      z.reg 38=s.reg 38 ∧ z.reg 39=s.reg 39 ∧ z.reg 53=k ∧
      z.reg 3=PrefixHash.representedPrefix (modelBits n+3) b k (sums A B p) % q ∧
      z.reg 2=PrefixHash.representedPrefix (modelBits n+3) b k (sums A B p') % q := by
  obtain ⟨u,hu,y,ey,my,sy,hy,_⟩ := ok.query P X Y tape hn hf ha b p k hk r51 r52 r53
  let key := PrefixHash.representedPrefix (modelBits n+3) b k (sums A B p) % q
  have kl : key<n^60 := (Nat.mod_lt _ ok.pos).trans_le ok.small
  have ry := ok.move (fun i _ => congrFun my i) (fun j hj => sy j (by omega))
  obtain ⟨d,ed,hd,d51,d52,d38⟩ := save_correct P X Y (dropTape tape u) y p p' _ key hf ry.base
    ((sy 51 (by decide)).trans r51) ((sy 52 (by decide)).trans r52)
    ((sy 61 (by decide)).trans r61) ((sy 62 (by decide)).trans r62)
    (sy 38 (by decide)) hy kl ll
  have d53 := (hd.2 53 (by decide)).trans ((sy 53 (by decide)).trans r53)
  let w := dropTape (dropTape tape u) 10
  obtain ⟨v,hv,e,ee,me,se,he,_⟩ := (hd.ready ry).query P X Y w hn hf ha b p' k hk d51 d52 d53
  have re := (hd.ready ry).move (fun i _ => congrFun me i) (fun j hj => se j (by omega))
  obtain ⟨z,ez,hz,z51,z52,z38,z3,z2⟩ := restore_correct P X Y (dropTape w v) e p _ key hf
    re.base ((se 38 (by decide)).trans d38) kl ll
  have retain (j : ℕ) (hj : j<2 ∨ j=9 ∨ 39≤j ∧ j≠51 ∧ j≠52) : z.reg j=s.reg j :=
    (hz.2 j hj).trans ((se j (by omega)).trans ((hd.2 j hj).trans (sy j (by omega))))
  refine ⟨u+(10+(v+8)),by omega,z,.seq ey (.seq ed (.seq ee ez)),⟨hz.1.trans
    (me.trans (hd.1.trans my)),?_⟩,z38,retain 39 (by decide),(retain 53 (by decide)).trans r53,z3,z2.trans he⟩
  intro j hj
  by_cases h51 : j=51
  · subst j; exact z51.trans r51.symm
  by_cases h52 : j=52
  · subst j; exact z52.trans r52.symm
  exact retain j (by omega)

theorem same_prefix {a q : ℕ} {A B : Fin n → ℕ} {s : Data}
    (ok : Ready s a q A B) (fit : ∀ p, sums A B p < 2^modelBits n)
    (b : Bool) (p p' : Cell n) (k : ℕ) (hk : k≤modelBits n+3) :
    let D := modelBits n+3
    let f := Trie.reprValues (sums A B) D b
    PrefixHash.representedPrefix D b k (sums A B p) % q =
      PrefixHash.representedPrefix D b k (sums A B p') % q ↔ k ≤ lcp D (f p) (f p') := by
  intro D f
  rw [ok.exactKeys b k hk p p']
  have eq (i : Cell n) : PrefixHash.representedPrefix D b k (sums A B i) =
      prefixBits D k (f i) := by cases b <;> rfl
  rw [eq,eq]
  have bd (i : Cell n) : f i < 2^D := by
    cases b
    · exact (fit i).trans_le (Nat.pow_le_pow_right (by decide) (by unfold D; omega))
    · exact shifted_fits (fit i)
  exact ⟨le_lcp hk,fun h => prefixBits_shorten h (lcp_le _ _ _) (lcp_eq (bd p) (bd p'))⟩

private theorem adjust_correct (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
    (s : Data) (k : ℕ) (hk : 0<k) (room : k+1<radix P n)
    (base : MS.Base n s) (r53 : s.reg 53=k) :
    ∃ u ≤ 4, ∃ z, Exec P X Y tape adjust s u z ∧ Kept s z ∧
       z.reg 38 = (if s.reg 3=s.reg 2 then k+1 else s.reg 38) ∧
       z.reg 39 = (if s.reg 3=s.reg 2 then s.reg 39 else k-1) := by
  have keep (j v : ℕ) (hj : j=38 ∨ j=39) : Kept s (s.write (radix P n) j v) :=
    ⟨rfl,fun i hi => if_neg (by omega)⟩
  have minus : (s.reg 53+radix P n-s.reg 1)%radix P n = k-1 := by
    rw [r53,base.2.1,show k+radix P n-1=k-1+radix P n by omega,
      Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  by_cases h : s.reg 3≤s.reg 2
  · by_cases h' : s.reg 2≤s.reg 3
    · have he := le_antisymm h h'
      refine ⟨3,by decide,_,.ifTrue h (.ifTrue h' (.prim (.bin 38 .add 53 1))),
        keep _ _ (Or.inl rfl),?_,?_⟩
      · change (s.reg 53+s.reg 1)%radix P n=_
        rw [if_pos he,r53,base.2.1,Nat.mod_eq_of_lt room]
      · rw [if_pos he]; rfl
    · have ne : s.reg 3≠s.reg 2 := by omega
      refine ⟨4,by decide,_,.ifTrue h (.ifFalse h' (.prim (.bin 39 .sub 53 1))),
        keep _ _ (Or.inr rfl),?_,?_⟩
      · rw [if_neg ne]; rfl
      · rw [if_neg ne]; exact minus
  · have ne : s.reg 3≠s.reg 2 := by omega
    refine ⟨3,by decide,_,.ifFalse h (.prim (.bin 39 .sub 53 1)),keep _ _ (Or.inr rfl),?_,?_⟩
    · rw [if_neg ne]; rfl
    · rw [if_neg ne]; exact minus

private theorem mid_correct (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
    (s : Data) (lo hi : ℕ) (fit : lo+hi < radix P n) (two : 2<radix P n)
    (hlo : s.reg 38=lo) (hhi : s.reg 39=hi) :
    ∃ z, Exec P X Y tape (straight midpoint) s 3 z ∧ Kept s z ∧
      z.reg 38=lo ∧ z.reg 39=hi ∧ z.reg 53=(lo+hi)/2 := by
  refine ⟨_,straight_exec P X Y midpoint tape s,⟨rfl,?_⟩,hlo,hhi,?_⟩
  · intro j hj
    simp only [midpoint,calculate,Data.write,Prim.eval,show j≠2 by omega,show j≠53 by omega,if_false]
  · have hh : (lo+hi)/2 < radix P n := by omega
    simp (config := {decide := true}) only [midpoint,calculate,Data.write,Prim.eval,Op.eval,
      if_true,if_false,hlo,hhi,Nat.mod_eq_of_lt fit,Nat.mod_eq_of_lt two,Nat.mod_eq_of_lt hh]

set_option maxHeartbeats 1000000 in
private theorem loop_correct {a q : ℕ} {A B : Fin n → ℕ}
    (P : Program) (X Y : Fin n → ℝ) (hn : 120000000 ≤ n) (hf : 70 ≤ P.factor)
    (ha : a ≤ n^5) (hd : modelBits n+3 ≤ n^2) (fit : ∀ p, sums A B p < 2^modelBits n)
    (b : Bool) (p p' : Cell n) (r : ℕ)
    (hr : r=lcp (modelBits n+3) (Trie.reprValues (sums A B) (modelBits n+3) b p)
                                (Trie.reprValues (sums A B) (modelBits n+3) b p'))
    (fuel : ℕ) (tape : ℕ → Fin (radix P n)) (s : Data) (lo hi : ℕ)
    (ok : Ready s a q A B) (r51 : s.reg 51=p.1.val) (r52 : s.reg 52=p.2.val)
    (r61 : s.reg 61=p'.1.val) (r62 : s.reg 62=p'.2.val)
    (r38 : s.reg 38=lo+1) (r39 : s.reg 39=hi)
    (hl : lo≤r) (hu : r≤hi) (hm : hi≤modelBits n+3) (len : hi-lo+1≤2^fuel) :
    ∃ t ≤ 347*fuel+2, ∃ z, Exec P X Y tape (loop b) s t z ∧ Kept s z ∧ z.reg 39=r := by
  induction fuel generalizing tape s lo hi with
  | zero =>
    rw [Nat.pow_zero] at len
    exact ⟨2,by omega,s,.whileFalse (by omega),⟨rfl,fun _ _ => rfl⟩,by omega⟩
  | succ fuel ih =>
    by_cases more : lo<hi
    · rw [Nat.pow_succ] at len
      have n3 : 3*n^2 ≤ n^3 := by
        rw [Nat.pow_succ' (m := n) (n := 2)]
        exact Nat.mul_le_mul_right _ (by omega)
      have n2 : n ≤ n^2 := Nat.le_self_pow (by decide) _
      have nbound := radix_power_lt P n (a:=3) (by omega)
      let k := (lo+1+hi)/2
      have hk : lo<k ∧ k≤hi := by unfold k; omega
      obtain ⟨d,ed,dk,d38,d39,d53⟩ := mid_correct P X Y (dropTape tape 1) s (lo+1) hi
        (by omega) (by omega) r38 r39
      let w := dropTape (dropTape tape 1) 3
      obtain ⟨i,ic,u,eu,uk,u38,u39,u53,lkey,rkey⟩ := compareAt_correct (dk.ready ok)
        P X Y w hn hf ha b p p' k (by omega) ((dk.2 51 (by decide)).trans r51)
        ((dk.2 52 (by decide)).trans r52) d53 ((dk.2 61 (by decide)).trans r61)
        ((dk.2 62 (by decide)).trans r62) (by omega)
      have same : u.reg 3=u.reg 2 ↔ k≤r := by
        rw [lkey,rkey,hr]
        exact same_prefix ok fit b p p' k (by omega)
      have keep := dk.trans uk
      obtain ⟨j,jc,v,ev,vk,v38,v39⟩ := adjust_correct P X Y (dropTape w i) u k (by omega)
        (by omega) (keep.ready ok).base u53
      rw [u38,d38] at v38
      rw [u39,d39] at v39
      have low : v.reg 38=(if k≤r then k else lo)+1 := by split_ifs at * <;> omega
      have high : v.reg 39=(if k≤r then hi else k-1) := by split_ifs at * <;> omega
      have len' : (if k≤r then hi else k-1)-(if k≤r then k else lo)+1≤2^fuel := by
        unfold k
        split <;> omega
      let c := 3+(i+j)
      have keep' := keep.trans vk
      obtain ⟨t,tc,z,ez,zk,z39⟩ := ih (dropTape tape (1+c+1)) v _ _ (keep'.ready ok)
        ((keep'.2 51 (by decide)).trans r51) ((keep'.2 52 (by decide)).trans r52)
        ((keep'.2 61 (by decide)).trans r61) ((keep'.2 62 (by decide)).trans r62)
        low high (by split <;> omega) (by split <;> omega) (by split <;> omega) len'
      exact ⟨1+c+1+t,by unfold c; omega,z,.whileTrue (by omega) (.seq ed (.seq eu ev)) ez,
        keep'.trans zk,z39⟩
    · exact ⟨2,by omega,s,.whileFalse (by omega),⟨rfl,fun _ _ => rfl⟩,by omega⟩

end PairQuery
open PairQuery
theorem Ready.lcp_query {n a q : ℕ} {A B : Fin n → ℕ} {s : Data}
    (ok : Ready s a q A B) (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
    (hn : 120000000 ≤ n) (hf : 70 ≤ P.factor) (ha : a ≤ n^5)
    (hd : modelBits n+3 ≤ n^2) (fit : ∀ p, sums A B p < 2^modelBits n)
    (b : Bool) (p p' : Cell n) (r51 : s.reg 51=p.1.val) (r52 : s.reg 52=p.2.val)
    (r61 : s.reg 61=p'.1.val) (r62 : s.reg 62=p'.2.val) :
    let f := Trie.reprValues (sums A B) (modelBits n+3) b
    ∃ t ≤ 1000*ell n, ∃ z, Exec P X Y tape (lcpCmd b) s t z ∧ z.mem=s.mem ∧
      (∀ j, j<2 ∨ j=9 ∨ 40≤j ∧ j≠53 → z.reg j=s.reg j) ∧
      z.reg 2=lcp (modelBits n+3) (f p) (f p') := by
  intro f
  let D := modelBits n+3
  have fD : D < radix P n := hd.trans_lt (radix_power_lt P n (by omega))
  have one : 1 < radix P n := (show 1 < n by omega).trans (input_fits P)
  let d := calculate P X Y tape s PairQuery.init
  have ed : Exec P X Y tape (straight PairQuery.init) s 2 d :=
    straight_exec P X Y _ tape s
  have dk : Kept s d := by
    refine ⟨rfl,?_⟩
    intro j hj
    simp only [d,PairQuery.init,calculate,Prim.eval,Data.write,show j≠38 by omega,
      show j≠39 by omega,if_false]
  have d38 : d.reg 38 = 0+1 := Nat.mod_eq_of_lt one
  have d39 : d.reg 39 = D := by
    change (s.reg 47 + s.reg 9)%radix P n = _
    rw [ok.r47,ok.base.2.2,Nat.add_zero]
    exact Nat.mod_eq_of_lt fD
  have len : D-0+1 ≤ 2^(2*ell n) := by
    have cnt := Nat.pow_le_pow_left (show 2*n ≤ 2^ell n from Nat.le_pow_clog (by decide) _) 2
    rw [← pow_mul,Nat.mul_comm (ell n),Nat.mul_pow] at cnt
    have hi : 1≤n^2 := Nat.one_le_pow _ _ (by omega)
    change 4*n^2 ≤ _ at cnt
    unfold D
    omega
  obtain ⟨u,hu,v,ev,vk,v39⟩ := PairQuery.loop_correct P X Y hn hf ha hd fit b p p'
    (lcp D (f p) (f p')) rfl (2*ell n) (dropTape tape 2) d 0 D (dk.ready ok)
    ((dk.2 51 (by decide)).trans r51) ((dk.2 52 (by decide)).trans r52)
    ((dk.2 61 (by decide)).trans r61) ((dk.2 62 (by decide)).trans r62)
    d38 d39 (Nat.zero_le _) (lcp_le _ _ _) le_rfl len
  have w := dk.trans vk
  have he := (width hn).1
  refine ⟨2+(u+1),by omega,_,.seq ed (.seq ev (.prim (.bin 2 .add 39 9))),w.1,?_,?_⟩
  · intro j hj
    exact (if_neg (show j≠2 by omega)).trans (w.2 j hj)
  · change (v.reg 39+v.reg 9)%radix P n=_
    rw [v39,w.2 9 (by decide),ok.base.2.2,Nat.add_zero,Nat.mod_eq_of_lt ((lcp_le _ _ _).trans_lt fD)]

end XYSort.RAM.WT
end

-- Solutions.PacketIntervals
section
namespace XYSort.Trie
open Finset
open scoped Classical
/-- The two lower bounds in the sorted sequence of prefixes. -/
structure Cuts (v : ℕ → ℕ) (m D r y l h : ℕ) : Prop where
  order : l ≤ h
  end_le : h ≤ m
  left : ∀ i < m, i < l ↔ prefixBits D r (v i) < prefixBits D r y
  right : ∀ i < m, i < h ↔ prefixBits D r (v i) ≤ prefixBits D r y

/-- The middle cut separates the zero and one children. -/
structure Split (v : ℕ → ℕ) (m D r y l mid h : ℕ) : Prop extends Cuts v m D r y l h where
  lo : l ≤ mid
  hi : mid ≤ h
  middle : r < D → ∀ i < m, i < mid ↔ prefixBits D (r+1) (v i) ≤ 2*prefixBits D r y

def packetLo (l mid j : ℕ) := if j = 1 then mid else l

def packetHi (mid h j : ℕ) := if j = 0 then mid else h

variable {V : Type*} {S : Finset V} {f : V → ℕ} {a : ℕ → V} {v : ℕ → ℕ}
    {m D r y l mid h i : ℕ}
theorem Cuts.match_iff (c : Cuts v m D r y l h) (hi : i < m) :
    prefixBits D r (v i) = prefixBits D r y ↔ l ≤ i ∧ i < h := by
  have := c.left i hi
  have := c.right i hi
  omega

theorem SortedKeys.candidate (s : SortedKeys S f m a) (c : Cuts (f ∘ a) m D r y l h)
    {x : V} (hx : x ∈ prefixCandidates S f D r y) :
    ∃ i < m, a i=x ∧ (i+1=l ∨ i=l ∨ i+1=h ∨ i=h) := by
  obtain ⟨i,hi,rfl⟩ := s.onto x (prefixCandidates_subset _ _ _ _ _ hx)
  refine ⟨i,hi,rfl,?_⟩
  have mt (j : ℕ) (hj : j<m) : prefixBits D r (f (a j)) = prefixBits D r y ↔
      l ≤ j ∧ j < h := c.match_iff hj
  have lt (j : ℕ) (hj : j<m) : j < l ↔ prefixBits D r (f (a j)) < prefixBits D r y :=
    c.left j hj
  have gt (j : ℕ) (hj : j<m) : h ≤ j ↔ prefixBits D r y < prefixBits D r (f (a j)) :=
    not_lt.symm.trans ((not_congr (c.right j hj)).trans not_le)
  have := c.end_le
  simp only [prefixCandidates,firstBy,lastBy,prefixRange,mem_union,mem_filter] at hx
  rcases hx with ((⟨⟨_,eq⟩,mn⟩|⟨⟨_,eq⟩,mx⟩)|(⟨⟨_,le⟩,mx⟩|⟨⟨_,ge⟩,mn⟩))
  · obtain ⟨lw,up⟩ := (mt i hi).mp eq
    by_contra! bad
    have cmp := mn (a l) ⟨s.mem l (by omega),(mt l (by omega)).mpr (by omega)⟩
    exact (s.strict l i (by omega) hi).not_ge cmp
  · obtain ⟨lw,up⟩ := (mt i hi).mp eq
    by_contra! bad
    have cmp := mx (a (i+1)) ⟨s.mem _ (by omega),(mt _ (by omega)).mpr (by omega)⟩
    exact (s.strict i (i+1) (by omega) (by omega)).not_ge cmp
  · have : i < l := (lt i hi).mpr le
    have := c.order
    by_contra! bad
    have cmp := mx (a (i+1)) ⟨s.mem _ (by omega),(lt _ (by omega)).mp (by omega)⟩
    exact (s.strict i (i+1) (by omega) (by omega)).not_ge cmp
  · have : h ≤ i := (gt i hi).mpr ge
    by_contra! bad
    have cmp := mn (a h) ⟨s.mem h (by omega),(gt _ (by omega)).mp (by omega)⟩
    exact (s.strict h i (by omega) hi).not_ge cmp

theorem next_div_two (hr : r < D) (x : ℕ) :
    prefixBits D (r+1) x / 2 = prefixBits D r x := by
  unfold prefixBits
  rw [Nat.div_div_eq_div_mul,← Nat.pow_succ,show (D-(r+1)).succ = D-r by omega]

theorem Split.packet_cuts (sp : Split v m D r y l mid h) (j : ℕ) (hj : j < 3)
    (use : r < D ∨ j=2) :
    Cuts v m D (packetDepth D r j) (packetKey D r y j) (packetLo l mid j) (packetHi mid h j) := by
  by_cases two : j = 2
  · subst j
    exact sp.toCuts
  have rd := use.resolve_right two
  have key : prefixBits D (r+1) ((2*prefixBits D r y+j)*2^(D-(r+1))) = 2*prefixBits D r y+j :=
    Nat.mul_div_cancel _ (Nat.two_pow_pos _)
  have order := sp.lo
  have end_le := sp.hi.trans sp.end_le
  simp only [packetDepth,packetKey,if_neg two,min_eq_right (show r+1 ≤ D from rd)]
  rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
  · refine ⟨sp.lo,end_le,?_,?_⟩
    · intro i hi
      change i < l ↔ _
      rw [key,sp.left i hi]
      have := next_div_two rd (v i)
      omega
    · intro i hi
      change i < mid ↔ _
      rw [key,sp.middle rd i hi]
      omega
  · refine ⟨sp.hi,sp.end_le,?_,?_⟩
    · intro i hi
      change i < mid ↔ _
      rw [key,sp.middle rd i hi]
      omega
    · intro i hi
      change i < h ↔ _
      rw [key,sp.right i hi]
      have := next_div_two rd (v i)
      omega

theorem SortedKeys.packet_index (s : SortedKeys S f m a)
    (sp : Split (f ∘ a) m D r y l mid h) (j : ℕ) (hj : j < 3) (use : r < D ∨ j=2)
    {x : V} (hx : x ∈ packet S f D r y j) :
    ∃ i < m, a i=x ∧ (i+1=packetLo l mid j ∨ i=packetLo l mid j ∨
      i+1=packetHi mid h j ∨ i=packetHi mid h j) :=
  s.candidate (sp.packet_cuts j hj use) hx

theorem SortedKeys.mono (s : SortedKeys S f m a) {j : ℕ} (ij : i ≤ j) (jm : j < m) :
    f (a i) ≤ f (a j) := by
  rcases ij.eq_or_lt with rfl|lt
  · exact le_rfl
  · exact (s.strict i j lt jm).le

/-- The two binary searches need only test equality with the anchor
prefix, once on each side of the anchor. -/
theorem SortedKeys.cuts_of_probes (s : SortedKeys S f m a) (hi : i < m) (hm : h ≤ m)
    (left : ∀ j ≤ i, l ≤ j ↔ prefixBits D r (f (a j)) = prefixBits D r (f (a i)))
    (right : ∀ j, i ≤ j → j < m → (j < h ↔ prefixBits D r (f (a j)) = prefixBits D r (f (a i)))) :
    Cuts (f ∘ a) m D r (f (a i)) l h := by
  have lo := (left i le_rfl).mpr rfl
  have up := (right i le_rfl hi).mpr rfl
  refine ⟨by omega,hm,?_,?_⟩
  · intro j hj
    simp only [Function.comp_apply]
    rcases le_total j i with le|ge
    · have := left j le
      have := prefixBits_mono D r (s.mono le hi)
      omega
    · have := prefixBits_mono D r (s.mono ge hj)
      omega
  · intro j hj
    simp only [Function.comp_apply]
    rcases le_total j i with le|ge
    · have := prefixBits_mono D r (s.mono le hi)
      omega
    · have := right j ge hj
      have := prefixBits_mono D r (s.mono ge hj)
      omega

theorem SortedKeys.cuts_exist (s : SortedKeys S f m a) (hi : i < m) (D r : ℕ) :
    ∃ l h, Cuts (f ∘ a) m D r (f (a i)) l h := by
  let T := (range m).filter fun j => prefixBits D r (f (a j)) = prefixBits D r (f (a i))
  have ne : T.Nonempty := ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,rfl⟩⟩
  obtain ⟨hm,he⟩ := mem_filter.mp (T.max'_mem ne)
  obtain ⟨_,le⟩ := mem_filter.mp (T.min'_mem ne)
  refine ⟨T.min' ne,T.max' ne+1,s.cuts_of_probes hi (mem_range.mp hm) ?_ ?_⟩
  · intro j hj
    constructor
    · intro jl
      exact le_antisymm (prefixBits_mono D r (s.mono hj hi))
        (le.symm.trans_le (prefixBits_mono D r (s.mono jl (hj.trans_lt hi))))
    · exact fun eq => T.min'_le j (mem_filter.mpr ⟨mem_range.mpr (hj.trans_lt hi),eq⟩)
  · intro j ij hj
    rw [Nat.lt_succ_iff]
    constructor
    · intro jh
      exact le_antisymm ((prefixBits_mono D r (s.mono jh (mem_range.mp hm))).trans_eq he)
        (prefixBits_mono D r (s.mono ij hj))
    · exact fun eq => T.le_max' j (mem_filter.mpr ⟨mem_range.mpr hj,eq⟩)

/-- The leading bit in either representation used in the algorithm is
zero. Hence the root's entire sample lies in its zero child. -/
theorem SortedKeys.root (s : SortedKeys S f m a) (hi : i < m)
    (top : ∀ x ∈ S, f x < 2^(D-1)) :
    Split (f ∘ a) m D 0 (f (a i)) 0 m m := by
  have eq (j : ℕ) (hj : j<m) : prefixBits D 0 (f (a j)) = 0 :=
    Nat.div_eq_of_lt ((top _ (s.mem j hj)).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  refine ⟨s.cuts_of_probes hi le_rfl ?_ ?_,Nat.zero_le _,le_rfl,?_⟩
  · intro j ji
    simp [eq j (ji.trans_lt hi),eq i hi]
  · intro j _ hj
    simp [eq j hj,eq i hi,hj]
  · intro _ j hj
    have one : prefixBits D (0+1) (f (a j)) = 0 := Nat.div_eq_of_lt (top _ (s.mem j hj))
    simp [one,hj,eq i hi]

theorem SortedKeys.adjacent_depth (s : SortedKeys S f m a) (hi : 0 < i) (im : i < m)
    (bound : ∀ x ∈ S, f x < 2^D) (lr : lcp D (f (a (i-1))) (f (a i)) = r) :
    r < D ∧ prefixBits D r (f (a (i-1))) = prefixBits D r (f (a i)) ∧
      prefixBits D (r+1) (f (a (i-1))) = 2*prefixBits D r (f (a i)) ∧
      prefixBits D (r+1) (f (a i)) = 2*prefixBits D r (f (a i))+1 := by
  have lt := s.strict (i-1) i (by omega) im
  have eq := lcp_eq (bound _ (s.mem (i-1) (by omega))) (bound _ (s.mem i im))
  rw [lr] at eq
  have rd : r < D := by
    apply lt_of_le_of_ne (lr ▸ lcp_le _ _ _)
    intro e
    rw [e] at eq
    simp [prefixBits] at eq
    exact lt.ne eq
  have diff : prefixBits D (r+1) (f (a (i-1))) ≠ prefixBits D (r+1) (f (a i)) :=
    fun h => (Nat.not_succ_le_self r) ((le_lcp rd h).trans_eq lr)
  have low := next_div_two rd (f (a (i-1)))
  have high := next_div_two rd (f (a i))
  have mono := prefixBits_mono D (r+1) lt.le
  exact ⟨rd,eq,by omega,by omega⟩

theorem SortedKeys.adjacent_split (s : SortedKeys S f m a) (hi : 0 < i) (im : i < m)
    (bound : ∀ x ∈ S, f x < 2^D) (lr : lcp D (f (a (i-1))) (f (a i)) = r)
    (c : Cuts (f ∘ a) m D r (f (a i)) l h) :
    Split (f ∘ a) m D r (f (a i)) l i h := by
  obtain ⟨_,_,low,high⟩ := s.adjacent_depth hi im bound lr
  have ⟨lo,up⟩ := (c.match_iff im).mp rfl
  refine ⟨c,lo,up.le,?_⟩
  intro _ j hj
  simp only [Function.comp_apply]
  rcases lt_or_ge j i with lt|ge
  · have := prefixBits_mono D (r+1) (s.mono (show j ≤ i-1 by omega) (by omega))
    omega
  · have := prefixBits_mono D (r+1) (s.mono ge hj)
    omega

end XYSort.Trie
end

-- Solutions.PacketNodes
section
namespace XYSort.Trie
open Finset
open scoped Classical
variable {V : Type*} {S : Finset V} {f : V → ℕ} {a : ℕ → V} {v : ℕ → ℕ}
    {m D r y l mid h i j t k : ℕ}
def edgeLow (v : ℕ → ℕ) (m D r i l h : ℕ) :=
  if r=0 then 0 else
    max (if l=0 then 0 else lcp D (v i) (v (l-1)))
      (if h=m then 0 else lcp D (v i) (v h)) + 1

theorem SortedKeys.near_lcp (s : SortedKeys S f m a)
    (bound : ∀ x ∈ S, f x < 2^D) (im : i < m) (jm : j < m)
    (btw : i ≤ k ∧ k ≤ j ∨ j ≤ k ∧ k ≤ i) :
    lcp D (f (a i)) (f (a j)) ≤ lcp D (f (a i)) (f (a k)) := by
  let d := lcp D (f (a i)) (f (a j))
  have eq := lcp_eq (bound _ (s.mem i im)) (bound _ (s.mem j jm))
  apply le_lcp (lcp_le _ _ _)
  rcases btw with ⟨ik,kj⟩|⟨jk,ki⟩
  · exact le_antisymm (prefixBits_mono D d (s.mono ik (kj.trans_lt jm)))
      ((prefixBits_mono D d (s.mono kj jm)).trans_eq eq.symm)
  · exact le_antisymm (eq.trans_le (prefixBits_mono D d (s.mono jk (ki.trans_lt im))))
      (prefixBits_mono D d (s.mono ki im))

theorem SortedKeys.edge_low (s : SortedKeys S f m a)
    (bound : ∀ x ∈ S, f x < 2^D) (im : i < m) (rd : r ≤ D)
    (c : Cuts (f ∘ a) m D r (f (a i)) l h) :
    low (nodes (S.image f) D (f (a i))) r = edgeLow (f ∘ a) m D r i l h := by
  by_cases zero : r=0
  · simp [low,edgeLow,zero]
  rw [edgeLow, if_neg zero]
  simp only [Function.comp_apply]
  let N := nodes (S.image f) D (f (a i))
  have root : 0 ∈ N := mem_insert_self _ _
  have pos := before_low root (show 0 < r by omega)
  have ⟨li,ih⟩ := (c.match_iff im).mp rfl
  have hm := c.end_le
  have outside (j : ℕ) (jm : j<m) (out : j < l ∨ h ≤ j) :
      lcp D (f (a i)) (f (a j)) < low N r := by
    apply before_low (mem_insert_of_mem (mem_insert_of_mem
      (mem_image_of_mem _ (mem_image_of_mem _ (s.mem j jm)))))
    by_contra! ge
    have eq := prefixBits_shorten ge (lcp_le _ _ _)
      (lcp_eq (bound _ (s.mem i im)) (bound _ (s.mem j jm)))
    have := (c.match_iff jm).mp eq.symm
    omega
  apply le_antisymm
  · apply (low_le_iff root).mpr
    intro d hd ge
    by_contra! dr
    simp only [N,nodes,mem_insert,mem_image] at hd
    rcases hd with hd|hd|⟨_,⟨x,hx,rfl⟩,rfl⟩
    · omega
    · omega
    obtain ⟨j,jm,rfl⟩ := s.onto x hx
    by_cases jl : j < l
    · have := s.near_lcp bound im jm (k:=l-1) (Or.inr (by omega))
      rw [if_neg (show l ≠ 0 by omega)] at ge
      omega
    by_cases hj : h ≤ j
    · have := s.near_lcp bound im jm (k:=h) (Or.inl (by omega))
      rw [if_neg (show h ≠ m by omega)] at ge
      omega
    have eq := (c.match_iff jm).mpr (by omega)
    exact dr.not_ge (le_lcp rd eq.symm)
  · apply Nat.succ_le_of_lt
    apply max_lt
    · split
      · exact pos
      · exact outside _ (by omega) (Or.inl (by omega))
    · split
      · exact pos
      · exact outside _ (by omega) (Or.inr le_rfl)

/-- Restricting to consecutive pairs does not lose a branching depth. -/
theorem SortedKeys.between_pair (s : SortedKeys S f m a)
    (bound : ∀ x ∈ S, f x < 2^D) (ij : i < j) (jm : j < m)
    (lr : lcp D (f (a i)) (f (a j)) = r) (rd : r < D) :
    ∃ k, 0 < k ∧ k < m ∧ lcp D (f (a (k-1))) (f (a k)) = r ∧
      prefixBits D r (f (a k)) = prefixBits D r (f (a i)) := by
  let T := (Icc i j).filter fun k =>
    prefixBits D (r+1) (f (a i)) ≠ prefixBits D (r+1) (f (a k))
  have ne : T.Nonempty :=
    ⟨j,mem_filter.mpr ⟨mem_Icc.mpr ⟨ij.le,le_rfl⟩,
      fun eq => (Nat.not_succ_le_self r) ((le_lcp rd eq).trans_eq lr)⟩⟩
  let k := T.min' ne
  obtain ⟨mem,diff⟩ := mem_filter.mp (show k ∈ T from T.min'_mem ne)
  obtain ⟨ik,kj⟩ := mem_Icc.mp mem
  have lt : i < k := ik.lt_of_ne (fun h => diff (congrArg (fun t => prefixBits D (r+1) (f (a t))) h))
  have prev : prefixBits D (r+1) (f (a i)) = prefixBits D (r+1) (f (a (k-1))) := by
    by_contra bad
    have : k ≤ k-1 := T.min'_le _ (mem_filter.mpr ⟨mem_Icc.mpr (by omega),bad⟩)
    omega
  have same : prefixBits D r (f (a k)) = prefixBits D r (f (a i)) := by
    have kr := s.near_lcp bound (ij.trans jm) jm (Or.inl ⟨ik,kj⟩)
    rw [lr] at kr
    exact (prefixBits_shorten kr (lcp_le _ _ _)
      (lcp_eq (bound _ (s.mem i (ij.trans jm))) (bound _ (s.mem k (kj.trans_lt jm))))).symm
  refine ⟨k,by omega,by omega,le_antisymm ?_ ?_,same⟩
  · by_contra! ge
    apply diff
    exact prev.trans (prefixBits_shorten ge (lcp_le _ _ _)
      (lcp_eq (bound _ (s.mem (k-1) (by omega))) (bound _ (s.mem k (by omega)))))
  · exact le_lcp rd.le ((prefixBits_shorten (Nat.le_succ _) rd prev).symm.trans same.symm)

/-- One root (at the first sample), all leaves and all adjacent pairs. -/
def Anchor (v : ℕ → ℕ) (D i r : ℕ) : Prop :=
  (i=0 ∧ r=0) ∨ r=D ∨ (0 < i ∧ lcp D (v (i-1)) (v i) = r)

theorem SortedKeys.anchor_node (s : SortedKeys S f m a) (im : i < m)
    (anchor : Anchor (f ∘ a) D i r) :
    r ∈ nodes (S.image f) D (f (a i)) := by
  rcases anchor with ⟨_,rfl⟩|rfl|⟨_,lr⟩
  · exact mem_insert_self _ _
  · exact mem_insert_of_mem (mem_insert_self _ _)
  · exact mem_insert_of_mem (mem_insert_of_mem (mem_image.mpr ⟨_,mem_image_of_mem _
      (s.mem (i-1) (by omega)),(lcp_symm _ _ _).trans lr⟩))

theorem SortedKeys.anchor_exists (s : SortedKeys S f m a)
    (bound : ∀ x ∈ S, f x < 2^D) (hy : y ∈ S.image f) (node : r ∈ nodes (S.image f) D y) :
    ∃ i < m, Anchor (f ∘ a) D i r ∧ prefixBits D r (f (a i)) = prefixBits D r y := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  obtain ⟨i,im,rfl⟩ := s.onto x hx
  by_cases root : r = 0
  · subst r
    have h0 := bound _ (s.mem 0 (by omega))
    exact ⟨0,by omega,.inl ⟨rfl,rfl⟩,by simp [prefixBits,Nat.div_eq_of_lt h0,
      Nat.div_eq_of_lt (bound _ hx)]⟩
  by_cases leaf : r = D
  · exact ⟨i,im,.inr (.inl leaf),rfl⟩
  have rd := (node_bound node).lt_of_ne leaf
  simp only [nodes,mem_insert,mem_image,root,leaf,false_or] at node
  obtain ⟨_,⟨z,hz,rfl⟩,lr⟩ := node
  obtain ⟨j,jm,rfl⟩ := s.onto z hz
  rcases lt_trichotomy i j with ij|eq|ji
  · obtain ⟨k,pk,km,kr,e⟩ := s.between_pair bound ij jm lr rd
    exact ⟨k,km,.inr (.inr ⟨pk,kr⟩),e⟩
  · subst j
    rw [lcp_self] at lr
    exact (leaf lr.symm).elim
  · have rl := (lcp_symm D (f (a j)) (f (a i))).trans lr
    obtain ⟨k,pk,km,kr,e⟩ := s.between_pair bound ji im rl rd
    have same := lcp_eq (bound _ hz) (bound _ hx)
    rw [rl] at same
    exact ⟨k,km,.inr (.inr ⟨pk,kr⟩),e.trans same⟩

/-- The exact dictionary, using at most 2m calls to the edge builder.
The anchor may differ from the sample originally witnessing the edge. -/
theorem SortedKeys.mem_dictionary_iff (s : SortedKeys S f m a)
    (bound : ∀ x ∈ S, f x < 2^D) :
    ((k,t),r) ∈ dictionary (S.image f) D ↔
      ∃ i < m, Anchor (f ∘ a) D i r ∧
        ((k,t),r) ∈ edgeRecords (S.image f) D (f (a i)) r := by
  constructor
  · intro entry
    obtain ⟨y,hy,node,eq,starts⟩ := mem_dictionary.mp entry
    obtain ⟨i,im,anchor,same⟩ := s.anchor_exists bound hy node
    have small (z : ℕ) (hz : z ∈ S.image f) : z < 2^D := by
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      exact bound x hx
    have rd := node_bound node
    have kr := (edge_least starts).1
    have loweq := low_common small hy (mem_image_of_mem f (s.mem i im)) (le_lcp rd same.symm)
    rw [loweq] at starts
    exact ⟨i,im,anchor,edge_mem.mpr
      ⟨rfl,eq.trans (prefixBits_shorten kr rd same.symm),starts⟩⟩
  · rintro ⟨i,im,anchor,entry⟩
    exact mem_biUnion.mpr ⟨_,mem_image_of_mem _ (s.mem i im),
      mem_biUnion.mpr ⟨r,s.anchor_node im anchor,entry⟩⟩

/-- The RAM version can compute the low depth from the two outer
neighbors, with missing neighbors contributing zero. -/
theorem SortedKeys.edge_equiv (s : SortedKeys S f m a)
    (bound : ∀ x ∈ S, f x < 2^D) (im : i < m) (anchor : Anchor (f ∘ a) D i r)
    (c : Cuts (f ∘ a) m D r (f (a i)) l h) :
    ((k,t),r) ∈ edgeRecords (S.image f) D (f (a i)) r ↔
      t = prefixBits D k (f (a i)) ∧ Starts (edge (edgeLow (f ∘ a) m D r i l h) r) k := by
  rw [edge_mem, s.edge_low bound im (node_bound (s.anchor_node im anchor)) c]
  simp only [true_and]

end XYSort.Trie
end

-- Solutions.PlanSize
section
namespace XYSort.RAM.WT
open Filter Finset
theorem plan_power {n : ℕ} (hn : 2 ≤ n) (Q : Finset ℕ)
    (hq : Q.card ≤ 2^10*(ell n)^45) :
    3^(treeRounds Q+2) ≤ (2^6*(2^11)^4)*(ell n)^(45*4) := by
  have size : 2^(Nat.clog 2 Q.card) ≤ 2^11*(ell n)^45 := by
    by_cases h : 1 < Q.card
    · have pos := Nat.clog_pos (by decide : 1 < 2) h
      have prev := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) h
      have e : 2^(Nat.clog 2 Q.card) = 2^(Nat.clog 2 Q.card).pred*2 := by
        rw [← pow_succ,show (Nat.clog 2 Q.card).pred+1 = Nat.clog 2 Q.card from Nat.succ_pred_eq_of_pos pos]
      rw [e]
      omega
    · have he : 0 < ell n := by have := (parameter_bounds hn).1; omega
      have k : Nat.clog 2 Q.card ≤ 0 := Nat.clog_le_of_le_pow (by simp; omega)
      rw [Nat.eq_zero_of_le_zero k,pow_zero]
      exact Nat.mul_pos (by decide) (Nat.pow_pos he)
  calc
    _ ≤ (2^2)^(treeRounds Q+2) := Nat.pow_le_pow_left (by decide) _
    _ = 2^6 * (2^(Nat.clog 2 Q.card))^4 := by
      rw [← pow_mul,← pow_mul,← pow_add]
      congr 1
      unfold treeRounds
      omega
    _ ≤ 2^6 * (2^11*(ell n)^45)^4 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left size 4)
    _ = _ := by rw [mul_pow,← pow_mul (ell n),← Nat.mul_assoc]

private theorem plan_depth (D : ℕ) (H : Finset ℕ) :
    ∀ j ∈ Trie.candidates D (depths D H), j ≤ D := by
  intro j hj
  obtain ⟨⟨i,k⟩,h,rfl⟩ := mem_image.mp hj
  have hd : i ∈ depths D H := (mem_product.mp h).1
  obtain ⟨s,_,ht⟩ := mem_biUnion.mp hd
  simp only [mem_insert,mem_singleton] at ht
  exact (Nat.div_mul_le_self i (2^k)).trans (by omega)

theorem eventually_plan_size :
    ∀ᶠ n : ℕ in atTop, ∀ H : Finset ℕ, H.card ≤ 72*(Lpar n)^22 →
      let Q := Trie.candidates (modelBits n+3) (depths (modelBits n+3) H)
      3^(treeRounds Q+2) ≤ n ∧ treeRounds Q ≤ 201*(Nat.log 2 (Nat.log 2 n)+1) ∧
        ∀ j ∈ Q, j ≤ modelBits n+3 := by
  filter_upwards [eventually_ge_atTop 2,
    eventually_polylog (2^6*(2^11)^4) (45*4) (by decide)] with n hn size
  intro H hH Q
  refine ⟨(plan_power hn Q (Trie.model_candidate_bound hn H hH)).trans size,?_,plan_depth _ _⟩
  have bound : 2*treeRounds Q ≤ 402*(Nat.log 2 (Nat.log 2 n)+1) :=
    Trie.lookup_budget hn H hH
  omega

end XYSort.RAM.WT
end

-- Solutions.SearchPlan
section
namespace XYSort.RAM.WT
open Finset Trie
variable {D : ℕ} {Q : Finset ℕ}
@[simp] theorem Qstate_root : Qstate D Q 0 = Q := by rw [Qstate]

theorem planChild_subset (Q : Finset ℕ) (i : ℕ) : planChild Q i ⊆ Q := by
  unfold planChild
  split
  · dsimp only
    split
    · exact sdiff_subset
    split
    · exact inter_subset_left
    · exact filter_subset _ _
  · exact empty_subset _

theorem Qstate_subset (D : ℕ) (Q : Finset ℕ) (node : ℕ) : Qstate D Q node ⊆ Q := by
  induction node using Nat.strong_induction_on with
  | h node ih =>
    cases node with
    | zero => rw [Qstate]
    | succ x =>
      rw [Qstate]
      exact (planChild_subset _ _).trans (ih (x/3) (by omega))

private theorem balanced_bounds {j k : ℕ} (hq : ∀ x ∈ Q, x ≤ D) (big : 1 < Q.card)
    (lo : Q.card ≤ 3*(Q ∩ dyadicI j k).card)
    (up : 3*(Q ∩ dyadicI j k).card ≤ 2*Q.card) :
    k*2^j ≤ D ∧ (k+1)*2^j ≤ 2*D := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (Q ∩ dyadicI j k).card by omega)
  have hleft := (mem_Ico.mp (mem_inter.mp hx).2).1.trans (hq x (mem_inter.mp hx).1)
  refine ⟨hleft,?_⟩
  have width : 2^j ≤ D := by
    by_contra! wide
    have zero : k = 0 := by
      by_contra! h
      have hle := Nat.le_mul_of_pos_left (2^j) (Nat.pos_of_ne_zero h)
      omega
    have sub : Q ⊆ dyadicI j k := by
      intro y hy
      have lt := (hq y hy).trans_lt wide
      simpa [zero,dyadicI] using lt
    rw [inter_eq_left.mpr sub] at up
    omega
  rw [Nat.succ_mul]
  omega

theorem probe_bounds (hq : ∀ x ∈ Q, x ≤ D) :
    left D Q ≤ 2*(D+1) ∧ stop D Q ≤ 2*(D+1) := by
  by_cases h : 1 < Q.card
  · rw [left,stop,dif_pos h,dif_pos h]
    obtain ⟨hl,hs⟩ := balanced_bounds hq h (balanced Q h).1 (balanced Q h).2
    omega
  rw [left,stop,dif_neg h,dif_neg h]
  split
  next hn =>
    have := hq _ (Q.min'_mem hn)
    omega
  next => omega

end XYSort.RAM.WT
end

-- Solutions.LabelSort
section
namespace XYSort.RAM.Label
open Finset
variable {n d : ℕ} [NeZero d]
theorem sample_size_bound (x : Cell n → Fin d) : sampleSize x ≤ n^2 := by
  simpa [sampleSize,Cell,Fintype.card_prod,pow_two] using
    card_le_univ (univ.filter fun p => x p = 0)

end XYSort.RAM.Label
end

-- Solutions.IndexedTarget
section
namespace XYSort.RAM.Endpt
open Finset Filter
variable {n d : ℕ} [NeZero d]
theorem Model.length_nat {X Y : Fin n → ℝ} {x : Cell n → Fin d} {A B : Fin n → ℤ}
    (h : Model X Y x A B) (p : Cell n) :
    WT.sums (toListNat A) (toListNat B) p < 2^modelBits n := by
  have u := (h.pos p.1).1
  have v := (h.pos p.2).2
  have w := h.length p
  unfold intVals val at w
  unfold WT.sums toListNat
  omega

theorem index_below {n a : ℕ} (hn : 120000000 ≤ n) (ha : a ≤ n^5) :
    WT.nextFree n a ≤ n^6 := by
  have h : 3000000000*n^2 ≤ n^5 := by
    rw [show 5=3+2 by decide,Nat.pow_add]
    exact Nat.mul_le_mul_right _ ((by decide : 3000000000≤2000^3).trans (Nat.pow_le_pow_left (by omega : 2000≤n) 3))
  have v : 2*n^5 ≤ n^6 := by rw [pow_succ' n 5]; exact Nat.mul_le_mul_right _ (by omega)
  have := WT.dual_space (a:=a) hn
  omega

end XYSort.RAM.Endpt
end

-- Solutions.BlockIndex
section
namespace XYSort.RAM.Endpt
open Finset Filter Signed Cross
variable {n d M : ℕ} [NeZero d]
theorem Model.sums {X Y : Fin n → ℝ} {x : Cell n → Fin d} {A B : Fin n → ℤ}
    (h : Model X Y x A B) : WT.sums (toListNat A) (toListNat B) = intVals A B := by
  funext p
  have u := (h.pos p.1).1
  have v := (h.pos p.2).2
  unfold WT.sums toListNat intVals val
  omega

end XYSort.RAM.Endpt
end

-- Solutions.RankCover
section
namespace XYSort.RAM.Endpt
open Finset
variable {n d : ℕ} [NeZero d]
theorem Cover4.move {s z : Data} {a : ℕ} {G : Finset (Cell n)} {rank : Cell n → ℕ}
    (h : Cover4 s a n G rank) (same : ∀ j < 4, z.mem (a+j) = s.mem (a+j)) :
    Cover4 z a n G rank := by
  refine ⟨fun j hj => (same _ hj).trans_lt (h.1 _ hj),?_⟩
  intro i hi
  obtain ⟨j,hj,eq⟩ := h.2 _ hi
  exact ⟨j,hj,(same j hj).trans eq⟩

end XYSort.RAM.Endpt
end

-- Solutions.PacketPass
section
namespace XYSort.RAM.Endpt
open MS WT Filter
variable {n : ℕ}
theorem record_bound {base q D k v : ℕ} (hk : k ≤ D) (hq : 0<q) :
    recordBase base q k (v%q)+13 ≤ base+13*((D+1)*q) := by
  have h := Nat.mul_le_mul_right q (show k+1 ≤ D+1 by omega)
  rw [Nat.succ_mul k] at h
  have := Nat.mod_lt v hq
  unfold recordBase
  omega

end XYSort.RAM.Endpt
end

-- Solutions.PayloadWords
section
namespace XYSort
namespace Trie
variable {V : Type*} {S : Finset V} {f : V → ℕ} {a : ℕ → V}
    {m D r l h i n : ℕ}
theorem reprValues_top {v : Cell n → ℕ} {x : Cell n} {d : ℕ} (b : Bool) (hx : v x < 2^d) :
    reprValues v (d+3) b x < 2^(d+3-1) := by
  rw [show d+3-1 = d+2 by omega,Nat.pow_add]
  cases b
  · change v x < _
    omega
  · change v x + 2^(d+3) / 3 < _
    rw [Nat.pow_add]
    omega

theorem SortedKeys.anchor_split (s : SortedKeys S f m a) (top : ∀ x ∈ S, f x < 2^(D-1))
    (im : i < m) (anchor : Anchor (f ∘ a) D i r)
    (c : Cuts (f ∘ a) m D r (f (a i)) l h) :
    Split (f ∘ a) m D r (f (a i)) l (if r=0 then m else i) h := by
  split
  next root =>
    subst r
    have sp := s.root im top
    have hl := c.order.trans c.end_le
    have mh : m ≤ h := by
      by_contra! lt
      exact (Nat.lt_irrefl h) ((c.right h lt).mpr ((sp.right h lt).mp lt))
    exact ⟨c,hl,mh,sp.middle⟩
  next nr =>
    rcases anchor with ⟨_,eq⟩|rfl|⟨pos,lr⟩
    · exact (nr eq).elim
    · obtain ⟨a,b⟩ := (c.match_iff im).mp rfl
      exact ⟨c,a,b.le,fun h => (lt_irrefl _ h).elim⟩
    · exact s.adjacent_split pos im
        (fun x hx => (top x hx).trans_le (Nat.pow_le_pow_right (by decide) (by omega))) lr c

end Trie
namespace RAM.Endpt
open WT Trie
variable {n D m i l mid h r ptr q base : ℕ} {s : Data} {a : ℕ → Cell n}
    {f rank : Cell n → ℕ} {S : Finset (Cell n)} {R : ℕ → ℕ}
def fourWords (s : Data) (ptr w x y z : ℕ) :=
  s.mem ptr = w ∧ s.mem (ptr+1) = x ∧ s.mem (ptr+2) = y ∧ s.mem (ptr+3) = z

def packetData (s : Data) (ptr residue : ℕ) (R : ℕ → ℕ) (l mid h : ℕ) :=
  s.mem ptr = residue ∧
  fourWords s (ptr+1) (R l) (R (l+1)) (R mid) (R (mid+1)) ∧
  fourWords s (ptr+5) (R mid) (R (mid+1)) (R h) (R (h+1)) ∧
  fourWords s (ptr+9) (R l) (R (l+1)) (R h) (R (h+1))

theorem packetData.cover {residue : ℕ} (data : packetData s ptr residue R l mid h)
    (sorted : SortedKeys S f m a) (pad : PaddedRanks m a rank R)
    (sp : Split (f ∘ a) m D r (f (a i)) l mid h) (j : ℕ) (hj : j < 3) (use : r<D ∨ j=2) :
    Cover4 s (recordSlot ptr j) n (packet S f D r (f (a i)) j) rank := by
  have w : fourWords s (recordSlot ptr j)
      (R (packetLo l mid j)) (R (packetLo l mid j+1))
      (R (packetHi mid h j)) (R (packetHi mid h j+1)) := by
    rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl
    · exact data.2.1
    · exact data.2.2.1
    · exact data.2.2.2
  obtain ⟨w₀,w₁,w₂,w₃⟩ := w
  constructor
  · intro k hk
    have c := sp.packet_cuts j hj use
    have := c.order
    have := c.end_le
    rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 by omega) with rfl|rfl|rfl|rfl
    · exact w₀.trans_lt (pad.1 _ (by omega))
    · exact w₁.trans_lt (pad.1 _ (by omega))
    · exact w₂.trans_lt (pad.1 _ (by omega))
    · exact w₃.trans_lt (pad.1 _ (by omega))
  · intro x hx
    obtain ⟨k,hk,rfl,hit⟩ := sorted.packet_index sp j hj use hx
    have val := pad.2 k hk
    rcases hit with eq|eq|eq|eq
    · exact ⟨0,by decide,w₀.trans ((congrArg R eq.symm).trans val)⟩
    · exact ⟨1,by decide,w₁.trans ((congrArg R (congrArg Nat.succ eq.symm)).trans val)⟩
    · exact ⟨2,by decide,w₂.trans ((congrArg R eq.symm).trans val)⟩
    · exact ⟨3,by decide,w₃.trans ((congrArg R (congrArg Nat.succ eq.symm)).trans val)⟩

end RAM.Endpt
end XYSort
end

-- Solutions.PacketStore
section
namespace XYSort.RAM.Endpt.Build
open WT MS Trie
variable {n : ℕ}
def Saved (s z : Data) :=
  ∀ j, j<2 ∨ j=9 ∨ 38≤j ∧ j≠53 ∧ j≠61 → z.reg j=s.reg j

def Fixed (s z : Data) :=
  ∀ j, j<2 ∨ j=9 ∨ 38≤j → z.reg j=s.reg j

theorem Fixed.saved {s z : Data} (h : Fixed s z) : Saved s z :=
  fun j hj => h j (by omega)

theorem Saved.trans {s z w : Data} (h : Saved s z) (g : Saved z w) : Saved s w :=
  fun j hj => (g j hj).trans (h j hj)

theorem Saved.base {s z : Data} (h : Saved s z) (b : Base n s) : Base n z :=
  ⟨(h 0 (by decide)).trans b.1,(h 1 (by decide)).trans b.2.1,(h 9 (by decide)).trans b.2.2⟩

/-- Input to one complete edge. The cursor is in register 53 and the
endpoint residue will be saved in register 61. -/
structure Regs (s : Data) (x : Cell n) (d r u l mid h p : ℕ) : Prop where
  row : s.reg 51 = x.1.val
  col : s.reg 52 = x.2.val
  dict : s.reg 54 = d
  depth : s.reg 55 = r
  ranks : s.reg 56 = u
  left : s.reg 57 = l
  middle : s.reg 58 = mid
  right : s.reg 59 = h
  payload : s.reg 60 = p

theorem Regs.move {s z : Data} {x : Cell n} {d r u l mid h p : ℕ} (g : Regs s x d r u l mid h p)
    (keep : Saved s z) : Regs z x d r u l mid h p :=
  ⟨(keep 51 (by decide)).trans g.row,(keep 52 (by decide)).trans g.col,
    (keep 54 (by decide)).trans g.dict,(keep 55 (by decide)).trans g.depth,
    (keep 56 (by decide)).trans g.ranks,(keep 57 (by decide)).trans g.left,
    (keep 58 (by decide)).trans g.middle,(keep 59 (by decide)).trans g.right,
    (keep 60 (by decide)).trans g.payload⟩

structure Loaded (s : Data) (idx ptr enc tag : ℕ) (R : ℕ → ℕ) (l mid h : ℕ) : Prop where
  idx : s.reg 3=idx
  ptr : s.reg 4=ptr
  enc : s.reg 5=enc
  tag : s.reg 61=tag
  r10 : s.reg 10=R l
  r11 : s.reg 11=R (l+1)
  r12 : s.reg 12=R mid
  r13 : s.reg 13=R (mid+1)
  r14 : s.reg 14=R h
  r15 : s.reg 15=R (h+1)

variable (P : Program) (X Y : Fin n → ℝ)
set_option maxHeartbeats 1000000 in
theorem fetch_correct (tape : ℕ → Fin (radix P n)) (s : Data)
    (x : Cell n) (d r u l mid h p q k key tag : ℕ) (R : ℕ → ℕ)
    (base : Base n s) (regs : Regs s x d r u l mid h p)
    (r46 : s.reg 46=q) (r53 : s.reg 53=k) (r2 : s.reg 2=key) (r61 : s.reg 61=tag)
    (ed : d+k*q+key < radix P n) (ep : recordBase p q k key + 13 < radix P n)
    (er : r+1 < radix P n) (lm : l ≤ mid) (mh : mid ≤ h) (eu : u+h+1 < radix P n)
    (read : ∀ j ≤ h+1, s.mem (u+j)=R j) (fit : ∀ j ≤ h+1, R j < radix P n) :
    ∃ z, Exec P X Y tape (straight fetch) s 19 z ∧ z.mem=s.mem ∧ Fixed s z ∧
      Loaded z (d+k*q+key) (recordBase p q k key) (r+1) tag R l mid h := by
  unfold recordBase at *
  rw [Nat.add_assoc d] at ed ⊢
  have h1 : k*q < radix P n := by omega
  have h2 : k*q+key < radix P n := by omega
  have h3 : 13 < radix P n := by omega
  have h4 : 13*(k*q+key) < radix P n := by omega
  have h5 : p+13*(k*q+key) < radix P n := by omega
  have h6 (i : ℕ) (hi : i ≤ h) := Nat.mod_eq_of_lt (show u+i<radix P n by omega)
  have h7 (i : ℕ) (hi : i ≤ h) : (u+i+1)%radix P n = u+(i+1) :=
    (Nat.mod_eq_of_lt (by omega)).trans (Nat.add_assoc _ _ _)
  have reload (j : ℕ) (hj : j ≤ h+1) : s.mem (u+j)%radix P n = R j := by
    rw [read j hj,Nat.mod_eq_of_lt (fit j hj)]
  refine ⟨_,straight_exec P X Y fetch tape s,rfl,?_,?_⟩
  · intro j hj
    simp only [fetch,calculate,Prim.eval,Data.write,show j≠3 by omega,
      show j≠4 by omega,show j≠5 by omega,show j≠6 by omega,show j≠10 by omega,
      show j≠11 by omega,show j≠12 by omega,show j≠13 by omega,show j≠14 by omega,
      show j≠15 by omega,if_false]
  · constructor <;> simp (config := {decide := true}) only [fetch,calculate,Prim.eval,
      Data.write,Op.eval,if_true,if_false,r2,r46,r53,r61,base.2.1,regs.dict,regs.depth,
      regs.ranks,regs.left,regs.middle,regs.right,regs.payload,
      Nat.mod_eq_of_lt h1,Nat.mod_eq_of_lt h2,Nat.mod_eq_of_lt h3,Nat.mod_eq_of_lt h4,
      Nat.mod_eq_of_lt h5,Nat.mod_eq_of_lt ed,Nat.mod_eq_of_lt er,
      h6 l (by omega),h6 mid mh,h6 h le_rfl,h7 l (by omega),h7 mid mh,h7 h le_rfl,
      reload l (by omega),reload mid (by omega),reload h (by omega),reload (l+1) (by omega),
      reload (mid+1) (by omega),reload (h+1) le_rfl]

theorem storeTwo_correct (tape : ℕ → Fin (radix P n)) (s : Data)
    (x y ptr : ℕ) (unit : s.reg 1=1) (cur : s.reg 4=ptr)
    (hx : x≠4) (hy : y≠4) (fit : ptr+2 < radix P n) :
    ∃ z, Exec P X Y tape (storeTwo x y) s 4 z ∧ (∀ j, j≠4 → z.reg j=s.reg j) ∧
      z.reg 4=ptr+2 ∧ z.mem (ptr+1)=s.reg x ∧ z.mem (ptr+2)=s.reg y ∧
      ∀ i, i≤ptr ∨ ptr+2 < i → z.mem i=s.mem i := by
  refine ⟨_,straight_exec P X Y _ tape s,?_,?_⟩
  · intro j hj
    simp only [calculate,Prim.eval,Data.write,Data.store,hj,if_false]
  simp (config := {decide := true}) only [calculate,Prim.eval,Data.store,Data.write,
    Op.eval,if_true,if_false,unit,cur,hx,hy,Nat.mod_eq_of_lt (show ptr+1<radix P n by omega),
    Nat.mod_eq_of_lt (show ptr+1+1<radix P n by omega)]
  refine ⟨trivial,?_,?_,?_⟩
  · simp
  · simp
  · intro i hi
    split_ifs <;> first | rfl | omega

theorem stores_correct (tape : ℕ → Fin (radix P n)) (s : Data)
    (idx ptr enc tag : ℕ) (R : ℕ → ℕ) (l mid h : ℕ) (unit : s.reg 1=1)
    (loaded : Loaded s idx ptr enc tag R l mid h)
    (fit : ptr+13 < radix P n) (apart : idx<ptr ∨ ptr+13 ≤ idx) :
    ∃ z, Exec P X Y tape stores s 26 z ∧ Fixed s z ∧
      z.mem idx=enc ∧ packetData z ptr tag R l mid h ∧
      ∀ i, i≠idx → i<ptr ∨ ptr+13 ≤ i → z.mem i=s.mem i := by
  let s0 := calculate P X Y tape s [.store 3 5,.store 4 61]
  have e0 : Exec P X Y tape (straight [.store 3 5,.store 4 61]) s 2 s0 :=
    straight_exec P X Y _ tape s
  have k0 (j : ℕ) (_ : j≠4) : s0.reg j = s.reg j := rfl
  have p0 : s0.reg 4=ptr := loaded.ptr
  have w0 (i : ℕ) : s0.mem i = if i=ptr then tag else if i=idx then enc else s.mem i := by
    simp only [s0,calculate,Prim.eval,Data.store,loaded.ptr,loaded.tag,loaded.idx,loaded.enc]
  let t1 := dropTape tape 2
  obtain ⟨s1,e1,a1,p1,w1,w2,f1⟩ :=
    storeTwo_correct P X Y t1 s0 10 11 (ptr+0) ((k0 1 (by decide)).trans unit)
      p0 (by decide) (by decide) (by omega)
  have k1 (j : ℕ) (hj : j≠4) := (a1 j hj).trans (k0 j hj)
  rw [k0 _ (by decide),loaded.r10] at w1
  rw [k0 _ (by decide),loaded.r11] at w2
  let t2 := dropTape t1 4
  obtain ⟨s2,e2,a2,p2,w3,w4,f2⟩ :=
    storeTwo_correct P X Y t2 s1 12 13 (ptr+2) ((k1 1 (by decide)).trans unit)
      p1 (by decide) (by decide) (by omega)
  have k2 (j : ℕ) (hj : j≠4) := (a2 j hj).trans (k1 j hj)
  rw [k1 _ (by decide),loaded.r12] at w3
  rw [k1 _ (by decide),loaded.r13] at w4
  let t3 := dropTape t2 4
  obtain ⟨s3,e3,a3,p3,w5,w6,f3⟩ :=
    storeTwo_correct P X Y t3 s2 12 13 (ptr+4) ((k2 1 (by decide)).trans unit)
      p2 (by decide) (by decide) (by omega)
  have k3 (j : ℕ) (hj : j≠4) := (a3 j hj).trans (k2 j hj)
  rw [k2 _ (by decide),loaded.r12] at w5
  rw [k2 _ (by decide),loaded.r13] at w6
  let t4 := dropTape t3 4
  obtain ⟨s4,e4,a4,p4,w7,w8,f4⟩ :=
    storeTwo_correct P X Y t4 s3 14 15 (ptr+6) ((k3 1 (by decide)).trans unit)
      p3 (by decide) (by decide) (by omega)
  have k4 (j : ℕ) (hj : j≠4) := (a4 j hj).trans (k3 j hj)
  rw [k3 _ (by decide),loaded.r14] at w7
  rw [k3 _ (by decide),loaded.r15] at w8
  let t5 := dropTape t4 4
  obtain ⟨s5,e5,a5,p5,w9,w10,f5⟩ :=
    storeTwo_correct P X Y t5 s4 10 11 (ptr+8) ((k4 1 (by decide)).trans unit)
      p4 (by decide) (by decide) (by omega)
  have k5 (j : ℕ) (hj : j≠4) := (a5 j hj).trans (k4 j hj)
  rw [k4 _ (by decide),loaded.r10] at w9
  rw [k4 _ (by decide),loaded.r11] at w10
  let t6 := dropTape t5 4
  obtain ⟨s6,e6,a6,p6,w11,w12,f6⟩ :=
    storeTwo_correct P X Y t6 s5 14 15 (ptr+10) ((k5 1 (by decide)).trans unit)
      p5 (by decide) (by decide) (by omega)
  have k6 (j : ℕ) (hj : j≠4) := (a6 j hj).trans (k5 j hj)
  rw [k5 _ (by decide),loaded.r14] at w11
  rw [k5 _ (by decide),loaded.r15] at w12
  refine ⟨s6,.seq e0 (.seq e1 (.seq e2 (.seq e3 (.seq e4 (.seq e5 (e6)))))),fun j hj => k6 j (by omega),?_,?_,?_⟩
  · rw [f6 _ (by omega), f5 _ (by omega), f4 _ (by omega), f3 _ (by omega), f2 _ (by omega), f1 _ (by omega),w0,if_neg (by omega),if_pos rfl]
  · unfold packetData fourWords
    repeat' apply And.intro
    · rw [f6 _ (by omega), f5 _ (by omega), f4 _ (by omega), f3 _ (by omega), f2 _ (by omega), f1 _ (by omega),w0,if_pos rfl]
    · rw [f6 _ (by omega), f5 _ (by omega), f4 _ (by omega), f3 _ (by omega), f2 _ (by omega)]; exact w1
    · rw [f6 _ (by omega), f5 _ (by omega), f4 _ (by omega), f3 _ (by omega), f2 _ (by omega)]; exact w2
    · rw [f6 _ (by omega), f5 _ (by omega), f4 _ (by omega), f3 _ (by omega)]; exact w3
    · rw [f6 _ (by omega), f5 _ (by omega), f4 _ (by omega), f3 _ (by omega)]; exact w4
    · rw [f6 _ (by omega), f5 _ (by omega), f4 _ (by omega)]; exact w5
    · rw [f6 _ (by omega), f5 _ (by omega), f4 _ (by omega)]; exact w6
    · rw [f6 _ (by omega), f5 _ (by omega)]; exact w7
    · rw [f6 _ (by omega), f5 _ (by omega)]; exact w8
    · rw [f6 _ (by omega)]; exact w9
    · rw [f6 _ (by omega)]; exact w10
    · exact w11
    · exact w12
  · intro i hi out
    rw [f6 _ (by omega), f5 _ (by omega), f4 _ (by omega), f3 _ (by omega), f2 _ (by omega), f1 _ (by omega),
      w0,if_neg (by omega),if_neg hi]

theorem put_safe : ClockSafe put := by rfl

theorem put_det : ClockDeterministic put := by rfl

theorem put_correct (tape : ℕ → Fin (radix P n)) (s : Data)
    (x : Cell n) (d r u l mid h p q k key tag : ℕ) (R : ℕ → ℕ)
    (base : Base n s) (regs : Regs s x d r u l mid h p)
    (r46 : s.reg 46=q) (r53 : s.reg 53=k) (r2 : s.reg 2=key) (r61 : s.reg 61=tag)
    (ed : d+k*q+key < radix P n) (ep : recordBase p q k key + 13 < radix P n)
    (er : r+1 < radix P n) (lm : l ≤ mid) (mh : mid ≤ h) (eu : u+h+1 < radix P n)
    (read : ∀ j ≤ h+1, s.mem (u+j)=R j) (fit : ∀ j ≤ h+1, R j < radix P n)
    (apart : d+k*q+key<recordBase p q k key ∨ recordBase p q k key+13 ≤ d+k*q+key) :
    ∃ z, Exec P X Y tape put s 45 z ∧ Fixed s z ∧
      z.mem (d+k*q+key)=r+1 ∧ packetData z (recordBase p q k key) tag R l mid h ∧
      ∀ i, i≠d+k*q+key → i<recordBase p q k key ∨ recordBase p q k key+13 ≤ i →
        z.mem i=s.mem i := by
  obtain ⟨y,run,mem,fixd,loaded⟩ :=
    fetch_correct P X Y tape s x d r u l mid h p q k key tag R base regs
      r46 r53 r2 r61 ed ep er lm mh eu read fit
  obtain ⟨z,store,fixed,dict,data,frame⟩ :=
    stores_correct P X Y (dropTape tape 19) y _ _ _ _ R l mid h
      ((fixd 1 (by decide)).trans base.2.1) loaded ep apart
  exact ⟨z,.seq run store,fun j hj => (fixed j hj).trans (fixd j hj),dict,data,
    fun i hi out => (frame i hi out).trans (congrFun mem i)⟩

end XYSort.RAM.Endpt.Build
end

-- Solutions.EdgeWidth
section
namespace XYSort.RAM.Endpt.Build
open WT MS Trie Finset
variable {n j t lowDepth r k i : ℕ}
theorem can_double (mem : (j,t) ∈ edge lowDepth r) (start : k=t*2^j) (ij : i≤j) :
    k % (2^i+2^i) = 0 ∧ k+(2^i+2^i) ≤ r+1 ↔ i<j := by
  rw [← Nat.mul_two,← Nat.pow_succ]
  have up : k+2^j ≤ r+1 := by rw [start,← Nat.succ_mul]; exact (edge_bounds mem).2
  constructor
  · rintro ⟨al,fit⟩
    by_contra! ge
    have eq := le_antisymm ij ge
    subst i
    obtain ⟨z,ze⟩ := Nat.dvd_of_mod_eq_zero al
    rw [Nat.mul_comm] at ze
    have head : z * 2^(j+1) = t*2^j := ze.symm.trans start
    have sub : dyadicI j t ⊆ dyadicI (j+1) z :=
      dyadic_nested (Nat.le_succ _) (left_mem j t) (head ▸ left_mem (j+1) z)
    apply (Nat.not_succ_le_self j)
    apply edge_maximal mem sub
    · rw [head]; exact (edge_bounds mem).1
    · rwa [Nat.succ_mul,← ze]
  · intro lt
    have dv := pow_dvd_pow (2 : ℕ) lt
    exact ⟨Nat.mod_eq_zero_of_dvd (start.symm ▸ dvd_mul_of_dvd_right dv t),
      (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) lt) k).trans up⟩

theorem advance_safe : ClockSafe advance := by rfl

theorem advance_det : ClockDeterministic advance := by rfl

theorem Fixed.trans {s z w : Data} (h : Fixed s z) (g : Fixed z w) : Fixed s w :=
  fun j hj => (g j hj).trans (h j hj)

variable (P : Program) (X Y : Fin n → ℝ)
private theorem widthTest_correct (tape : ℕ → Fin (radix P n)) (s : Data)
    (base : Base n s) (fit : 2*(r+1)+2 < radix P n)
    (mem : (j,t) ∈ edge lowDepth r) (start : k=t*2^j) (ij : i≤j)
    (cur : s.reg 53=k) (wide : s.reg 2=2^i) (top : s.reg 3=r+1) :
    ∃ u ≤ 6, ∃ z, Exec P X Y tape widthTest s u z ∧ z.mem=s.mem ∧ Fixed s z ∧
      z.reg 2=2^i ∧ z.reg 3=r+1 ∧ (z.reg 5 ≤ z.reg 3 ↔ i<j) := by
  have up : k+2^j ≤ r+1 := by rw [start,← Nat.succ_mul]; exact (edge_bounds mem).2
  have pow : (2:ℕ)^i ≤ 2^j := Nat.pow_le_pow_right (by decide) ij
  have dbl : 2^i+2^i < radix P n := by omega
  have endp : k+(2^i+2^i) < radix P n := by omega
  have rem : k%(2^i+2^i) < radix P n := (Nat.mod_le _ _).trans_lt (by omega)
  let ops : List Prim := [.bin 4 .add 2 2, .bin 5 .add 53 4, .bin 6 .rem 53 4]
  let z := calculate P X Y tape s ops
  have test : Exec P X Y tape (straight ops) s 3 z := straight_exec P X Y ops tape s
  have keep : Fixed s z := by
    intro j hj
    simp only [z,ops,calculate,Prim.eval,Data.write,show j≠4 by omega,
      show j≠5 by omega,show j≠6 by omega,if_false]
  have vals : z.reg 5 = k+(2^i+2^i) ∧ z.reg 6=k%(2^i+2^i) := by
    simp (config := {decide := true}) only [z,ops,calculate,Prim.eval,Op.eval,Data.write,
      if_true,if_false,wide,cur,Nat.mod_eq_of_lt dbl,Nat.mod_eq_of_lt endp,
      Nat.mod_eq_of_lt rem,and_self]
  have align := can_double mem start ij
  have zero := (keep.saved.base base).2.2
  have z3 : z.reg 3=r+1 := top
  by_cases eq : z.reg 6 ≤ z.reg 9
  · exact ⟨4,by decide,z,.seq test (.ifTrue eq .skip),rfl,keep,wide,top,by omega⟩
  · refine ⟨6,by decide,_,.seq test (.ifFalse eq (.prim (.bin 5 .add 3 1))),rfl,
      keep.trans ?_,wide,top,?_⟩
    · intro j hj
      exact if_neg (by omega)
    · change (z.reg 3 + z.reg 1) % radix P n ≤ z.reg 3 ↔ i<j
      rw [z3,(keep.saved.base base).2.1,Nat.mod_eq_of_lt (by omega)]
      omega

private theorem grow_correct (mem : (j,t) ∈ edge lowDepth r) (start : k=t*2^j)
    (fit : 2*(r+1)+2 < radix P n) (fuel : ℕ) (w : ℕ → Fin (radix P n))
    (s : Data) (base : Base n s) (i : ℕ) (count : i+fuel=j)
    (cur : s.reg 53=k) (wide : s.reg 2=2^i) (top : s.reg 3=r+1)
    (cond : s.reg 5 ≤ s.reg 3 ↔ i<j) :
    ∃ u ≤ 9*fuel+2, ∃ z, Exec P X Y w grow s u z ∧ z.mem=s.mem ∧ Fixed s z ∧
      z.reg 2=2^j := by
  induction fuel generalizing w s i with
  | zero =>
    exact ⟨2,by omega,s,.whileFalse (by omega),rfl,fun _ _ => rfl,by rwa [← count]⟩
  | succ fuel ih =>
    let y := s.write (radix P n) 2 (s.reg 2+s.reg 2)
    have keep : Fixed s y := by intro j hj; exact if_neg (by omega)
    have up : k+2^j ≤ r+1 := by rw [start,← Nat.succ_mul]; exact (edge_bounds mem).2
    have pow : (2:ℕ)^(i+1) ≤ 2^j := Nat.pow_le_pow_right (by decide) (by omega)
    have new : y.reg 2=2^(i+1) := by
      change (s.reg 2+s.reg 2)%radix P n = _
      rw [wide,← Nat.mul_two,← Nat.pow_succ,Nat.mod_eq_of_lt (by omega)]
    obtain ⟨u,hu,b,step,eq,stay,b2,b3,test⟩ :=
      widthTest_correct P X Y (dropTape (dropTape w 1) 1) y (keep.saved.base base) fit mem
        start (by omega : i+1≤j) cur new top
    have stable := keep.trans stay
    obtain ⟨v,hv,z,loop,ez,sz,z2⟩ :=
      ih (dropTape w (1+(1+u)+1)) b (stable.saved.base base) (i+1) (by omega)
        ((stable 53 (by decide)).trans cur) b2 b3 test
    exact ⟨1+(1+u)+1+v,by omega,z,
      .whileTrue (cond.mpr (by omega)) (.seq (.prim (.bin 2 .add 2 2)) step) loop,
      ez.trans eq,stable.trans sz,z2⟩

theorem advance_correct (tape : ℕ → Fin (radix P n)) (s : Data)
    (base : Base n s) (fit : 2*(r+1)+2 < radix P n)
    (mem : (j,t) ∈ edge lowDepth r) (start : k=t*2^j)
    (cur : s.reg 53=k) (top : s.reg 55=r) :
    ∃ u ≤ 9*j+11, ∃ z, Exec P X Y tape advance s u z ∧ z.mem=s.mem ∧ Saved s z ∧
      z.reg 61=s.reg 61 ∧ z.reg 53=k+2^j := by
  let ops : List Prim := [.const 2 1,.bin 3 .add 55 1]
  let y := calculate P X Y tape s ops
  have init : Exec P X Y tape (straight ops) s 2 y := straight_exec P X Y ops tape s
  have keep : Fixed s y := by
    intro j hj
    simp only [y,ops,calculate,Prim.eval,Data.write,show j≠2 by omega,show j≠3 by omega,if_false]
  have y2 : y.reg 2=2^0 := Nat.mod_eq_of_lt (show 1 < radix P n by omega)
  have y3 : y.reg 3=r+1 := by
    change (s.reg 55+s.reg 1) % radix P n = _
    rw [top,base.2.1,Nat.mod_eq_of_lt (by omega)]
  obtain ⟨u,hu,b,step,eq,stay,b2,b3,test⟩ :=
    widthTest_correct P X Y (dropTape tape 2) y (keep.saved.base base) fit mem start
      (Nat.zero_le j) cur y2 y3
  have stable := keep.trans stay
  obtain ⟨v,hv,z,loop,ez,sz,z2⟩ :=
    grow_correct P X Y mem start fit j (dropTape (dropTape tape 2) u) b (stable.saved.base base) 0
      (by omega) ((stable 53 (by decide)).trans cur) b2 b3 test
  have fixed := stable.trans sz
  refine ⟨2+(u+(v+1)),by omega,_,.seq init (.seq step (.seq loop (.prim (.bin 53 .add 53 2)))),
    ez.trans eq,fixed.saved.trans ?_,fixed 61 (by decide),?_⟩
  · intro j hj
    exact if_neg (by omega)
  · have up : k+2^j ≤ r+1 := by rw [start,← Nat.succ_mul]; exact (edge_bounds mem).2
    change (z.reg 53+z.reg 2)%radix P n = _
    rw [fixed 53 (by decide),cur,z2,Nat.mod_eq_of_lt (by omega)]

end XYSort.RAM.Endpt.Build
end

-- Solutions.EdgeInterface
section
namespace XYSort.RAM.Endpt.Build
open WT MS Trie
variable {n : ℕ}
theorem edgeCmd_safe (b : Bool) : ClockSafe (edgeCmd b) := by
  have h : (readAt b).clockSafe=true := read_safe b
  change ((true && ((readAt b).clockSafe && true)) &&
    ((readAt b).clockSafe && (put.clockSafe && advance.clockSafe))) = true
  simp [h,show put.clockSafe=true from put_safe,show advance.clockSafe=true from advance_safe]

theorem edgeCmd_det (b : Bool) : ClockDeterministic (edgeCmd b) := by
  have h : (readAt b).clockDeterministic=true := read_det b
  change ((true && ((readAt b).clockDeterministic && true)) &&
    (true && ((readAt b).clockDeterministic && (put.clockDeterministic && advance.clockDeterministic)))) = true
  simp [h,show put.clockDeterministic=true from put_det,
    show advance.clockDeterministic=true from advance_det]

structure Room (P : Program) (n a q d u h p : ℕ) : Prop where
  index : nextFree n a ≤ d ∧ nextFree n a ≤ p
  ranks : u+h+2 ≤ d ∧ u+h+2 ≤ p
  dict : d+(modelBits n+3+1)*q < radix P n
  payload : p+13*((modelBits n+3+1)*q) < radix P n
  apart : d+(modelBits n+3+1)*q ≤ p ∨ p+13*((modelBits n+3+1)*q) ≤ d
  width : 2*(modelBits n+3+1)+2 < radix P n

def hashAt (D y q k : ℕ) := prefixBits D k y % q

def Written (z : Data) (D y q k d r l mid h p : ℕ) (R : ℕ → ℕ) :=
  z.mem (d+k*q+hashAt D y q k) = r+1 ∧
  packetData z (recordBase p q k (hashAt D y q k)) (hashAt D y q r) R l mid h

def Outside (D y q k d p i : ℕ) :=
  i ≠ d+k*q+hashAt D y q k ∧
    (i < recordBase p q k (hashAt D y q k) ∨ recordBase p q k (hashAt D y q k)+13 ≤ i)

def EdgeResult (s z : Data) (D y q d lo r l mid h p : ℕ) (R : ℕ → ℕ) :=
  (∀ k, Starts (edge lo r) k → Written z D y q k d r l mid h p R) ∧
  ∀ i, (∀ k, Starts (edge lo r) k → Outside D y q k d p i) → z.mem i = s.mem i

def EdgeSpec (cmd : Bool → Cmd) :=
  ∀ {n : ℕ} (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
    (a q : ℕ) (A B : Fin n → ℕ) (b : Bool) (x : Cell n)
    (d lo r u l mid h p : ℕ) (R : ℕ → ℕ),
    120000000 ≤ n → 70 ≤ P.factor → a ≤ n^5 → WT.Ready s a q A B →
    Regs s x d r u l mid h p → s.reg 53=lo → lo ≤ r → r ≤ modelBits n+3 →
    l ≤ mid → mid ≤ h → Room P n a q d u h p →
    (∀ j ≤ h+1, s.mem (u+j)=R j) → (∀ j ≤ h+1, R j < radix P n) →
    let D := modelBits n+3
    let y := reprValues (sums A B) D b x
    ∃ t ≤ 2000*(height D+1)^2, ∃ z, Exec P X Y tape (cmd b) s t z ∧ Saved s z ∧
      EdgeResult s z D y q d lo r l mid h p R

end XYSort.RAM.Endpt.Build
end

-- Solutions.GridInvariant
section
namespace XYSort.RAM.Endpt.Build
open WT MS Trie Finset
variable {n D q k v r w t c d p m i l h : ℕ} {s z : Data} {S : Finset (Cell n)}
    {f rank : Cell n → ℕ} {e : ℕ → Cell n} {R : ℕ → ℕ}
structure Clean (S : Finset (Cell n)) (f : Cell n → ℕ) (D q : ℕ) : Prop where
  pos : 0<q
  top : ∀ x ∈ S, f x < 2^(D-1)
  exactKeys : ∀ k ≤ D, ∀ x ∈ S, ∀ y ∈ S, hashAt D (f x) q k = hashAt D (f y) q k →
    prefixBits D k (f x)=prefixBits D k (f y)

theorem Clean.bound (ok : Clean S f D q) (x : Cell n) (hx : x∈S) : f x < 2^D :=
  (ok.top x hx).trans_le (Nat.pow_le_pow_right (by decide) (by omega))

theorem Clean.unique (ok : Clean S f D q)
    (a : ((k,v),r) ∈ dictionary (S.image f) D)
    (b : ((k,w),t) ∈ dictionary (S.image f) D) (eq : v%q=w%q) : v=w ∧ r=t := by
  obtain ⟨x,hx,rx,rfl,sx⟩ := mem_dictionary.mp a
  obtain ⟨y,hy,ty,rfl,sy⟩ := mem_dictionary.mp b
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  have bd (u : ℕ) (hu : u∈S.image f) : u<2^D := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hu
    exact ok.bound z hz
  have hk := (edge_least sx).1.trans (node_bound rx)
  have same := ok.exactKeys k hk i hi j hj eq
  exact ⟨same,(path_consistency bd (mem_image_of_mem _ hi) (mem_image_of_mem _ hj)
    hk same rx (edge_least sx).1 (edge_least sx).2 ty (edge_least sy).1 (edge_least sy).2).1⟩

def Slot (s : Data) (S : Finset (Cell n)) (f rank : Cell n → ℕ) (D q d p k v r : ℕ) :=
  let ptr := recordBase p q k (v%q)
  s.mem (d+k*q+v%q)=r+1 ∧ ∃ y ∈ S, r ∈ nodes (S.image f) D (f y) ∧
    ((k,v),r) ∈ edgeRecords (S.image f) D (f y) r ∧
    s.mem ptr=prefixBits D r (f y)%q ∧
    ∀ j<3, (r<D ∨ j=2) → Cover4 s (recordSlot ptr j) n (packet S f D r (f y) j) rank

theorem Slot.move (sl : Slot s S f rank D q d p k v r)
    (dict : z.mem (d+k*q+v%q)=s.mem (d+k*q+v%q))
    (pl : ∀ j<13, z.mem (recordBase p q k (v%q)+j)=s.mem (recordBase p q k (v%q)+j)) :
    Slot z S f rank D q d p k v r := by
  obtain ⟨dct,y,hy,node,edge,endp,all⟩ := sl
  refine ⟨dict.trans dct,y,hy,node,edge,(pl 0 (by decide)).trans endp,fun j hj good =>
    (all j hj good).move (fun u hu => ?_)⟩
  unfold recordSlot
  rw [Nat.add_assoc,Nat.add_assoc,pl _ (by omega)]

def Unused (s : Data) (S : Finset (Cell n)) (f : Cell n → ℕ) (D q d : ℕ) :=
  ∀ k ≤ D, ∀ c<q, (∀ v r, ((k,v),r) ∈ dictionary (S.image f) D → v%q≠c) →
    s.mem (d+k*q+c)=0

def Stored (s : Data) (S : Finset (Cell n)) (f rank : Cell n → ℕ)
    (D q d p : ℕ) (e : ℕ → Cell n) (i r : ℕ) :=
  ∀ k v, ((k,v),r) ∈ edgeRecords (S.image f) D (f (e i)) r → Slot s S f rank D q d p k v r

theorem finish_tables (ok : Clean S f D q) (sort : SortedKeys S f m e)
    (zero : Unused s S f D q d)
    (all : ∀ i<m, ∀ r, Anchor (f ∘ e) D i r → Stored s S f rank D q d p e i r) :
    AtDict s d q D (S.image f) ∧ Payload s p q D S f rank := by
  have filled (k v r : ℕ) (hr : ((k,v),r) ∈ dictionary (S.image f) D) :
      Slot s S f rank D q d p k v r := by
    obtain ⟨i,hi,an,ed⟩ := (sort.mem_dictionary_iff ok.bound).mp hr
    exact all i hi r an k v ed
  refine ⟨?_,fun k _ v r hr => (filled k v r hr).2⟩
  intro k hk c hc
  change s.mem (d+k*q+c)=_
  by_cases hit : ∃ v r, ((k,v),r) ∈ dictionary (S.image f) D ∧ v%q=c
  · obtain ⟨v,r,hr,rfl⟩ := hit
    rw [read_eq (some r)]
    · exact (filled k v r hr).1
    intro t
    constructor
    · intro ht
      obtain ⟨⟨⟨a,b⟩,u⟩,h,eq⟩ := mem_image.mp ht
      simp only [reduceRecord,Prod.mk.injEq] at eq
      obtain ⟨⟨rfl,he⟩,rfl⟩ := eq
      exact congrArg some (ok.unique hr h he.symm).2
    · intro e
      cases e
      exact mem_image.mpr ⟨_,hr,rfl⟩
  · rw [read_eq none]
    · exact zero k hk c hc (fun v r hr eq => hit ⟨v,r,hr,eq⟩)
    intro t
    refine iff_of_false ?_ (by simp)
    intro ht
    obtain ⟨⟨⟨a,b⟩,u⟩,h,eq⟩ := mem_image.mp ht
    simp only [reduceRecord,Prod.mk.injEq] at eq
    obtain ⟨⟨rfl,he⟩,rfl⟩ := eq
    exact hit ⟨_,_,h,he⟩

end XYSort.RAM.Endpt.Build
end

-- Solutions.EdgeRead
section
namespace XYSort.RAM.Endpt.Build
open WT MS Trie
def edgeDepth (v : ℕ → ℕ) (D i : ℕ) (leaf : Bool) :=
  if leaf then D else if i=0 then 0 else lcp D (v (i-1)) (v i)

def PrepSame (s z : Data) :=
  z.mem=s.mem ∧ ∀ j, j<2 ∨ j=9 ∨ 40≤j ∧ j≠51 ∧ j≠52 ∧ j≠53 ∧ j≠55 ∧ j≠57 ∧
    j≠58 ∧ j≠59 ∧ j≠61 ∧ j≠62 ∧ j≠68 → z.reg j=s.reg j

theorem PrepSame.trans {s z t : Data} (h : PrepSame s z) (k : PrepSame z t) :
    PrepSame s t := ⟨k.1.trans h.1,fun j hj => (k.2 j hj).trans (h.2 j hj)⟩

namespace ProbeEdge
def Quiet (s z : Data) :=
  z.mem=s.mem ∧ ∀ j, j<2 ∨ j=9 ∨ 40≤j ∧ j≠53 ∧ j≠61 ∧ j≠62 ∧ j≠68 → z.reg j=s.reg j

theorem Quiet.trans {s z t : Data} (h : Quiet s z) (k : Quiet z t) : Quiet s t :=
  ⟨k.1.trans h.1,fun j hj => (k.2 j hj).trans (h.2 j hj)⟩

theorem Quiet.same {s z : Data} (h : Quiet s z) : PrepSame s z :=
  ⟨h.1,fun j hj => h.2 j (by omega)⟩

structure Setup {n : ℕ} (P : Program) (s : Data) (a q w m : ℕ)
    (A B : Fin n → ℕ) (e : ℕ → Cell n) : Prop where
  hn : 120000000 ≤ n
  hf : 70 ≤ P.factor
  ha : a ≤ n^5
  hd : modelBits n+3 ≤ n^2
  fit : ∀ y, sums A B y < 2^modelBits n
  ok : WT.Ready s a q A B
  bound : m ≤ n^2
  fw : w+m+1 < radix P n
  arr : ∀ j<m, s.mem (w+j)=(indexCell n (e j)).val
  r64 : s.reg 64=w
  r65 : s.reg 65=m

variable {n a q w m i j : ℕ} {A B : Fin n → ℕ} {e : ℕ → Cell n}
  {P : Program} {s z : Data}
theorem Setup.move (h : Setup P s a q w m A B e) (k : PrepSame s z) :
    Setup P z a q w m A B e :=
  ⟨h.hn,h.hf,h.ha,h.hd,h.fit,h.ok.move (fun i _ => congrFun k.1 i) (fun i hi => k.2 i (by omega)),
    h.bound,h.fw,(fun j hj => by rw [k.1,h.arr j hj]),(k.2 64 (by decide)).trans h.r64,
    (k.2 65 (by decide)).trans h.r65⟩

theorem Setup.room (h : Setup P s a q w m A B e) :
    2*n^2+3 < radix P n ∧ 2*n^2+3 < n^3 := by
  have l := h.hn
  have pow : 4*n^2 ≤ n^3 := by
    rw [Nat.pow_succ' (m:=n) (n:=2)]
    exact Nat.mul_le_mul_right _ (by omega)
  have := radix_power_lt P n (a:=3) (by have := h.hf;omega)
  have := Nat.le_self_pow (by decide : 2≠0) n
  omega

abbrev key (A B : Fin n → ℕ) (b : Bool) := reprValues (sums A B) (modelBits n+3) b

structure Here (s : Data) (e : ℕ → Cell n) (i : ℕ) : Prop where
  row : s.reg 51=(e i).1.val
  col : s.reg 52=(e i).2.val
  pos : s.reg 63=i

theorem Here.move (h : Here s e i) (k : Quiet s z) : Here z e i :=
  ⟨(k.2 51 (by decide)).trans h.row,(k.2 52 (by decide)).trans h.col,
    (k.2 63 (by decide)).trans h.pos⟩

variable (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
theorem readOther (g : Setup P s a q w m A B e) (hj : j<m) (atj : s.reg 68=j) :
    ∃ z, Exec P X Y tape (straight otherOps) s 4 z ∧ Quiet s z ∧
      z.reg 38=s.reg 38 ∧ z.reg 39=s.reg 39 ∧ z.reg 53=s.reg 53 ∧ z.reg 68=j ∧
      z.reg 61=(e j).1.val ∧ z.reg 62=(e j).2.val := by
  have := g.room.1
  have h := g.fw
  have h₁ := (e j).1.isLt.trans (input_fits P)
  have h₂ := (e j).2.isLt.trans (input_fits P)
  have hid : (indexCell n (e j)).val < radix P n :=
    (indexCell n (e j)).isLt.trans (by omega)
  refine ⟨_,straight_exec P X Y otherOps tape s,⟨rfl,?_⟩,rfl,rfl,rfl,atj,?_⟩
  · intro k hk
    simp only [otherOps,calculate,Prim.eval,Data.write,if_false,show k ≠ 2 by omega,
      show k ≠ 61 by omega,show k ≠ 62 by omega]
  simp (config := {decide := true}) only [otherOps,calculate,Prim.eval,Data.write,Op.eval,
    if_true,if_false,g.r64,atj,g.ok.base.1,Nat.mod_eq_of_lt (show w+j<radix P n by omega),
    g.arr j hj,Nat.mod_eq_of_lt hid,indexCell_div,indexCell_rem,Nat.mod_eq_of_lt h₁,
    Nat.mod_eq_of_lt h₂,and_self]

theorem lcpOther (g : Setup P s a q w m A B e) (h : Here s e i)
    (b : Bool) (hj : j<m) (atj : s.reg 68=j) :
    ∃ t ≤ 1000*ell n+4, ∃ z, Exec P X Y tape (otherLcp b) s t z ∧ Quiet s z ∧
      z.reg 2=lcp (modelBits n+3) (key A B b (e i)) (key A B b (e j)) := by
  obtain ⟨v,read,kv,_,_,_,_,v61,v62⟩ := readOther X Y tape g hj atj
  have hv := h.move kv
  obtain ⟨t,ht,z,run,zm,kz,out⟩ :=
    (g.move kv.same).ok.lcp_query P X Y (dropTape tape 4) g.hn g.hf g.ha g.hd g.fit b
      (e i) (e j) hv.row hv.col v61 v62
  exact ⟨4+t,by omega,z,.seq read run,kv.trans ⟨zm,fun k hk => kz k (by omega)⟩,out⟩

end ProbeEdge
end XYSort.RAM.Endpt.Build
end

-- Solutions.EdgePrepareSpec
section
namespace XYSort.RAM.Endpt.Build
open WT MS Trie
theorem PrepSame.ready {n a q : ℕ} {A B : Fin n → ℕ} {s z : Data}
    (h : PrepSame s z) (ok : WT.Ready s a q A B) : WT.Ready z a q A B :=
  ok.move (fun i _ => congrFun h.1 i) (fun j hj => h.2 j (by omega))

namespace ProbeEdge
end ProbeEdge
open ProbeEdge
set_option maxHeartbeats 2000000 in
theorem prepare_safe (b leaf : Bool) : ClockSafe (prepareCmd b leaf) := by
  cases b <;> cases leaf <;> unfold ClockSafe <;> decide +kernel

set_option maxHeartbeats 2000000 in
theorem prepare_det (b leaf : Bool) : ClockDeterministic (prepareCmd b leaf) := by
  cases b <;> cases leaf <;> unfold ClockDeterministic <;> decide +kernel

def PrepareSpec (cmd : Bool → Bool → Cmd) :=
  ∀ {n a q i m w d u p : ℕ} {A B : Fin n → ℕ} {S : Finset (Cell n)} {e : ℕ → Cell n}
    (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data) (b leaf : Bool),
    120000000 ≤ n → 70 ≤ P.factor → a ≤ n^5 → modelBits n+3 ≤ n^2 →
    (∀ y, sums A B y < 2^modelBits n) → WT.Ready s a q A B → m ≤ n^2 →
    w+m+1 < radix P n → i<m → (∀ j<m, s.mem (w+j)=(indexCell n (e j)).val) →
    s.reg 54=d → s.reg 56=u → s.reg 60=p → s.reg 63=i → s.reg 64=w → s.reg 65=m →
    let D:=modelBits n+3
    let f:=Trie.reprValues (sums A B) D b
    let r:=edgeDepth (f ∘ e) D i leaf
    SortedKeys S f m e → ∃ t ≤ 10000*ell n, ∃ z l h, Exec P X Y tape (cmd b leaf) s t z ∧
      PrepSame s z ∧ Anchor (f ∘ e) D i r ∧ Cuts (f ∘ e) m D r (f (e i)) l h ∧
      Regs z (e i) d r u l (if r=0 then m else i) h p ∧ z.reg 53=edgeLow (f ∘ e) m D r i l h

end XYSort.RAM.Endpt.Build
end

-- Solutions.GridStep
section
namespace XYSort.RAM.Endpt.Build
open WT MS Trie Finset
variable {n D q k v r w t c d p m i l h : ℕ} {s z : Data} {S : Finset (Cell n)}
    {f rank : Cell n → ℕ} {e : ℕ → Cell n} {R : ℕ → ℕ}
structure Update (s z : Data) (S : Finset (Cell n)) (f rank : Cell n → ℕ)
    (D q d p : ℕ) : Prop where
  outside : Frame s z d (p+13*((D+1)*q)-d)
  zero : Unused s S f D q d → Unused z S f D q d
  keep : ∀ k v r, ((k,v),r) ∈ dictionary (S.image f) D →
    Slot s S f rank D q d p k v r → Slot z S f rank D q d p k v r

theorem Update.trans {y : Data} (u : Update s y S f rank D q d p)
    (v : Update y z S f rank D q d p) : Update s z S f rank D q d p :=
  ⟨fun j h => (v.outside j h).trans (u.outside j h), v.zero ∘ u.zero,
   fun k a r e => v.keep k a r e ∘ u.keep k a r e⟩

theorem Update.stored (u : Update s z S f rank D q d p) (ok : Clean S f D q)
    (sort : SortedKeys S f m e) (hi : i<m) (an : Anchor (f ∘ e) D i r)
    (h : Stored s S f rank D q d p e i r) : Stored z S f rank D q d p e i r :=
  fun k v entry => u.keep k v r ((sort.mem_dictionary_iff ok.bound).mpr ⟨i,hi,an,entry⟩)
    (h k v entry)

theorem index_last (hk : k ≤ D) (hc : c<q) : k*q+c < (D+1)*q := by
  have h := Nat.mul_le_mul_right q (show k+1 ≤ D+1 by omega)
  rw [Nat.succ_mul k] at h; omega

private theorem split_index {j x : ℕ} (hc : c<q) (hx : x<q) (eq : k*q+c=j*q+x) :
    k=j ∧ c=x := by
  rcases lt_trichotomy k j with h|h|h
  · have le := Nat.mul_le_mul_right q h; rw [Nat.succ_mul] at le; omega
  · subst j; exact ⟨rfl,by omega⟩
  · have le := Nat.mul_le_mul_right q h; rw [Nat.succ_mul] at le; omega

set_option maxHeartbeats 1500000 in
theorem update_edge (ok : Clean S f D q) (sort : SortedKeys S f m e)
    (pad : PaddedRanks m e rank R) (sep : d+(D+1)*q ≤ p) (hi : i<m)
    (an : Anchor (f ∘ e) D i r) (cuts : Cuts (f ∘ e) m D r (f (e i)) l h)
    (run : EdgeResult s z D (f (e i)) q d (edgeLow (f ∘ e) m D r i l h) r l
      (if r=0 then m else i) h p R) :
    Update s z S f rank D q d p ∧ Stored z S f rank D q d p e i r := by
  let y := f (e i)
  let lo := edgeLow (f ∘ e) m D r i l h
  let code := hashAt D y q
  have small (j : ℕ) : code j<q := Nat.mod_lt _ ok.pos
  have node := sort.anchor_node hi an
  have edgeAt (j : ℕ) (hj : Starts (edge lo r) j) :
      ((j,prefixBits D j y),r) ∈ edgeRecords (S.image f) D y r :=
    (sort.edge_equiv ok.bound hi an cuts).mpr ⟨rfl,hj⟩
  have ent (j : ℕ) (hj : Starts (edge lo r) j) :
      ((j,prefixBits D j y),r) ∈ dictionary (S.image f) D :=
    (sort.mem_dictionary_iff ok.bound).mpr ⟨i,hi,an,edgeAt j hj⟩
  have lim (j : ℕ) (hj : Starts (edge lo r) j) : j*q+code j < (D+1)*q :=
    index_last ((edge_least (edge_mem.mp (edgeAt j hj)).2.2).1.trans (node_bound node)) (small j)
  have wrote : Stored z S f rank D q d p e i r := by
    intro j v hj
    obtain ⟨rfl,st⟩ := (sort.edge_equiv ok.bound hi an cuts).mp hj
    obtain ⟨ptr,words⟩ := run.1 j st
    refine ⟨ptr,e i,sort.mem i hi,node,hj,words.1,?_⟩
    exact fun b hb use => words.cover sort pad (sort.anchor_split ok.top hi an cuts) b hb use
  have untouched (k c : ℕ) (hk : k≤D) (hc : c<q)
      (no : ∀ j, Starts (edge lo r) j → k*q+c ≠ j*q+code j) :
      z.mem (d+k*q+c)=s.mem (d+k*q+c) := by
    apply run.2
    intro j hj
    have := no j hj
    have := index_last hk hc
    change _ ≠ d+j*q+code j ∧ _
    refine ⟨by omega,Or.inl ?_⟩
    unfold recordBase; omega
  refine ⟨⟨?_,?_,?_⟩,wrote⟩
  · intro b hb
    apply run.2
    intro j hj
    have := lim j hj
    change b ≠ d+j*q+code j ∧ (b < recordBase p q j (code j) ∨ recordBase p q j (code j)+13 ≤ b)
    unfold recordBase
    omega
  · intro zero k hk c hc miss
    refine (untouched k c hk hc ?_).trans (zero k hk c hc miss)
    intro j hj eq
    obtain ⟨rfl,rfl⟩ := split_index hc (small j) eq
    exact miss _ _ (ent k hj) rfl
  · intro k v t hit slot
    have hk : k≤D := by
      obtain ⟨x,_,nd,_,st⟩ := mem_dictionary.mp hit
      exact (edge_least st).1.trans (node_bound nd)
    have hv := Nat.mod_lt v ok.pos
    by_cases matches' : ∃ j, Starts (edge lo r) j ∧ k*q+v%q=j*q+code j
    · obtain ⟨j,hj,eq⟩ := matches'
      obtain ⟨rfl,eq'⟩ := split_index hv (small j) eq
      obtain ⟨rfl,rfl⟩ := ok.unique hit (ent k hj) eq'
      exact wrote _ _ (edgeAt k hj)
    push Not at matches'
    refine slot.move (untouched k _ hk hv matches') ?_
    intro b hb
    apply run.2
    intro j hj
    have := lim j hj
    have := matches' j hj
    change _ ≠ d+j*q+code j ∧ (_ < recordBase p q j (code j) ∨ recordBase p q j (code j)+13 ≤ _)
    unfold recordBase
    omega

end XYSort.RAM.Endpt.Build
end

-- Solutions.GridEntry
section
namespace XYSort.RAM.Endpt.Build
open WT MS Trie Finset
variable {n a q d p w u m i : ℕ} {s z : Data} {S : Finset (Cell n)}
  {e : ℕ → Cell n} {R : ℕ → ℕ} {A B : Fin n → ℕ} {b : Bool}
  {P : Program} {rank : Cell n → ℕ}
theorem clean_of_ready (ok : WT.Ready s a q A B) (fit : ∀ y, sums A B y < 2^modelBits n)
    (b : Bool) (S : Finset (Cell n)) : Clean S (reprF A B b) (modelBits n+3) q := by
  refine ⟨ok.pos,fun y _ => reprValues_top b (fit y),?_⟩
  intro k hk x _ y _ eq
  cases b
  · exact (ok.exactKeys false k hk x y).mp eq
  · exact (ok.exactKeys true k hk x y).mp eq

structure Config (P : Program) (A B : Fin n → ℕ) (S : Finset (Cell n))
    (rank : Cell n → ℕ) (b : Bool) (a q d p w u m : ℕ) (e : ℕ → Cell n) (R : ℕ → ℕ) : Prop where
  hn : 120000000 ≤ n
  hf : 70 ≤ P.factor
  ha : a ≤ n^5
  hd : modelBits n+3 ≤ n^2
  fit : ∀ y, sums A B y < 2^modelBits n
  hm : m ≤ n^2
  room : Room P n a q d u m p
  sep : d+(modelBits n+3+1)*q ≤ p
  fw : w+m+1 ≤ d
  sorted : SortedKeys S (reprF A B b) m e
  pad : PaddedRanks m e rank R

structure Aux (s : Data) (A B : Fin n → ℕ) (a q d p w u m : ℕ) (e : ℕ → Cell n) (R : ℕ → ℕ) :
    Prop where
  ok : WT.Ready s a q A B
  arr : ∀ j<m, s.mem (w+j)=(indexCell n (e j)).val
  ranks : ∀ j ≤ m+1, s.mem (u+j)=R j
  r54 : s.reg 54=d
  r56 : s.reg 56=u
  r60 : s.reg 60=p
  r64 : s.reg 64=w
  r65 : s.reg 65=m

def Stays (s z : Data) := ∀ j, j<2 ∨ j=9 ∨ 40≤j ∧ j≤50 ∨ j=54 ∨ j=56 ∨ j=60 ∨
    j=64 ∨ j=65 ∨ 69≤j → z.reg j=s.reg j

theorem Stays.trans {y : Data} (h : Stays s y) (g : Stays y z) : Stays s z :=
  fun j hj => (g j hj).trans (h j hj)

theorem Aux.move (aux : Aux s A B a q d p w u m e R) (lo : nextFree n a ≤ d)
    (fw : w+m+1 ≤ d) (fu : u+m+2 ≤ d) (reg : Stays s z)
    (mem : ∀ j<d, z.mem j=s.mem j) : Aux z A B a q d p w u m e R :=
  ⟨aux.ok.move (fun j hj => mem j (hj.trans_le lo)) (fun j hj => reg j (by omega)),
    fun j hj => (mem _ (by omega)).trans (aux.arr _ hj),
    fun j hj => (mem _ (by omega)).trans (aux.ranks _ hj),
    (reg 54 (by decide)).trans aux.r54,(reg 56 (by decide)).trans aux.r56,
    (reg 60 (by decide)).trans aux.r60,(reg 64 (by decide)).trans aux.r64,
    (reg 65 (by decide)).trans aux.r65⟩

theorem makeEdge_safe (b leaf : Bool) : ClockSafe (makeEdge b leaf) :=
  Bool.and_eq_true_iff.mpr ⟨prepare_safe b leaf,edgeCmd_safe b⟩

theorem makeEdge_det (b leaf : Bool) : ClockDeterministic (makeEdge b leaf) :=
  Bool.and_eq_true_iff.mpr ⟨prepare_det b leaf,edgeCmd_det b⟩

set_option maxHeartbeats 1250000 in
theorem Config.make (cfg : Config P A B S rank b a q d p w u m e R)
    (prep : PrepareSpec prepareCmd) (write : EdgeSpec edgeCmd)
    (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (aux : Aux s A B a q d p w u m e R)
    (hi : i<m) (idx : s.reg 63=i) (leaf : Bool) :
    let f := reprF A B b
    let D := modelBits n+3
    ∃ t ≤ 42000*(ell n)^2, ∃ z, Exec P X Y tape (makeEdge b leaf) s t z ∧
      Stays s z ∧ z.reg 63=s.reg 63 ∧ Update s z S f rank D q d p ∧
      Stored z S f rank D q d p e i (edgeDepth (f ∘ e) D i leaf) := by
  intro f D
  have clean := clean_of_ready aux.ok cfg.fit b S
  have limit := cfg.room.dict
  obtain ⟨x,hx,v,l,h,ev,mv,anchor,cuts,regs,low⟩ := prep P X Y tape s b leaf
    cfg.hn cfg.hf cfg.ha cfg.hd cfg.fit aux.ok cfg.hm
    (cfg.fw.trans_lt ((Nat.le_add_right _ _).trans_lt limit)) hi aux.arr aux.r54 aux.r56
    aux.r60 idx aux.r64 aux.r65 cfg.sorted
  let r := edgeDepth (f ∘ e) D i leaf
  have rd : r ≤ D := node_bound (cfg.sorted.anchor_node hi anchor)
  have lowle : edgeLow (f ∘ e) m D r i l h ≤ r := by
    rw [←cfg.sorted.edge_low clean.bound hi rd cuts]
    exact low_le _ _
  have sp := cfg.sorted.anchor_split clean.top hi anchor cuts
  have room : Room P n a q d u h p := by
    obtain ⟨index,ranks,di,pl,ap,width⟩ := cfg.room
    have := cuts.end_le
    exact ⟨index,⟨by omega,by omega⟩,di,pl,ap,width⟩
  have hf := cfg.hf
  have rad := radix_power_lt P n (a:=2) (by omega)
  have end_le := cuts.end_le
  obtain ⟨y,hy,z,ez,sz,out⟩ := write P X Y (dropTape tape x) v a q A B b (e i) d _ r u
    l _ h p R cfg.hn cfg.hf cfg.ha (mv.ready aux.ok) regs low lowle rd sp.lo sp.hi room
    (fun j hj => (congrFun mv.1 _).trans (aux.ranks _ (by omega)))
    (fun j hj => (cfg.pad.1 j (by omega)).trans rad)
  obtain ⟨update,result⟩ := update_edge clean cfg.sorted cfg.pad cfg.sep hi anchor cuts out
  have hl := model_height (n:=n) ((by decide : 2 ≤ 120000000).trans cfg.hn)
  have hr := Nat.pow_le_pow_left hl 2
  rw [mul_pow] at hr
  have el : ell n ≤ (ell n)^2 := Nat.le_self_pow (by decide) _
  refine ⟨x+y,by omega,z,.seq ev ez,?_,(sz 63 (by decide)).trans (mv.2 63 (by decide)),?_,result⟩
  · intro j hj; exact (sz j (by omega)).trans (mv.2 j (by omega))
  · refine ⟨fun j hj => (update.outside j hj).trans (congrFun mv.1 j),?_,?_⟩
    · intro fresh; apply update.zero
      intro k hk c hc miss; rw [mv.1]; exact fresh _ hk _ hc miss
    · intro k t r h old
      exact update.keep k t r h (old.move (congrFun mv.1 _) (fun _ _ => congrFun mv.1 _))

end XYSort.RAM.Endpt.Build
end

-- Solutions.EdgeStep
section
namespace XYSort.RAM.Endpt.Build
open WT MS Trie
variable {n a q d lo r u l mid h p k j t : ℕ} {P : Program} {A B : Fin n → ℕ}
    {x : Cell n} {s z : Data} {R : ℕ → ℕ}
theorem Saved.ready (keep : Saved s z) (ok : WT.Ready s a q A B)
    (mem : ∀ i < nextFree n a, z.mem i=s.mem i) : WT.Ready z a q A B :=
  ok.move mem (fun j hj => keep j (by omega))

theorem Room.outside (rm : Room P n a q d u h p) (y k : ℕ) {i : ℕ}
    (hi : i < nextFree n a ∨ i ≤ u+h+1) : Outside (modelBits n+3) y q k d p i := by
  have := rm.index
  have := rm.ranks
  unfold Outside recordBase
  omega

theorem hash_lt (D y q k : ℕ) (hq : 0<q) : hashAt D y q k < q := Nat.mod_lt _ hq

variable (P : Program) (X Y : Fin n → ℝ)
theorem edgeSetup_correct (tape : ℕ → Fin (radix P n)) (s : Data) (b : Bool)
    (hn : 120000000 ≤ n) (hf : 70 ≤ P.factor) (ha : a ≤ n^5) (ok : WT.Ready s a q A B)
    (regs : Regs s x d r u l mid h p) (cur : s.reg 53=lo) (lr : lo ≤ r)
    (rd : r ≤ modelBits n+3) (rm : Room P n a q d u h p) :
    let D := modelBits n+3
    let y := reprValues (sums A B) D b x
    ∃ v ≤ 164, ∃ z, Exec P X Y tape (edgeSetup b) s v z ∧ z.mem=s.mem ∧ Saved s z ∧
      z.reg 53=lo ∧ z.reg 61=hashAt D y q r := by
  intro D y
  have width := rm.width
  let before : List Prim := [.bin 61 .add 53 9,.bin 53 .add 55 9]
  let c := calculate P X Y tape s before
  have start : Exec P X Y tape (straight before) s 2 c := straight_exec P X Y before tape s
  have keep : Saved s c := by
    intro j hj
    simp only [c,before,calculate,Prim.eval,Data.write,show j≠61 by omega,show j≠53 by omega,if_false]
  have c53 : c.reg 53=r := by
    change (s.reg 55+s.reg 9)%radix P n = _
    rw [regs.depth,ok.base.2.2,Nat.add_zero,Nat.mod_eq_of_lt (by omega)]
  have c61 : c.reg 61=lo := by
    change (s.reg 53+s.reg 9)%radix P n = _
    rw [cur,ok.base.2.2,Nat.add_zero,Nat.mod_eq_of_lt (by omega)]
  obtain ⟨v,hv,e,run,mem,stay,tag,_⟩ :=
    (keep.ready ok (fun _ _ => rfl)).query P X Y (dropTape tape 2) hn hf ha b x r rd
      (regs.move keep).row (regs.move keep).col c53
  have fixed : Fixed c e := fun i hi => stay i (by omega)
  have base := (keep.trans fixed.saved).base ok.base
  have e61 := (fixed 61 (by decide)).trans c61
  have eq : e.reg 2=hashAt D y q r := by cases b <;> exact tag
  have cap : q < radix P n := ok.small.trans_lt (radix_power_lt P n (a:=60) (by omega))
  have small := (hash_lt D y q r ok.pos).trans cap
  let after : List Prim := [.bin 53 .add 61 9,.bin 61 .add 2 9]
  refine ⟨2+(v+2),by omega,_,.seq start (.seq run
    (straight_exec P X Y after (dropTape (dropTape tape 2) v) e)),mem,
      (keep.trans fixed.saved).trans ?_,?_⟩
  · intro j hj
    simp only [after,calculate,Prim.eval,Data.write,show j≠61 by omega,show j≠53 by omega,if_false]
  · simp (config := {decide := true}) only [after,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,e61,eq,base.2.2,Nat.add_zero,Nat.mod_eq_of_lt small,
      Nat.mod_eq_of_lt (show lo<radix P n by omega),and_self]

theorem edgeBody_correct (tape : ℕ → Fin (radix P n)) (s : Data) (b : Bool)
    (hn : 120000000 ≤ n) (hf : 70 ≤ P.factor) (ha : a ≤ n^5) (ok : WT.Ready s a q A B)
    (regs : Regs s x d r u l mid h p) (cur : s.reg 53=k) (mem : (j,t) ∈ edge lo r)
    (start : k=t*2^j) (rd : r ≤ modelBits n+3) (lm : l≤mid) (mh : mid≤h)
    (rm : Room P n a q d u h p)
    (read : ∀ i ≤ h+1, s.mem (u+i)=R i) (fit : ∀ i ≤ h+1, R i < radix P n) :
    let D := modelBits n+3
    let y := reprValues (sums A B) D b x
    s.reg 61=hashAt D y q r →
    ∃ v ≤ 216+9*j, ∃ z, Exec P X Y tape (edgeBody b) s v z ∧ Saved s z ∧
      z.reg 53=k+2^j ∧ z.reg 61=s.reg 61 ∧ Written z D y q k d r l mid h p R ∧
      ∀ i, Outside D y q k d p i → z.mem i=s.mem i := by
  intro D y tag
  have width := rm.width
  have up : k+2^j ≤ r+1 := by rw [start,← Nat.succ_mul]; exact (edge_bounds mem).2
  have pos := Nat.two_pow_pos j
  have kd : k ≤ D := by unfold D; omega
  obtain ⟨v,hv,c,run,eq,stable,key,_⟩ :=
    ok.query P X Y tape hn hf ha b x k kd regs.row regs.col cur
  have keep : Fixed s c := fun i hi => stable i (by omega)
  have c2 : c.reg 2=hashAt D y q k := by cases b <;> exact key
  have dk := Nat.mul_le_mul_right q (show k+1 ≤ D+1 by omega)
  rw [Nat.succ_mul k] at dk
  have small := hash_lt D y q k ok.pos
  have dl : d+k*q+hashAt D y q k < d+(D+1)*q := by omega
  have pl : recordBase p q k (hashAt D y q k)+13 ≤ p+13*((D+1)*q) := record_bound kd ok.pos
  have apart : d+k*q+hashAt D y q k<recordBase p q k (hashAt D y q k) ∨
      recordBase p q k (hashAt D y q k)+13 ≤ d+k*q+hashAt D y q k := by
    have ord : d+(D+1)*q ≤ p ∨ p+13*((D+1)*q) ≤ d := rm.apart
    unfold recordBase at *
    omega
  have eu : u+h+1<radix P n := by have := rm.ranks; have := rm.dict; omega
  obtain ⟨w,store,fixed,idx,data,frame⟩ :=
    put_correct P X Y (dropTape tape v) c x d r u l mid h p q k _ _ R
      (keep.saved.base ok.base) (regs.move keep.saved) ((keep 46 (by decide)).trans ok.r46)
      ((keep 53 (by decide)).trans cur) c2 ((keep 61 (by decide)).trans tag)
      (dl.trans rm.dict) (pl.trans_lt rm.payload) (by omega) lm mh eu
      (fun i hi => (congrFun eq _).trans (read i hi)) fit apart
  have all := keep.trans fixed
  obtain ⟨v',hv',z,go,mz,sz,z61,z53⟩ := advance_correct P X Y (dropTape (dropTape tape v) 45)
    w (all.saved.base ok.base) (by omega) mem start ((all 53 (by decide)).trans cur)
    (regs.move all.saved).depth
  refine ⟨v+(45+v'),by omega,z,.seq run (.seq store go),all.saved.trans sz,z53,
    z61.trans (all 61 (by decide)),?_,?_⟩
  · unfold Written packetData fourWords at *
    rw [mz]
    exact ⟨idx,data⟩
  · intro i out
    rw [mz,frame i out.1 out.2,eq]

end XYSort.RAM.Endpt.Build
end

-- Solutions.EdgeTraversal
section
namespace XYSort.RAM.Endpt.Build
open WT MS Trie Finset
variable {n a q d lo r u l mid h p k j t D y i : ℕ} {P : Program} {A B : Fin n → ℕ}
    {x : Cell n} {s z : Data} {R : ℕ → ℕ}
def Front (lo r k : ℕ) := ∀ j t, (j,t) ∈ edge lo r → k ≤ t*2^j ∨ (t+1)*2^j ≤ k

def remaining (lo r k : ℕ) := (edge lo r).filter fun b => k ≤ b.2*2^b.1

theorem Front.next (front : Front lo r k) (lr : lo≤k) (kr : k≤r) :
    ∃ j t, (j,t) ∈ edge lo r ∧ k=t*2^j ∧ Front lo r (k+2^j) ∧
      (remaining lo r (k+2^j)).card < (remaining lo r k).card := by
  obtain ⟨j,t,mem,hk⟩ := edge_cover lr kr
  obtain ⟨left,right⟩ := mem_Ico.mp hk
  have start := le_antisymm ((front j t mem).resolve_right right.not_ge) left
  have last : k+2^j=(t+1)*2^j := by rw [start,Nat.succ_mul]
  refine ⟨j,t,mem,start,?_,?_⟩
  · intro w z mz
    rcases front w z mz with lw|uw
    · by_cases low : k+2^j ≤ z*2^w
      · exact .inl low
      have e := edge_unique mem mz (mem_Ico.mpr (show t*2^j ≤ z*2^w ∧ z*2^w < (t+1)*2^j
        by omega)) (left_mem w z)
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact .inr last.symm.le
    · exact .inr (by omega)
  · apply card_lt_card
    refine ⟨?_,?_⟩
    · intro b hb
      obtain ⟨bp,bs⟩ := mem_filter.mp hb
      exact mem_filter.mpr ⟨bp,le_trans (Nat.le_add_right _ _) bs⟩
    · intro back
      have := (mem_filter.mp (back (mem_filter.mpr ⟨mem,start.le⟩))).2
      change k+2^j ≤ t*2^j at this
      omega

theorem Written.move (done : Written s D y q k d r l mid h p R)
    (idx : z.mem (d+k*q+hashAt D y q k) = s.mem (d+k*q+hashAt D y q k))
    (slots : ∀ i, recordBase p q k (hashAt D y q k) ≤ i →
      i < recordBase p q k (hashAt D y q k)+13 → z.mem i=s.mem i) :
    Written z D y q k d r l mid h p R := by
  refine ⟨idx.trans done.1,?_⟩
  have data := done.2
  generalize recordBase p q k (hashAt D y q k) = ptr at slots data ⊢
  unfold packetData fourWords at data ⊢
  simp (disch := omega) only [slots]
  exact data

theorem Written.keep (done : Written s D y q k d r l mid h p R) (hq : 0<q)
    (kd : k≤D) (apart : d+(D+1)*q ≤ p ∨ p+13*((D+1)*q) ≤ d)
    (stay : ∀ i, (∀ b, k < b → b≤D → Outside D y q b d p i) → z.mem i=s.mem i) :
    Written z D y q k d r l mid h p R := by
  have key := hash_lt D y q k hq
  have large (b : ℕ) (kb : k < b) : k*q+hashAt D y q k < b*q := by
    have := Nat.mul_le_mul_right q (show k+1 ≤ b from kb)
    rw [Nat.succ_mul k] at this
    omega
  have small (b : ℕ) (bd : b ≤ D) : b*q+hashAt D y q b < (D+1)*q := by
    have := Nat.mul_le_mul_right q (show b+1 ≤ D+1 by omega)
    rw [Nat.succ_mul b] at this
    have := hash_lt D y q b hq
    omega
  have maxk := small k kd
  apply done.move
  · apply stay
    intro b kb bd
    have := large b kb
    have := small b bd
    unfold Outside recordBase
    omega
  · intro i lo hi
    apply stay
    intro b kb bd
    have := large b kb
    have := small b bd
    unfold Outside recordBase at *
    omega

def TailResult (s z : Data) (k D y q d lo r l mid h p : ℕ) (R : ℕ → ℕ) :=
  (∀ b, k ≤ b → Starts (edge lo r) b → Written z D y q b d r l mid h p R) ∧
  ∀ i, (∀ b, k ≤ b → Starts (edge lo r) b → Outside D y q b d p i) → z.mem i = s.mem i

theorem start_bounds (st : Starts (edge lo r) k) : lo ≤ k ∧ k ≤ r := by
  obtain ⟨j,t,mem,rfl⟩ := st
  have := (mem_Ico.mp (left_mem j t)).2
  have := edge_bounds mem
  omega

theorem TailResult.cons {w : Data} (hq : 0<q) (rd : r≤D)
    (apart : d+(D+1)*q ≤ p ∨ p+13*((D+1)*q) ≤ d)
    (old : (j,t) ∈ edge lo r) (start : k=t*2^j)
    (done : Written w D y q k d r l mid h p R)
    (frame : ∀ i, Outside D y q k d p i → w.mem i=s.mem i)
    (tail : TailResult w z (k+2^j) D y q d lo r l mid h p R) :
    TailResult s z k D y q d lo r l mid h p R := by
  have here : Starts (edge lo r) k := ⟨j,t,old,start.symm⟩
  have positive := Nat.two_pow_pos j
  constructor
  · intro b kb st
    rcases kb.eq_or_lt with rfl|lt
    · apply done.keep hq ((start_bounds here).2.trans rd) apart
      exact fun i hi => tail.2 i fun b kb st => hi b (by omega) ((start_bounds st).2.trans rd)
    · apply tail.1 b _ st
      obtain ⟨ht,ix,mem,rfl⟩ := st
      by_contra! fail
      have before : ix*2^ht < (t+1)*2^j := by rw [Nat.succ_mul,← start]; exact fail
      have same := edge_unique old mem (mem_Ico.mpr ⟨start.symm.trans_le lt.le,before⟩)
        (left_mem ht ix)
      cases same
      omega
  · intro i hi
    exact (tail.2 i fun b kb st => hi b (by omega) st).trans (frame i (hi k le_rfl here))

theorem edgeLoop_correct (P : Program) (X Y : Fin n → ℝ) (b : Bool)
    (hn : 120000000 ≤ n) (hf : 70 ≤ P.factor) (ha : a ≤ n^5)
    (rd : r ≤ modelBits n+3) (lm : l≤mid) (mh : mid≤h)
    (rm : Room P n a q d u h p) (fit : ∀ i ≤ h+1, R i < radix P n)
    (fuel : ℕ) (w : ℕ → Fin (radix P n)) (s : Data) (ok : WT.Ready s a q A B)
    (regs : Regs s x d r u l mid h p) (k : ℕ) (cur : s.reg 53=k) (lk : lo ≤ k)
    (front : Front lo r k) (count : (remaining lo r k).card ≤ fuel)
    (read : ∀ i ≤ h+1, s.mem (u+i)=R i) :
    let D := modelBits n+3
    let y := reprValues (sums A B) D b x
    s.reg 61=hashAt D y q r →
    ∃ v ≤ (218+9*height D)*fuel+2, ∃ z, Exec P X Y w (edgeLoop b) s v z ∧
      Saved s z ∧ TailResult s z k D y q d lo r l mid h p R := by
  intro D y tag
  induction fuel generalizing w s k with
  | zero =>
    have stop : r<k := by
      by_contra! kr
      obtain ⟨_,_,_,_,_,smaller⟩ := front.next lk kr
      omega
    exact ⟨2,by omega,s,.whileFalse (by rw [cur,regs.depth]; omega),fun _ _ => rfl,
      fun i hi st => False.elim (by have := start_bounds st; omega),fun _ _ => rfl⟩
  | succ fuel ih =>
    rcases lt_or_ge r k with stop|kr
    · exact ⟨2,by omega,s,.whileFalse (by rw [cur,regs.depth]; omega),fun _ _ => rfl,
        fun i hi st => False.elim (by have := start_bounds st; omega),fun _ _ => rfl⟩
    obtain ⟨j,t,mem,start,next,smaller⟩ := front.next lk kr
    obtain ⟨v,hv,c,run,stay,c53,c61,done,frame⟩ :=
      edgeBody_correct P X Y (dropTape w 1) s b hn hf ha ok regs cur mem start rd lm mh rm read fit tag
    have ready := stay.ready ok (fun i hi => frame i (rm.outside _ _ (Or.inl hi)))
    have keep (i : ℕ) (hi : i ≤ h+1) : c.mem (u+i)=R i :=
      (frame _ (rm.outside _ _ (Or.inr (by omega)))).trans (read i hi)
    obtain ⟨v',hv',z,loop,stay',tail⟩ :=
      ih (dropTape w (1+v+1)) c ready (regs.move stay) (k+2^j) c53 (lk.trans (Nat.le_add_right _ _))
        next (by omega) keep (c61.trans tag)
    have jh : j ≤ height D := (height_bound (edge_bounds mem).2).trans
      (Nat.clog_mono_right 2 (Nat.succ_le_succ rd))
    rw [Nat.mul_succ]
    refine ⟨1+v+1+v',by omega,z,.whileTrue (by rw [cur,regs.depth]; exact kr) run loop,
      stay.trans stay',tail.cons ok.pos rd rm.apart mem start done frame⟩

theorem edgeCmd_correct : EdgeSpec edgeCmd := by
  intro n P X Y tape s a q A B b x d lo r u l mid h p R hn hf ha ok regs cur lr rd lm mh rm read fit D y
  obtain ⟨v,hv,c,start,mem,stay,c53,c61⟩ :=
    edgeSetup_correct P X Y tape s b hn hf ha ok regs cur lr rd rm
  have fr : Front lo r lo := fun _ _ e => .inl (edge_bounds e).1
  have room : (remaining lo r lo).card ≤ 2*(height D+1) :=
    (card_filter_le _ _).trans ((edge_card lo r).trans
      (Nat.mul_le_mul_left 2 (Nat.succ_le_succ (Nat.clog_mono_right 2 (Nat.succ_le_succ rd)))))
  obtain ⟨u',hu,z,loop,keep,tail⟩ := edgeLoop_correct P X Y b hn hf ha rd lm mh rm fit
    (2*(height D+1)) (dropTape tape v) c (stay.ready ok (fun i _ => congrFun mem i))
      (regs.move stay) lo c53 le_rfl fr room (fun i hi => (congrFun mem _).trans (read i hi)) c61
  refine ⟨v+u',?_,z,.seq start loop,stay.trans keep,
    fun k st => tail.1 k (start_bounds st).1 st,
    fun i hi => (tail.2 i fun k _ st => hi k st).trans (congrFun mem i)⟩
  change u' ≤ (218+9*height D)*(2*(height D+1))+2 at hu
  nlinarith

end XYSort.RAM.Endpt.Build
end

-- Solutions.GridLoop
section
namespace XYSort.RAM.Endpt.Build
open WT MS Trie Finset
variable {n a q d p w u m i : ℕ} {s z : Data} {S : Finset (Cell n)}
  {e : ℕ → Cell n} {R : ℕ → ℕ} {A B : Fin n → ℕ} {b : Bool}
  {P : Program} {rank : Cell n → ℕ}
theorem gridLoop_safe (b : Bool) : ClockSafe (gridLoop b) := by
  change (true && ((twoEdges b).clockSafe && true))=true
  have h : ClockSafe (twoEdges b) :=
    Bool.and_eq_true_iff.mpr ⟨makeEdge_safe b false,makeEdge_safe b true⟩
  rw [show (twoEdges b).clockSafe=true from h]; rfl

theorem gridLoop_det (b : Bool) : ClockDeterministic (gridLoop b) := by
  change (true && (true && ((twoEdges b).clockDeterministic && true)))=true
  have h : ClockDeterministic (twoEdges b) :=
    Bool.and_eq_true_iff.mpr ⟨makeEdge_det b false,makeEdge_det b true⟩
  rw [show (twoEdges b).clockDeterministic=true from h]; rfl

theorem Config.aux_move (cfg : Config P A B S rank b a q d p w u m e R)
    (aux : Aux s A B a q d p w u m e R) (reg : Stays s z)
    (fr : Frame s z d (p+13*((modelBits n+3+1)*q)-d)) : Aux z A B a q d p w u m e R :=
  aux.move cfg.room.index.1 cfg.fw cfg.room.ranks.1 reg (fun j hj => fr j (Or.inl hj))

theorem Config.pair (cfg : Config P A B S rank b a q d p w u m e R)
    (prep : PrepareSpec prepareCmd) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
    (aux : Aux s A B a q d p w u m e R) (hi : i<m) (idx : s.reg 63=i) :
    let f := reprF A B b
    let D := modelBits n+3
    ∃ t ≤ 84000*(ell n)^2, ∃ z, Exec P X Y tape (twoEdges b) s t z ∧
      Stays s z ∧ z.reg 63=s.reg 63 ∧ Update s z S f rank D q d p ∧
      ∀ r, Anchor (f ∘ e) D i r → Stored z S f rank D q d p e i r := by
  intro f D
  obtain ⟨t,ht,y,ey,sy,ry,upd,mid⟩ := cfg.make prep edgeCmd_correct X Y tape aux hi idx false
  obtain ⟨v,hv,z,ez,sz,rz,upz,leaf⟩ := cfg.make prep edgeCmd_correct X Y (dropTape tape t)
    (cfg.aux_move aux sy upd.outside) hi (ry.trans idx) true
  refine ⟨t+v,by omega,z,.seq ey ez,sy.trans sz,rz.trans ry,upd.trans upz,?_⟩
  intro r an
  by_cases h : r=D
  · subst r; exact leaf
  apply upz.stored (clean_of_ready aux.ok cfg.fit b S) cfg.sorted hi an
  have eq : edgeDepth (f ∘ e) D i false = r := by
    rcases an with ⟨h₁,h₂⟩|he|⟨pos,lcp⟩
    · simp [edgeDepth,h₁,h₂]
    · contradiction
    · simp only [edgeDepth,Bool.false_eq_true,if_false,if_neg pos.ne']; exact lcp
  rw [←eq]; exact mid

def CompleteAt (s : Data) (S : Finset (Cell n)) (f rank : Cell n → ℕ)
    (D q d p : ℕ) (e : ℕ → Cell n) (i : ℕ) :=
  Unused s S f D q d ∧ ∀ j < i, ∀ r, Anchor (f ∘ e) D j r → Stored s S f rank D q d p e j r

set_option maxHeartbeats 1800000 in
theorem Config.loop (cfg : Config P A B S rank b a q d p w u m e R)
    (prep : PrepareSpec prepareCmd) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
    (aux : Aux s A B a q d p w u m e R) (pos : 0<m)
    (zero : ∀ j, d≤j → s.mem j=0) :
    let f := reprF A B b
    let D := modelBits n+3
    ∃ t ≤ (84000*(ell n)^2+3)*m+4, ∃ z, Exec P X Y tape (gridLoop b) s t z ∧
      (∀ j, j<2 ∨ j=9 ∨ 40≤j ∧ j≤50 ∨ 80≤j → z.reg j=s.reg j) ∧
      Frame s z d (p+13*((D+1)*q)-d) ∧ AtDict z d q D (S.image f) ∧ Payload z p q D S f rank := by
  intro f D
  have clean := clean_of_ready aux.ok cfg.fit b S
  have hf := cfg.hf
  have space := cfg.hm.trans_lt (radix_power_lt P n (a:=2) (by omega))
  let v := calculate P X Y tape s gridInit
  have reg (j : ℕ) (hj : j≠63 ∧ j≠69) : v.reg j=s.reg j := by
    simp only [v,gridInit,calculate,Prim.eval,Data.write,if_neg hj.1,if_neg hj.2]
  have first : v.reg 63=0 := by simp [v,gridInit,calculate,Prim.eval,Data.write]
  have last : v.reg 69=0+m-1 := by
    have h : (m+radix P n-1)%radix P n=m-1 := by
      rw [show m+radix P n-1=m-1+radix P n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    simp [v,gridInit,calculate,Prim.eval,Data.write,Op.eval,aux.r65,aux.ok.base.2.1,h]
  let I (i : ℕ) (y : Data) := Stays v y ∧ Frame s y d (p+13*((D+1)*q)-d) ∧
    Aux y A B a q d p w u m e R ∧ CompleteAt y S f rank D q d p e i
  have init : I 0 v := by
    refine ⟨fun _ _ => rfl,fun _ _ => rfl,?_,fun k _ c _ _ => zero _ (by omega),
      fun _ hj => (Nat.not_lt_zero _ hj).elim⟩
    exact ⟨aux.ok.move (fun _ _ => rfl) (fun j hj => reg j (by omega)),aux.arr,aux.ranks,
      aux.r54,aux.r56,aux.r60,aux.r64,aux.r65⟩
  have body (i : ℕ) (hi : i<m) (y : Data) (tape' : ℕ → Fin (radix P n))
      (idx : y.reg 63=0+i) (stop : y.reg 69=0+m-1) (one : y.reg 1=1) (inv : I i y) :
      ∃ t z, Exec P X Y tape' (twoEdges b) y t z ∧ 0≤t ∧ t≤84000*(ell n)^2 ∧
        z.reg 63=0+i ∧ z.reg 69=0+m-1 ∧ z.reg 1=1 ∧
        I (i+1) (z.write (radix P n) 63 (0+i+1)) := by
    obtain ⟨sy,fy,ay,fresh,older⟩ := inv
    obtain ⟨t,ht,z,ez,sz,rz,up,here⟩ := cfg.pair prep X Y tape' ay hi (idx.trans (zero_add i))
    have stays : Stays y (z.write (radix P n) 63 (0+i+1)) := by
      intro j hj; simp only [Data.write,if_neg (show j≠63 by omega)]; exact sz j hj
    refine ⟨t,z,ez,by omega,ht,rz.trans idx,(sz 69 (by decide)).trans stop,
      (sz 1 (by decide)).trans one,sy.trans stays,fun j hj => (up.outside j hj).trans (fy j hj),
      cfg.aux_move ay stays up.outside,up.zero fresh,?_⟩
    intro j hj r an
    by_cases he : j=i
    · subst j; exact here r an
    · exact up.stored clean cfg.sorted (by omega) an (older j (by omega) r an)
  obtain ⟨t,z,ez,_,cost,_,_,_,stable,frame,_,fresh,full⟩ :=
    exec_range_bounds (cur:=63) (last:=69) (one:=1) (base:=0) (m:=m) P X Y (dropTape tape 2)
      v (twoEdges b) I (fun _ => 0) (fun _ => 84000*(ell n)^2) (by decide) (by decide)
      (by omega) (by omega) first last aux.ok.base.2.1 init body
  rw [rangeCost_const] at cost
  refine ⟨2+t,by omega,z,.seq (straight_exec P X Y gridInit tape s) ez,?_,frame,finish_tables clean cfg.sorted fresh full⟩
  intro j hj; exact (stable j (by omega)).trans (reg j (by omega))

end XYSort.RAM.Endpt.Build
end

-- Solutions.Threshold
section
namespace XYSort.RAM.WT.Freq
open MS Finset
variable {n t g c T W a b : ℕ} {s z : Data}
abbrev Keys := ℕ → ℕ × ℕ

def count (f : Keys) (t g c : ℕ) :=
  ∑ i ∈ range t, if f i = (g,c) then 1 else 0

def selected (f : Keys) (t g T W : ℕ) :=
  (range (W-1)).filter fun j => T ≤ count f t g (j+1)

def Packed (s : Data) (base : ℕ) (H : Finset ℕ) :=
  ∃ xs : List ℕ, xs.Nodup ∧ xs.toFinset = H ∧ s.mem base = xs.length ∧ Count.At s (base+1) xs

def Bank (s : Data) (a b n W T : ℕ) (f : Keys) (t : ℕ) :=
  (∀ g < n, ∀ c < W, s.mem (a+g*W+c)=count f t g c) ∧
  ∀ g < n, Packed s (b+g*W) (selected f t g T W)

theorem count_succ (f : Keys) (t g c : ℕ) :
    count f (t+1) g c = count f t g c + if f t = (g,c) then 1 else 0 :=
  sum_range_succ _ _

theorem count_le (f : Keys) (t g c : ℕ) : count f t g c ≤ t := by
  induction t with
  | zero => simp [count]
  | succ t ih => rw [count_succ]; split <;> omega

theorem mem_selected (f : Keys) (t g T W j : ℕ) :
    j ∈ selected f t g T W ↔ j+1<W ∧ T ≤ count f t g (j+1) := by
  simp only [selected,mem_filter,mem_range]
  omega

theorem selected_le (f : Keys) (t g T W : ℕ) : (selected f t g T W).card ≤ W-1 :=
  (card_filter_le _ _).trans_eq (card_range _)

theorem selected_else {f : Keys} (other : (f t).1 ≠ g) :
    selected f (t+1) g T W = selected f t g T W := by
  ext j
  rw [mem_selected,mem_selected,count_succ,if_neg (fun e => other (congrArg Prod.fst e)),add_zero]

theorem selected_same {f : Keys} (key : f t = (g,c)) (no : c=0 ∨ count f t g c + 1 ≠ T) :
    selected f (t+1) g T W = selected f t g T W := by
  ext j
  rw [mem_selected,mem_selected,count_succ,key]
  simp only [Prod.mk.injEq,true_and]
  by_cases h : c=j+1
  · subst c; simp only [if_true]; omega
  · simp [h]

theorem selected_add {f : Keys} (key : f t=(g,c)) (hc : c<W) (pos : 0<c)
    (hit : count f t g c+1=T) :
    c-1 ∉ selected f t g T W ∧ selected f (t+1) g T W = insert (c-1) (selected f t g T W) := by
  constructor
  · rw [mem_selected,Nat.sub_add_cancel pos]; omega
  ext j
  rw [mem_selected,mem_insert,mem_selected,count_succ,key]
  simp only [Prod.mk.injEq,true_and]
  by_cases h : c=j+1
  · subst c; simp only [if_true]; omega
  · simp only [h,if_false,add_zero]; omega

theorem Packed.size {H : Finset ℕ} (p : Packed s b H) : s.mem b=H.card := by
  obtain ⟨xs,nd,rfl,l,_⟩ := p
  rw [l,List.toFinset_card_of_nodup nd]

theorem Packed.move {H : Finset ℕ} (p : Packed s b H)
    (m : ∀ i ≤ H.card, z.mem (b+i)=s.mem (b+i)) : Packed z b H := by
  obtain ⟨xs,nd,rfl,l,u⟩ := p
  rw [List.toFinset_card_of_nodup nd] at m
  refine ⟨xs,nd,rfl,(m 0 (by omega)).trans l,fun i hi => ?_⟩
  rw [Nat.add_assoc,m _ (by omega),←Nat.add_assoc,u i hi]

theorem Packed.push {H : Finset ℕ} {j : ℕ} (p : Packed s b H) (hj : j ∉ H)
    (l : z.mem b=s.mem b+1) (v : z.mem (b+1+s.mem b)=j)
    (pre : ∀ i<s.mem b, z.mem (b+1+i)=s.mem (b+1+i)) :
    Packed z b (insert j H) := by
  obtain ⟨xs,nd,rfl,e,u⟩ := p
  rw [e] at l v pre
  simp only [List.mem_toFinset] at hj
  refine ⟨xs++[j],?_,by ext x; simp,by simp [l],?_⟩
  · exact List.nodup_append.mpr ⟨nd,by simp,by intro a ha h hh eq; apply hj; rw [← List.mem_singleton.mp hh,← eq]; exact ha⟩
  intro i hi
  simp only [List.length_append,List.length_singleton] at hi
  by_cases lt : i<xs.length
  · rw [pre _ lt,u _ lt,List.getElem_append_left lt]
  · have : i=xs.length := by omega
    subst i
    simp [v]

theorem init (f : Keys) (pos : 0<T)
    (empty : ∀ i, a ≤ i → s.mem i=0) (sep : a≤b) : Bank s a b n W T f 0 := by
  constructor
  · intro g hg c hc
    rw [empty _ (by omega)]; simp [count]
  · intro g hg
    refine ⟨[],by simp,?_,empty _ (by omega),fun i hi => False.elim (by simp at hi)⟩
    simp [selected,count,Nat.not_le.mpr pos]

end XYSort.RAM.WT.Freq
end

-- Solutions.ThresholdStep
section
namespace XYSort.RAM.WT.Freq
open MS
variable {n a b W T t g c : ℕ} {s z : Data} {f : Keys}
private theorem span (hg : g<n) : g*W+W ≤ n*W := by
  rw [←Nat.succ_mul]
  exact Nat.mul_le_mul_right _ hg

variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
private theorem inc_run (base : Base n s) (hg : g<n) (hc : c<W) (size : a+n*W<radix P n)
    (fit : s.mem (a+g*W+c)+1 < radix P n) (r3 : s.reg 3=g) (r4 : s.reg 4=c)
    (r22 : s.reg 22=a) (r24 : s.reg 24=W) :
    ∃ z, Exec P X Y tape (straight incOps) s 6 z ∧ Stable s z 7 ∧
      z.reg 4=c ∧ z.reg 5=g*W ∧ z.reg 7=s.mem (a+g*W+c)+1 ∧
      ∀ j, z.mem j=if j=a+g*W+c then s.mem j+1 else s.mem j := by
  have lim := span (W:=W) hg
  have h5 : g*W < radix P n := by omega
  have h6 : a+g*W < radix P n := by omega
  have h7 : a+g*W+c < radix P n := by omega
  have h8 : s.mem (a+g*W+c) < radix P n := by omega
  refine ⟨_,straight_exec P X Y incOps tape s,?_,r4,?_,?_,?_⟩
  · intro j hj
    simp only [incOps,calculate,Prim.eval,Data.store,Data.write,
      show j≠5 by omega,show j≠6 by omega,show j≠7 by omega,if_false]
  all_goals
    simp (config := {decide := true}) only [incOps,calculate,Prim.eval,Data.store,Data.write,Op.eval,
      if_true,if_false,r3,r4,r22,r24,base.2.1,Nat.mod_eq_of_lt h5,Nat.mod_eq_of_lt h6,
      Nat.mod_eq_of_lt h7,Nat.mod_eq_of_lt h8,Nat.mod_eq_of_lt fit]
  intro j
  split <;> simp_all only

private theorem push_run (base : Base n s) (hg : g<n) (hc : c<W) (hp : 0<c)
    (size : b+n*W<radix P n) (fit : s.mem (b+g*W)+1 < W)
    (r4 : s.reg 4=c) (r5 : s.reg 5=g*W) (r23 : s.reg 23=b) :
    ∃ z, Exec P X Y tape (straight pushOps) s 7 z ∧ Stable s z 13 ∧
      ∀ j, z.mem j=if j=b+g*W+1+s.mem (b+g*W) then c-1 else
        if j=b+g*W then s.mem j+1 else s.mem j := by
  have lim := span (W:=W) hg
  have h1 : b+g*W < radix P n := by omega
  have h2 : s.mem (b+g*W) < radix P n := by omega
  have h3 : s.mem (b+g*W)+1 < radix P n := by omega
  have h4 : b+g*W+1+s.mem (b+g*W) < radix P n := by omega
  have h5 : (c+radix P n-1)%radix P n=c-1 := by
    rw [show c+radix P n-1=c-1+radix P n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  refine ⟨_,straight_exec P X Y pushOps tape s,?_,?_⟩
  · intro j hj
    simp only [pushOps,calculate,Prim.eval,Data.store,Data.write,show j≠10 by omega,
      show j≠11 by omega,show j≠12 by omega,show j≠13 by omega,if_false]
  intro j
  simp (config := {decide := true}) only [pushOps,calculate,Prim.eval,Data.store,Data.write,Op.eval,
    if_true,if_false,r4,r5,r23,base.2.1,Nat.mod_eq_of_lt h1,Nat.mod_eq_of_lt h2,
    Nat.mod_eq_of_lt h3,Nat.mod_eq_of_lt h4,h5,
    show b+g*W+(s.mem (b+g*W)+1)=b+g*W+1+s.mem (b+g*W) by omega]
  split_ifs <;> first | rfl | omega | (congr 1; congr 1; omega)

private theorem push_no (base : Base n s) (r4 : s.reg 4=c) (r7 : s.reg 7=t)
    (r25 : s.reg 25=T) (miss : c=0 ∨ t≠T) : ∃ u ≤ 6, Exec P X Y tape pushIf s u s := by
  by_cases h : s.reg 1 ≤ s.reg 4
  · have : t≠T := by have := base.2.1; omega
    by_cases h' : s.reg 7 ≤ s.reg 25
    · exact ⟨_,by decide,.ifTrue h (.ifTrue h' (.ifFalse (by omega) .skip))⟩
    · exact ⟨_,by decide,.ifTrue h (.ifFalse h' .skip)⟩
  · exact ⟨_,by decide,.ifFalse h .skip⟩

private theorem lower {j : ℕ} (h : j<g) : j*W+W ≤ g*W := span h

set_option maxHeartbeats 1000000 in
theorem step_correct (base : Base n s) (hg : g<n) (hc : c<W)
    (order : a+n*W ≤ b) (size : b+n*W<radix P n) (time : t+1 < radix P n)
    (r3 : s.reg 3=g) (r4 : s.reg 4=c) (r22 : s.reg 22=a) (r23 : s.reg 23=b)
    (r24 : s.reg 24=W) (r25 : s.reg 25=T) (key : f t=(g,c))
    (old : Bank s a b n W T f t) :
    ∃ u ≤ 24, ∃ z, Exec P X Y tape step s u z ∧ Stable s z 13 ∧
      Frame s z a (b+n*W-a) ∧ Bank z a b n W T f (t+1) := by
  have lim := span (W:=W) hg
  have cur := old.1 _ hg _ hc
  have val := count_le f t g c
  obtain ⟨y,ey,sy,cy,oy,vy,my⟩ := inc_run P X Y tape base hg hc (by omega) (by omega) r3 r4 r22 r24
  rw [cur] at vy
  have counts (j : ℕ) (hj : j<n) (i : ℕ) (hi : i<W) :
      y.mem (a+j*W+i) = count f (t+1) j i := by
    rw [my,old.1 _ hj _ hi,count_succ,key]
    by_cases eq : (g,c)=(j,i)
    · cases eq; simp
    · rw [if_neg eq,if_neg,add_zero]
      rcases lt_trichotomy g j with e|e|e
      · have := lower (W:=W) e; omega
      · subst j; have : c≠i := fun h => eq (by rw [h]); omega
      · have := lower (W:=W) e; omega
  have words (j : ℕ) (hj : j<n) : Packed y (b+j*W) (selected f t j T W) := by
    apply (old.2 j hj).move
    intro i hi
    rw [my,if_neg (by omega)]
  have frame : Frame s y a (b+n*W-a) := by
    intro j hj; rw [my,if_neg (by omega)]
  have by' := Base.stays base sy
  have ty := (sy 25 (by decide)).trans r25
  by_cases hit : c=0 ∨ count f t g c+1 ≠ T
  · obtain ⟨u,hu,eu⟩ := push_no P X Y (dropTape tape 6) by' cy vy ty hit
    refine ⟨6+u,by omega,y,.seq ey eu,fun i hi => sy i (by omega),frame,counts,?_⟩
    intro j hj
    by_cases h : g=j
    · subst j; rw [selected_same key hit]; exact words g hg
    · rw [selected_else (by rw [key]; exact h)]; exact words j hj
  push Not at hit
  have pos : 0<c := by omega
  obtain ⟨fresh,add⟩ := selected_add key hc pos hit.2
  have len : y.mem (b+g*W)+1<W := by
    rw [(words g hg).size]
    have h := selected_le f (t+1) g T W
    rw [add,Finset.card_insert_of_notMem fresh] at h
    omega
  let w := dropTape tape 6
  obtain ⟨z,ez,sz,mz⟩ := push_run P X Y (dropTape (dropTape (dropTape w 1) 1) 1)
    by' hg hc pos size len cy oy ((sy 23 (by decide)).trans r23)
  have e : Exec P X Y w pushIf y (1+(1+(1+7))) z :=
    .ifTrue (by rw [by'.2.1,cy]; exact pos)
      (.ifTrue (by omega) (.ifTrue (by omega) ez))
  have same (j : ℕ) (hj : j < b+g*W ∨ b+g*W+W ≤ j) : z.mem j=y.mem j := by
    rw [mz,if_neg (by omega),if_neg (by omega)]
  refine ⟨_,by decide,z,.seq ey e,fun i hi => (sz i hi).trans (sy i (by omega)),?_,?_,?_⟩
  · intro j hj; rw [same _ (by omega),frame _ hj]
  · intro j hj i hi
    have := span (W:=W) hj
    rw [same _ (by omega),counts j hj i hi]
  intro j hj
  by_cases h : g=j
  · subst j
    rw [add]
    apply (words g hg).push fresh
    · rw [mz,if_neg (by omega),if_pos rfl]
    · rw [mz,if_pos rfl]
    · intro i hi; rw [mz,if_neg (by omega),if_neg (by omega)]
  · rw [selected_else (by rw [key]; exact h)]
    apply (words j hj).move
    intro i hi
    have := selected_le f t j T W
    apply same
    rcases lt_or_gt_of_ne h with eq|eq
    · have := lower (W:=W) eq; omega
    · have := lower (W:=W) eq; omega

end XYSort.RAM.WT.Freq
end

-- Solutions.ThresholdScan
section
namespace XYSort.RAM.WT.Freq
open MS
variable {n a b W T m i l r h : ℕ} {s z : Data} {f : Keys}
def Feed (s : Data) (col : Bool) (n m W l r h U : ℕ) (f : Keys) :=
  ∀ i<m, (f i).1<n ∧ (f i).2<W ∧ s.mem (r+i)=(f i).2 ∧ s.mem (l+i/h)<U ∧
    (if col then s.mem (l+i/h)%n else s.mem (l+i/h)/n)=(f i).1

variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
private theorem load_run (col : Bool) (base : Base n s)
    (fit : m+1<radix P n) (fl : l+m<radix P n) (fr : r+m<radix P n)
    (fn : n<radix P n) (fw : W<radix P n)
    (feed : Feed s col n m W l r h (radix P n) f) (hi : i<m)
    (r20 : s.reg 20=1+i) (r26 : s.reg 26=l) (r27 : s.reg 27=r) (r28 : s.reg 28=h) :
    ∃ z, Exec P X Y tape (straight (inputs col)) s 7 z ∧ Stable s z 4 ∧ z.mem=s.mem ∧
      z.reg 3=(f i).1 ∧ z.reg 4=(f i).2 := by
  obtain ⟨hg,hc,cr,fl',gr⟩ := feed i hi
  have sub : (1+i+radix P n-1)%radix P n = i := by
    rw [show 1+i+radix P n-1=i+radix P n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  have h1 := Nat.div_le_self i h
  have h2 : i/h<radix P n := by omega
  have h3 : l+i/h<radix P n := by omega
  have h4 : r+i<radix P n := by omega
  have h5 := hc.trans fw
  have h6 := hg.trans fn
  refine ⟨_,straight_exec P X Y (inputs col) tape s,?_,rfl,?_⟩
  · intro j hj
    simp only [inputs,calculate,Prim.eval,Data.write,show j≠2 by omega,
      show j≠3 by omega,show j≠4 by omega,if_false]
  cases col <;> simp only [Bool.false_eq_true,if_false,if_true] at gr <;>
    simp (config := {decide := true}) only [inputs,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,r20,r26,r27,r28,base.1,base.2.1,sub,Nat.mod_eq_of_lt h2,
      Nat.mod_eq_of_lt h3,Nat.mod_eq_of_lt h4,Nat.mod_eq_of_lt fl',cr,gr,
      Nat.mod_eq_of_lt h5,Nat.mod_eq_of_lt h6,and_self]

set_option maxHeartbeats 1100000 in
theorem scan_correct (col : Bool) (base : Base n s)
    (fit : m+1<radix P n) (fl : l+m≤a) (fr : r+m≤a) (fn : n<radix P n) (fw : W<radix P n)
    (order : a+n*W≤b) (size : b+n*W<radix P n)
    (feed : Feed s col n m W l r h (radix P n) f) (fresh : ∀ j, a≤j → s.mem j=0)
    (pos : 0<T) (r22 : s.reg 22=a) (r23 : s.reg 23=b) (r24 : s.reg 24=W)
    (r25 : s.reg 25=T) (r26 : s.reg 26=l) (r27 : s.reg 27=r) (r28 : s.reg 28=h)
    (r29 : s.reg 29=m) :
    ∃ u ≤ 34*m+3, ∃ z, Exec P X Y tape (scan col) s u z ∧ Stable s z 21 ∧
      Frame s z a (b+n*W-a) ∧ ∀ g<n, Packed z (b+g*W) (selected f m g T W) := by
  let I (i : ℕ) (y : Data) :=
    Stable s y 21 ∧ Frame s y a (b+n*W-a) ∧ Bank y a b n W T f i
  let v := s.write (radix P n) 20 1
  have iv : I 0 v := by
    refine ⟨?_,fun _ _ => rfl,init f pos (s:=v) fresh (by omega)⟩
    intro j hj; simp only [v,Data.write,if_neg (show j≠20 by omega)]
  have body (i : ℕ) (hi : i<m) (y : Data) (w : ℕ → Fin (radix P n))
      (idx : y.reg 20=1+i) (last : y.reg 29=1+m-1) (one : y.reg 1=1) (inv : I i y) :
      ∃ u z, Exec P X Y w (.seq (straight (inputs col)) step) y u z ∧
      0≤u ∧ u≤31 ∧ z.reg 20=1+i ∧ z.reg 29=1+m-1 ∧ z.reg 1=1 ∧
      I (i+1) (z.write (radix P n) 20 (1+i+1)) := by
    obtain ⟨sy,my,bank⟩ := inv
    have feed' : Feed y col n m W l r h (radix P n) f := by
      intro j hj
      have := Nat.div_le_self j h
      rw [my _ (Or.inl (by omega)),my _ (Or.inl (by omega))]
      exact feed j hj
    have by' := Base.stays base sy
    obtain ⟨d,ed,sd,md,g,c⟩ := load_run P X Y w col by' fit (by omega) (by omega) fn fw
      feed' hi idx ((sy 26 (by decide)).trans r26) ((sy 27 (by decide)).trans r27)
      ((sy 28 (by decide)).trans r28)
    have moved : Bank d a b n W T f i := by
      refine ⟨fun j hj k hk => ?_,fun j hj => (bank.2 j hj).move (fun _ _ => congrFun md _)⟩
      rw [md,bank.1 _ hj _ hk]
    have read := feed i hi
    have reg (j : ℕ) (hj : 21<j) := (sd j (by omega)).trans (sy j (by omega))
    obtain ⟨u,hu,z,ez,sz,mz,new⟩ := step_correct P X Y (dropTape w 7) (Base.stays by' sd)
      read.1 read.2.1 order size (by omega) g c ((reg 22 (by decide)).trans r22)
      ((reg 23 (by decide)).trans r23) ((reg 24 (by decide)).trans r24)
      ((reg 25 (by decide)).trans r25) (Prod.eta (f i)).symm moved
    have fix (j : ℕ) (hj : j=1 ∨ 13<j) := (sz j (by omega)).trans (sd j (by omega))
    refine ⟨7+u,z,.seq ed ez,by omega,by omega,(fix 20 (by decide)).trans idx,
      (fix 29 (by decide)).trans last,(fix 1 (by decide)).trans one,?_,?_,?_⟩
    · intro j hj
      simp only [Data.write,if_neg (show j≠20 by omega)]
      exact (sz j (by omega)).trans ((sd j (by omega)).trans (sy j hj))
    · intro j hj; exact (mz j hj).trans ((congrFun md _).trans (my j hj))
    · exact new
  obtain ⟨t,z,ez,_,cost,_,_,_,stable,frame,_,output⟩ :=
    exec_range_bounds (cur:=20) (last:=29) (one:=1) (base:=1) (m:=m) P X Y (dropTape tape 1)
      v (.seq (straight (inputs col)) step) I (fun _ => 0) (fun _ => 31)
      (by decide) (by decide) (by omega) (by omega) (Nat.mod_eq_of_lt (by omega))
      (show s.reg 29=1+m-1 by omega) base.2.1 iv body
  rw [rangeCost_const] at cost
  exact ⟨1+t,by omega,z,.seq (.prim (.const 20 1)) ez,stable,frame,output⟩

end XYSort.RAM.WT.Freq
end

-- Solutions.IndexScale
section
namespace XYSort.RAM.WT
open Finset
def decodeScales (w : List ℕ) := (w.filter (fun i => decide (0 < i))).map (· - 1)

def clipScale (d u : ℕ) := if u≤d then u else 0

def threeCodes (d u : ℕ) := [clipScale d u,clipScale d (u-1),clipScale d (u-2)]

def scaleCodes (d x y : ℕ) : List ℕ :=
  let D := d+3
  let s := thirdShift D
  threeCodes d (D-max (lcp D x y) (lcp D (x+s) (y+s)))

theorem decodeScales_append (u v : List ℕ) :
    decodeScales (u++v)=decodeScales u++decodeScales v := by simp [decodeScales]

private theorem code_pos (d u : ℕ) : 0<clipScale d u → clipScale d u=u := by
  unfold clipScale; split <;> omega

private theorem three_nodup (d u : ℕ) : (decodeScales (threeCodes d u)).Nodup := by
  have nodup {a b c : ℕ} (h1 : 0<a → a=u) (h2 : 0<b → b=u-1) (h3 : 0<c → c=u-2) :
      (decodeScales [a,b,c]).Nodup := by
    simp only [decodeScales,List.filter_cons,decide_eq_true_eq]
    split_ifs <;> simp <;> omega
  exact nodup (code_pos d _) (code_pos d _) (code_pos d _)

private theorem three_mem (d u k : ℕ) :
    k∈decodeScales (threeCodes d u) ↔ (k=u-1 ∨ k=u-2 ∨ k=u-3) ∧ k<d ∧ k<u := by
  simp only [decodeScales,threeCodes,List.mem_map,List.mem_filter,List.mem_cons,
    List.not_mem_nil,or_false,decide_eq_true_eq]
  constructor
  · rintro ⟨z,⟨h,hp⟩,rfl⟩
    rcases h with rfl | rfl | rfl <;> unfold clipScale at * <;> split_ifs at * <;> omega
  · rintro ⟨h,hd,hu⟩
    refine ⟨k+1,⟨?_,by omega⟩,by omega⟩
    unfold clipScale
    split_ifs <;> omega

theorem scaleCodes_perm (d x y : ℕ) :
    (decodeScales (scaleCodes d x y)).Perm (scaleCandidates d x y).toList := by
  apply (List.perm_ext_iff_of_nodup (three_nodup _ _) (Finset.nodup_toList _)).mpr
  intro k
  simp only [scaleCandidates,mem_toList,mem_filter,mem_insert,mem_singleton,three_mem]

theorem scaleCodes_bound (d x y : ℕ) (c : ℕ) (hc : c ∈ scaleCodes d x y) : c ≤ d := by
  simp only [scaleCodes,threeCodes,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl <;> unfold clipScale <;> split <;> omega

namespace ScalePair
variable {n : ℕ} (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
private theorem max_correct (s : Data) (x y : ℕ)
    (fit : x<radix P n) (base : MS.Base n s) (rx : s.reg 63=x) (ry : s.reg 2=y) :
    ∃ z, Exec P X Y tape maxCmd s 2 z ∧ z.mem=s.mem ∧ MS.Stable s z 2 ∧ z.reg 2=max x y := by
  by_cases h : s.reg 2 ≤ s.reg 63
  · refine ⟨_,.ifTrue h (.prim (.bin 2 .add 63 9)),rfl,?_,?_⟩
    · intro j hj; exact if_neg (by omega)
    · change (s.reg 63+s.reg 9)%radix P n=_
      rw [rx,base.2.2,Nat.add_zero,Nat.mod_eq_of_lt fit]; omega
  · exact ⟨s,.ifFalse h .skip,rfl,fun _ _ => rfl,by omega⟩

private theorem diff_correct (s : Data) (d t : ℕ) (fit : d+3<radix P n)
    (ht : t≤d+3) (base : MS.Base n s) (rd : s.reg 47=d+3) (rt : s.reg 2=t) :
    let u := d+3-t
    ∃ z, Exec P X Y tape (straight differences) s 6 z ∧ z.mem=s.mem ∧ MS.Stable s z 5 ∧
      z.reg 5=d ∧ z.reg 2=u ∧ z.reg 3=(u+radix P n-1)%radix P n ∧
      z.reg 4=(u+radix P n-2)%radix P n := by
  intro u
  refine ⟨_,straight_exec P X Y differences tape s,rfl,?_,?_⟩
  · intro j hj
    simp only [differences,calculate,Prim.eval,Data.write,show j≠5 by omega,show j≠2 by omega,
      show j≠3 by omega,show j≠4 by omega,if_false]
  have e1 : d+3+radix P n-3=d+radix P n := by omega
  have e2 : d+3+radix P n-t=u+radix P n := by unfold u; omega
  have fd : d<radix P n := by omega
  have fu : u<radix P n := by unfold u; omega
  simp (config := {decide := true}) only [differences,calculate,Prim.eval,Data.write,Op.eval,
    if_true,if_false,rd,rt,base.2.1,Nat.mod_eq_of_lt (show 3<radix P n by omega),
    Nat.mod_eq_of_lt (show 2<radix P n by omega),e1,e2,Nat.add_mod_right,
    Nat.mod_eq_of_lt fd,Nat.mod_eq_of_lt fu,and_self]

private theorem cut_correct (s : Data) (d j u : ℕ) (rd : s.reg 5=d) (rj : s.reg j=u) :
    ∃ t ≤ 3, ∃ z, Exec P X Y tape (cut j) s t z ∧ z.mem=s.mem ∧
      (∀ i, i≠j → z.reg i=s.reg i) ∧ z.reg j=clipScale d u := by
  by_cases h : s.reg j ≤ s.reg 5
  · exact ⟨1,by decide,s,.ifTrue h .skip,rfl,fun _ _ => rfl,by rw [clipScale,if_pos (by omega),rj]⟩
  · refine ⟨3,by decide,_,.ifFalse h (.prim (.const j 0)),rfl,fun i hi => if_neg hi,?_⟩
    simp [Prim.eval,Data.write,clipScale,show ¬u≤d by omega]

private theorem clip_sub {u d b R : ℕ} (fit : d+3<R) (hu : u≤d+3) (hb : b≤2) :
    clipScale d ((u+R-b)%R)=clipScale d (u-b) := by
  by_cases h : b≤u
  · rw [show u+R-b=u-b+R by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_of_lt (by omega),show u-b=0 by omega,clipScale,clipScale,
      if_neg (by omega),if_pos (by omega)]

private theorem choose_correct (s : Data) (d x y : ℕ)
    (fit : d+3<radix P n) (hx : x≤d+3) (hy : y≤d+3)
    (base : MS.Base n s) (rd : s.reg 47=d+3) (rx : s.reg 63=x) (ry : s.reg 2=y) :
    ∃ t ≤ 17, ∃ z, Exec P X Y tape chooseCmd s t z ∧ z.mem=s.mem ∧ MS.Stable s z 5 ∧
      [z.reg 2,z.reg 3,z.reg 4] = threeCodes d (d+3-max x y) := by
  obtain ⟨v,ev,mv,sv,v2⟩ := max_correct P X Y tape s x y (by omega) base rx ry
  obtain ⟨e,ee,me,se,e5,e2,e3,e4⟩ := diff_correct P X Y (dropTape tape 2) v d (max x y)
    fit (by omega) (Base.stays base sv) ((sv 47 (by decide)).trans rd) v2
  let w := dropTape (dropTape tape 2) 6
  obtain ⟨i,hi,o,eo,mo,so,o2⟩ := cut_correct P X Y w e d 2 _ e5 e2
  obtain ⟨j,hj,p,ep,mp,sp,p3⟩ := cut_correct P X Y (dropTape w i) o d 3 _
    ((so 5 (by decide)).trans e5) ((so 3 (by decide)).trans e3)
  obtain ⟨k,hk,z,ez,mz,sz,z4⟩ := cut_correct P X Y (dropTape (dropTape w i) j) p d 4 _
    ((sp 5 (by decide)).trans ((so 5 (by decide)).trans e5))
    ((sp 4 (by decide)).trans ((so 4 (by decide)).trans e4))
  refine ⟨2+(6+(i+(j+k))),by omega,z,.seq ev (.seq ee (.seq eo (.seq ep ez))),
    mz.trans (mp.trans (mo.trans (me.trans mv))),?_,?_⟩
  · intro l hl
    rw [sz _ (by omega),sp _ (by omega),so _ (by omega),se _ hl,sv _ (by omega)]
  · rw [sz 2 (by decide),sp 2 (by decide),o2,sz 3 (by decide),p3,z4,
      clip_sub fit (by omega) (by decide),clip_sub fit (by omega) (by decide)]
    rfl

end ScalePair
theorem Ready.scale_query {n a q : ℕ} {A B : Fin n → ℕ} {s : Data}
    (ok : Ready s a q A B) (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
    (hn : 120000000 ≤ n) (hf : 70 ≤ P.factor) (ha : a ≤ n^5)
    (hd : modelBits n+3 ≤ n^2) (fit : ∀ p, sums A B p < 2^modelBits n)
    (p p' : Cell n) (r51 : s.reg 51=p.1.val) (r52 : s.reg 52=p.2.val)
    (r61 : s.reg 61=p'.1.val) (r62 : s.reg 62=p'.2.val) :
    ∃ t ≤ 2100*ell n, ∃ z, Exec P X Y tape scaleCmd s t z ∧ z.mem=s.mem ∧
      (∀ j, j<2 ∨ j=9 ∨ 40≤j ∧ j≠53 ∧ j≠63 → z.reg j=s.reg j) ∧
      [z.reg 2,z.reg 3,z.reg 4]=scaleCodes (modelBits n) (sums A B p) (sums A B p') := by
  obtain ⟨u,hu,c,ec,mc,sc,c2⟩ := ok.lcp_query P X Y tape hn hf ha hd fit false p p' r51 r52 r61 r62
  let D := modelBits n+3
  let x := lcp D (sums A B p) (sums A B p')
  have hx : x≤D := lcp_le _ _ _
  have cap : D < radix P n := hd.trans_lt (radix_power_lt P n (by omega))
  let v := c.write (radix P n) 63 (c.reg 2+c.reg 9)
  have ev : Exec P X Y (dropTape tape u) (.bin 63 .add 2 9) c 1 v := .prim _
  have sv (j : ℕ) (hj : j<2 ∨ j=9 ∨ 40≤j ∧ j≠53 ∧ j≠63) : v.reg j=s.reg j :=
    (show v.reg j=c.reg j from if_neg (by omega)).trans (sc _ (by omega))
  have v63 : v.reg 63=x := by
    change (c.reg 2+c.reg 9)%radix P n=x
    rw [sc 9 (by decide),ok.base.2.2,Nat.add_zero,c2]
    exact Nat.mod_eq_of_lt (hx.trans_lt cap)
  have ready : Ready v a q A B := ok.move (fun i _ => congrFun mc i) (fun j hj => sv j (by omega))
  let w := dropTape (dropTape tape u) 1
  obtain ⟨i,hi,e,ee,me,se,e2⟩ := ready.lcp_query P X Y w hn hf ha hd fit true p p'
    ((sv 51 (by decide)).trans r51) ((sv 52 (by decide)).trans r52)
    ((sv 61 (by decide)).trans r61) ((sv 62 (by decide)).trans r62)
  let f := Trie.reprValues (sums A B) D true
  let y := lcp D (f p) (f p')
  have ready' : Ready e a q A B := ready.move (fun j _ => congrFun me j) (fun j hj => se j (by omega))
  obtain ⟨k,hk,z,ez,mz,sz,out⟩ := ScalePair.choose_correct P X Y (dropTape w i) e (modelBits n) x y
    cap hx (lcp_le _ _ _) ready'.base ready'.r47 ((se 63 (by decide)).trans v63) e2
  have he := (width hn).1
  refine ⟨u+(1+(i+k)),by omega,z,.seq ec (.seq ev (.seq ee ez)),mz.trans (me.trans mc),?_,out⟩
  intro j hj
  exact (sz _ (by omega)).trans ((se _ (by omega)).trans (sv j hj))

end XYSort.RAM.WT
end

-- Solutions.IndexScaleLayout
section
namespace XYSort.RAM.WT
open Bucket
def reach (n : ℕ) := 3*(Lpar n)^2

def slots (n : ℕ) := 2*reach n + 1

def recordLen (n : ℕ) := 3*slots n

variable {m n d : ℕ} [NeZero d]
def offset (i : Fin m) (k r : ℕ) : Fin m :=
  if h : k≤ i.val+r ∧ i.val+r<k+m then ⟨i.val+r-k, by omega⟩ else i

private theorem offset_eq (i : Fin m) (k r : ℕ) (h : offset i k r ≠ i) :
    (offset i k r).val+k = i.val+r := by
  unfold offset at *
  split at h
  next e => rw [dif_pos e]; exact Nat.sub_add_cancel e.1
  · contradiction

private theorem neighbor_perm (x : Cell n → Fin d) (a : Cell n → ℕ)
    (ha : Function.Injective a) (i : Fin (sampleSize x)) (k : ℕ) :
    (((List.range (2*k+1)).filter fun r => decide (offset i k r ≠ i)).map
      (fun r => sampleEntry x a ha (offset i k r))).Perm
        (sampleNeighbors x a k (sampleEntry x a ha i)).toList := by
  have inj : Function.Injective (sampleEntry x a ha) := by
    intro u v h
    exact Fin.ext ((sampleEntry_spec x a ha u).2.symm.trans
      ((congrArg (sampleRank x a) h).trans (sampleEntry_spec x a ha v).2))
  refine (List.perm_ext_iff_of_nodup (List.Nodup.map_on ?_
    (List.nodup_range.filter _)) (Finset.nodup_toList _)).mpr ?_
  · intro u hu v hv h
    have eu := offset_eq i k u (of_decide_eq_true (List.mem_filter.mp hu).2)
    have ev := offset_eq i k v (of_decide_eq_true (List.mem_filter.mp hv).2)
    rw [inj h] at eu
    omega
  intro q
  simp only [List.mem_map,List.mem_filter,List.mem_range,decide_eq_true_eq,
    Finset.mem_toList,sampleNeighbors,Finset.mem_filter,Finset.mem_univ,true_and,
    (sampleEntry_spec x a ha i).1,(sampleEntry_spec x a ha i).2]
  constructor
  · rintro ⟨r,⟨hr,ne⟩,rfl⟩
    have er := offset_eq i k r ne
    rw [(sampleEntry_spec x a ha _).2]
    exact ⟨(sampleEntry_spec x a ha _).1,fun e => ne (inj e.symm),by omega,by omega⟩
  · rintro ⟨hq,ne,lo,hi⟩
    let j : Fin (sampleSize x) := ⟨sampleRank x a q,sampleRank_lt_size a hq⟩
    have eq : sampleEntry x a ha j = q :=
      sampleRank_inj ha (sampleEntry_spec x a ha j).1 hq (sampleEntry_spec x a ha j).2
    let r := j.val+k-i.val
    change i.val ≤ j.val+k at lo
    change j.val ≤ i.val+k at hi
    have off : offset i k r = j := by
      unfold offset r
      rw [dif_pos (by omega)]
      exact Fin.ext (by simp only; omega)
    refine ⟨r,⟨by unfold r; omega,?_⟩,by rw [off,eq]⟩
    rw [off]
    exact fun e => ne (by rw [←e,eq])

theorem scaleCodes_self (d x : ℕ) : scaleCodes d x x = [0,0,0] := by
  simp [scaleCodes,Trie.lcp_self,threeCodes,clipScale]

noncomputable def slotCodes (x : Cell n → Fin d) (a : Cell n → ℕ)
    (ha : Function.Injective a) (A B : Fin n → ℕ) (i : Fin (sampleSize x)) (r : ℕ) :=
  scaleCodes (modelBits n) (sums A B (sampleEntry x a ha i))
    (sums A B (sampleEntry x a ha (offset i (reach n) r)))

noncomputable def rowCodes (x : Cell n → Fin d) (a : Cell n → ℕ)
    (ha : Function.Injective a) (A B : Fin n → ℕ) (i : Fin (sampleSize x)) :=
  (List.range (slots n)).flatMap (slotCodes x a ha A B i)

theorem rowCodes_perm (x : Cell n → Fin d) (a : Cell n → ℕ)
    (ha : Function.Injective a) (A B : Fin n → ℕ) (i : Fin (sampleSize x)) :
    (decodeScales (rowCodes x a ha A B i)).Perm
      (scaleRecords x a (fun j => A j) (fun j => B j) (Lpar n) (modelBits n)
        (sampleEntry x a ha i)) := by
  let f := fun q => decodeScales (scaleCodes (modelBits n)
    (sums A B (sampleEntry x a ha i)) (sums A B q))
  have expand (l : List ℕ) : decodeScales (l.flatMap (slotCodes x a ha A B i)) =
      ((l.filter fun r => decide (offset i (reach n) r ≠ i)).map
        (fun r => sampleEntry x a ha (offset i (reach n) r))).flatMap f := by
    induction l with
    | nil => rfl
    | cons r l ih =>
      rw [List.flatMap_cons,decodeScales_append,ih,List.filter_cons]
      by_cases h : offset i (reach n) r = i
      · simp [h,slotCodes,scaleCodes_self,decodeScales]
      · rw [if_pos (decide_eq_true h),List.map_cons,List.flatMap_cons]; rfl
  rw [rowCodes,expand,scaleRecords]
  apply List.Perm.flatMap (neighbor_perm x a ha i (reach n))
  intro q _
  simpa only [f,cellCandidates,val,sums,←Int.natCast_add,Int.toNat_natCast] using
    (scaleCodes_perm (modelBits n) (sums A B (sampleEntry x a ha i)) (sums A B q))

end XYSort.RAM.WT
end

-- Solutions.IndexScaleSlot
section
namespace XYSort.RAM.WT.Record
open Bucket
variable {n d : ℕ} [NeZero d]
/-- Keep the index configuration and all counters used to traverse the sample. -/
def Stable (s z : Data) := ∀ j, j<2 ∨ j=9 ∨ 40≤j ∧ j≤49 ∨ 64≤j → z.reg j=s.reg j

theorem Stable.trans {s z v : Data} (h : Stable s z) (g : Stable z v) : Stable s v :=
  fun j hj => (g j hj).trans (h j hj)

theorem Stable.ready {s z : Data} {a q : ℕ} {A B : Fin n → ℕ}
    (h : Stable s z) (same : z.mem=s.mem) (ok : Ready s a q A B) : Ready z a q A B :=
  ok.move (fun i _ => congrFun same i) (fun j hj => h j (by omega))

variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
def target (R i k r : ℕ) := (i+r+R-k)%R

private theorem target_spec {m R k r : ℕ} (i : Fin m) (hr : r<2*k+1)
    (size : m+(2*k+1)<R) :
    (target R i.val k r < m → (offset i k r).val = target R i.val k r) ∧
    (m ≤ target R i.val k r → offset i k r = i) := by
  unfold target offset
  by_cases le : k ≤ i.val+r
  · rw [show i.val+r+R-k=i.val+r-k+R by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    split
    · exact ⟨fun _ => rfl, by omega⟩
    · exact ⟨by omega, fun _ => rfl⟩
  · rw [Nat.mod_eq_of_lt (by omega),dif_neg (by omega)]
    exact ⟨by omega,fun _ => rfl⟩

private theorem address_exec (s : Data) (m k t : ℕ)
    (hs : m+(2*k+1)<radix P n) (ht : t < m*(2*k+1))
    (h64 : s.reg 64=t) (h66 : s.reg 66=k) (h67 : s.reg 67=2*k+1) :
    ∃ z, Exec P X Y tape (straight address) s 4 z ∧ z.mem=s.mem ∧ Stable s z ∧
      z.reg 7=t/(2*k+1) ∧ z.reg 8=target (radix P n) (t/(2*k+1)) k (t%(2*k+1)) := by
  have lt : t/(2*k+1)<m := (Nat.div_lt_iff_lt_mul (by omega)).mpr ht
  have rem := Nat.mod_lt t (show 0<2*k+1 by omega)
  refine ⟨_,straight_exec P X Y address tape s,rfl,?_,?_⟩
  · intro j hj
    simp only [address,calculate,Prim.eval,Data.write,show j≠7 by omega,show j≠8 by omega,if_false]
  simp (config := {decide := true}) only [address,calculate,Prim.eval,Data.write,Op.eval,
    if_true,if_false,h64,h66,h67,Nat.mod_eq_of_lt (show t/(2*k+1)<radix P n by omega),
    Nat.mod_eq_of_lt (show t%(2*k+1)<radix P n by omega),
    Nat.mod_eq_of_lt (show t/(2*k+1)+t%(2*k+1)<radix P n by omega),target,and_self]

set_option maxHeartbeats 600000 in
private theorem read_exec (s : Data) (x : Cell n → Fin d) (b : ℕ)
    (sample : Locate.Sample X Y x s b) (space : b+sampleSize x < radix P n)
    (cap : n^2 < radix P n) (i j : Fin (sampleSize x))
    (h0 : s.reg 0=n) (h69 : s.reg 69=b) (h7 : s.reg 7=i.val) (h8 : s.reg 8=j.val) :
    let p := sampleEntry x (trueRank X Y) (trueRank_inj X Y) i
    let q := sampleEntry x (trueRank X Y) (trueRank_inj X Y) j
    ∃ z, Exec P X Y tape (straight readPair) s 8 z ∧ z.mem=s.mem ∧ Stable s z ∧
      z.reg 51=p.1.val ∧ z.reg 52=p.2.val ∧ z.reg 61=q.1.val ∧ z.reg 62=q.2.val := by
  intro p q
  have fit (v : Cell n) : (indexCell n v).val < radix P n := (indexCell n v).isLt.trans cap
  have small (u : Fin n) : u.val<radix P n := u.isLt.trans (input_fits P)
  have bound (u : Fin (sampleSize x)) : b+u.val < radix P n := by omega
  refine ⟨_,straight_exec P X Y readPair tape s,rfl,?_,?_⟩
  · intro l hl
    simp only [readPair,calculate,Prim.eval,Data.write,show l≠7 by omega,show l≠8 by omega,
      show l≠51 by omega,show l≠52 by omega,show l≠61 by omega,show l≠62 by omega,if_false]
  simp (config := {decide := true}) only [readPair,calculate,Prim.eval,Data.write,Op.eval,
    if_true,if_false,h0,h69,h7,h8,Nat.mod_eq_of_lt (bound _),sample i,sample j,Nat.mod_eq_of_lt (fit _),
    indexCell_div,indexCell_rem,Nat.mod_eq_of_lt (small _),and_self,p,q]

private theorem empty_exec (s : Data) :
    ∃ z, Exec P X Y tape (straight empty) s 3 z ∧ z.mem=s.mem ∧ Stable s z ∧
      [z.reg 2,z.reg 3,z.reg 4]=[0,0,0] := by
  refine ⟨_,straight_exec P X Y empty tape s,rfl,?_,?_⟩
  · intro j hj
    simp only [empty,calculate,Prim.eval,Data.write,show j≠2 by omega,show j≠3 by omega,
      show j≠4 by omega,if_false]
  simp [empty,calculate,Prim.eval,Data.write]

theorem emit_exec (s : Data) (c t : ℕ) (h1 : s.reg 1=1)
    (h64 : s.reg 64=t) (h70 : s.reg 70=c) (space : c+3*t+2 < radix P n) :
    ∃ z, Exec P X Y tape (straight emit) s 8 z ∧ MS.Frame s z (c+3*t) 3 ∧ Stable s z ∧
      [z.mem (c+3*t),z.mem (c+3*t+1),z.mem (c+3*t+2)]=[s.reg 2,s.reg 3,s.reg 4] := by
  refine ⟨_,straight_exec P X Y emit tape s,?_,?_,?_⟩
  · intro j hj
    simp (config := {decide := true}) only [emit,calculate,Prim.eval,Data.write,Op.eval,
      Data.store,if_true,if_false,h1,h64,h70,Nat.mod_eq_of_lt (show t+t<radix P n by omega),
      show t+t+t=3*t by omega,Nat.mod_eq_of_lt (show 3*t<radix P n by omega),
      Nat.mod_eq_of_lt (show c+3*t<radix P n by omega),Nat.mod_eq_of_lt (show c+3*t+1<radix P n by omega),
      Nat.mod_eq_of_lt space,show j≠c+3*t by omega,show j≠c+3*t+1 by omega,show j≠c+3*t+2 by omega]
  · intro j hj
    simp only [emit,calculate,Prim.eval,Data.write,Data.store,show j≠5 by omega,if_false]
  simp (config := {decide := true}) only [emit,calculate,Prim.eval,Data.write,Op.eval,
    Data.store,if_true,if_false,h1,h64,h70,Nat.mod_eq_of_lt (show t+t<radix P n by omega),
    show t+t+t=3*t by omega,Nat.mod_eq_of_lt (show 3*t<radix P n by omega),
    Nat.mod_eq_of_lt (show c+3*t<radix P n by omega),Nat.mod_eq_of_lt (show c+3*t+1<radix P n by omega),
    Nat.mod_eq_of_lt space,show c+3*t≠c+3*t+1 by omega,show c+3*t≠c+3*t+2 by omega,
    show c+3*t+1≠c+3*t+2 by omega]

theorem step_exec {s : Data} {a q : ℕ} {A B : Fin n → ℕ} (ok : Ready s a q A B)
    (x : Cell n → Fin d) (b c t : ℕ) (sample : Locate.Sample X Y x s b)
    (hn : 120000000 ≤ n) (hf : 70 ≤ P.factor) (ha : a ≤ n^5)
    (hd : modelBits n+3 ≤ n^2) (fit : ∀ p, sums A B p < 2^modelBits n)
    (sz : sampleSize x+slots n < radix P n)
    (addr : b+sampleSize x < radix P n) (space : c+3*t+2 < radix P n)
    (ht : t < sampleSize x*slots n)
    (h64 : s.reg 64=t) (h66 : s.reg 66=reach n) (h67 : s.reg 67=slots n)
    (h68 : s.reg 68=sampleSize x) (h69 : s.reg 69=b) (h70 : s.reg 70=c) :
    let i : Fin (sampleSize x) := ⟨t/slots n,
      (Nat.div_lt_iff_lt_mul (show 0<slots n from Nat.succ_pos _)).mpr ht⟩
    ∃ u ≤ 2100*ell n+22, ∃ z, Exec P X Y tape step s u z ∧
      MS.Frame s z (c+3*t) 3 ∧ Stable s z ∧
      [z.mem (c+3*t),z.mem (c+3*t+1),z.mem (c+3*t+2)] =
        slotCodes x (trueRank X Y) (trueRank_inj X Y) A B i (t%slots n) := by
  intro i
  let r := t%slots n
  let j := offset i (reach n) r
  have hr : r<slots n := Nat.mod_lt _ (Nat.succ_pos _)
  obtain ⟨v,ev,mv,sv,v7,v8⟩ := address_exec P X Y tape s _ _ _ sz ht h64 h66 h67
  have v68 := (sv 68 (by decide)).trans h68
  have spec := target_spec i hr sz
  change v.reg 8 = target (radix P n) i.val (reach n) r at v8
  rw [←v8] at spec
  have evl : ∃ u ≤ 2100*ell n+14, ∃ w, Exec P X Y tape evaluate s u w ∧
      w.mem=s.mem ∧ Stable s w ∧
      [w.reg 2,w.reg 3,w.reg 4]=slotCodes x (trueRank X Y) (trueRank_inj X Y) A B i r := by
    let tape' := dropTape (dropTape tape 4) 1
    by_cases h : v.reg 68 ≤ v.reg 8
    · obtain ⟨w,ew,mw,sw,ow⟩ := empty_exec P X Y tape' v
      refine ⟨4+(1+3),by omega,w,.seq ev (.ifTrue h ew),mw.trans mv,sv.trans sw,?_⟩
      rw [ow,slotCodes,spec.2 (by omega),scaleCodes_self]
    · have vs : Locate.Sample X Y x v b := fun l => (congrFun mv _).trans (sample l)
      obtain ⟨l,el,ml,sl,l51,l52,l61,l62⟩ := read_exec P X Y tape' v x b vs addr
        (radix_power_lt P n (by omega)) i j ((sv 0 (by decide)).trans ok.base.1)
        ((sv 69 (by decide)).trans h69) v7 (spec.1 (by omega)).symm
      obtain ⟨u,hu,w,ew,mw,sw,ow⟩ := ((sv.trans sl).ready (ml.trans mv) ok).scale_query
        P X Y (dropTape tape' 8) hn hf ha hd fit _ _ l51 l52 l61 l62
      exact ⟨4+(1+(8+u)+1),by omega,w,.seq ev (.ifFalse h (.seq el ew)),mw.trans (ml.trans mv),
        (sv.trans sl).trans (fun j hj => sw _ (by omega)),ow⟩
  obtain ⟨u,hu,w,ew,mw,sw,ow⟩ := evl
  obtain ⟨z,ez,fz,sz',oz⟩ := emit_exec P X Y (dropTape tape u) w c t
    ((sw 1 (by decide)).trans ok.base.2.1) ((sw 64 (by decide)).trans h64)
    ((sw 70 (by decide)).trans h70) space
  exact ⟨u+8,by omega,z,.seq ew ez,fun l hl => (fz l hl).trans (congrFun mw l),
    sw.trans sz',oz.trans ow⟩

end XYSort.RAM.WT.Record
end

-- Solutions.IndexScaleRecord
section
namespace XYSort.RAM.WT
open Bucket
/-- Memory block containing the codes for a single sample entry. -/
def recordRow (n : ℕ) (z : Data) (c i : ℕ) :=
  (List.range (recordLen n)).map fun j => z.mem (c+i*recordLen n+j)

theorem recordRow_length (n : ℕ) (z : Data) (c i : ℕ) :
    (recordRow n z c i).length=recordLen n := by simp [recordRow]

variable {n d : ℕ} [NeZero d]
theorem records_bound (hn : 120000000 ≤ n) :
    sampleLength n * slots n * ell n ≤ 14*n^2 ∧
    sampleLength n * recordLen n ≤ 42*n^2 ∧
    (2100*ell n+25)*(sampleLength n*slots n)+20 ≤ 30000*n^2 := by
  have h := (width hn).1
  have hp : ell n ≤ (ell n)^8 := Nat.le_self_pow (by decide) _
  have hp' : (ell n)^5 ≤ (ell n)^8 := Nat.pow_le_pow_right h (by decide)
  have hh : slots n*ell n ≤ 7*sampleDenom n := by
    unfold slots reach sampleDenom Lpar
    rw [show (2*(3*((ell n)^2)^2)+1)*ell n=6*(ell n)^5+ell n by ring,
      show ((ell n)^2)^4=(ell n)^8 by ring]
    omega
  have le : sampleLength n*sampleDenom n ≤ n^2+1 := Nat.div_mul_le_self _ _
  have bn : 1 ≤ n^2 := by exact Nat.one_le_pow _ _ (by omega)
  have upper : sampleLength n * slots n * ell n ≤ 14*n^2 := calc
    _ = sampleLength n*(slots n*ell n) := Nat.mul_assoc _ _ _
    _ ≤ sampleLength n*(7*sampleDenom n) := Nat.mul_le_mul_left _ hh
    _ = 7*(sampleLength n*sampleDenom n) := by ring
    _ ≤ 14*n^2 := by omega
  have low := Nat.le_mul_of_pos_right (sampleLength n * slots n) h
  refine ⟨upper,?_,?_⟩
  · rw [recordLen,show sampleLength n*(3*slots n)=3*(sampleLength n*slots n) by ring]
    omega
  · rw [show (2100*ell n+25)*(sampleLength n*slots n) =
      2100*(sampleLength n*slots n*ell n)+25*(sampleLength n*slots n) by ring]
    have le' : n≤n^2 := Nat.le_self_pow (by decide) _
    omega

namespace Record
def Kept (s z : Data) := ∀ j, j<2 ∨ j=9 ∨ 40≤j ∧ j≤49 ∨ 68≤j → z.reg j=s.reg j

theorem Kept.trans {s z v : Data} (h : Kept s z) (g : Kept z v) : Kept s v :=
  fun j hj => (g j hj).trans (h j hj)

def Done (x : Cell n → Fin d) (X Y : Fin n → ℝ) (A B : Fin n → ℕ) (c t : ℕ) (z : Data) :=
  ∀ (i : Fin (sampleSize x)) (r : ℕ), r<slots n → i.val*slots n+r<t →
    let u := c+3*(i.val*slots n+r)
    [z.mem u,z.mem (u+1),z.mem (u+2)] =
      slotCodes x (trueRank X Y) (trueRank_inj X Y) A B i r

theorem Done.read {x : Cell n → Fin d} {X Y : Fin n → ℝ} {A B : Fin n → ℕ}
    {c : ℕ} {z : Data} (ok : Done x X Y A B c (sampleSize x*slots n) z)
    (i : Fin (sampleSize x)) :
    recordRow n z c i.val=rowCodes x (trueRank X Y) (trueRank_inj X Y) A B i := by
  have go (k : ℕ) (hk : k≤slots n) :
      ((List.range (3*k)).map fun j => z.mem (c+i.val*recordLen n+j)) =
        (List.range k).flatMap (slotCodes x (trueRank X Y) (trueRank_inj X Y) A B i) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have le := Nat.mul_le_mul_right (slots n) i.isLt
      change (i.val+1)*slots n ≤ _ at le
      rw [Nat.add_mul,Nat.one_mul] at le
      have entry := ok i k hk (by omega)
      dsimp only at entry
      rw [Nat.mul_succ,List.range_succ,List.range_succ,List.range_succ,
        List.map_append,List.map_append,List.map_append,ih (by omega),List.range_succ,
        List.flatMap_append,List.flatMap_singleton,←entry]
      rw [List.map_singleton,List.map_singleton,List.map_singleton,
        show c+3*(i.val*slots n+k)=c+i.val*recordLen n+3*k by unfold recordLen; ring,
        ←Nat.add_assoc,←Nat.add_assoc]
      simp only [List.append_assoc,List.cons_append,List.nil_append]
  exact go (slots n) le_rfl

variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
private theorem setup_exec (s : Data) (m : ℕ) (hm : 0<m)
    (space : m+slots n < radix P n) (hspace : m*slots n < radix P n)
    (h1 : s.reg 1=1) (h45 : s.reg 45=ell n) (h68 : s.reg 68=m) :
    ∃ z, Exec P X Y tape (straight setup) s 9 z ∧ z.mem=s.mem ∧ Kept s z ∧
      z.reg 64=0 ∧ z.reg 65=m*slots n-1 ∧ z.reg 66=reach n ∧ z.reg 67=slots n := by
  have small : Lpar n ≤ (Lpar n)^2 := Nat.le_self_pow (by decide) _
  have size : 0<m*slots n := Nat.mul_pos hm (Nat.succ_pos _)
  have limit : m+(2*(3*(Lpar n)^2)+1) < radix P n := space
  have sub : (m*slots n+radix P n-1)%radix P n = m*slots n-1 := by
    rw [show m*slots n+radix P n-1=m*slots n-1+radix P n by omega,Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  refine ⟨_,straight_exec P X Y setup tape s,rfl,?_,?_⟩
  · intro j hj
    simp only [setup,calculate,Prim.eval,Data.write,show j≠64 by omega,show j≠65 by omega,
      show j≠66 by omega,show j≠67 by omega,if_false]
  simp (config := {decide := true}) only [setup,calculate,Prim.eval,Data.write,Op.eval,
    if_true,if_false,h1,h45,h68,show ell n*ell n=Lpar n by exact (pow_two _).symm,
    Nat.mod_eq_of_lt (show Lpar n<radix P n by omega),show Lpar n*Lpar n=(Lpar n)^2 by ring,
    Nat.mod_eq_of_lt (show (Lpar n)^2<radix P n by omega),
    Nat.mod_eq_of_lt (show (Lpar n)^2+(Lpar n)^2 < radix P n by omega),
    show (Lpar n)^2+(Lpar n)^2+(Lpar n)^2=reach n by unfold reach; omega,
    Nat.mod_eq_of_lt (show reach n<radix P n by unfold reach; omega),
    Nat.mod_eq_of_lt (show reach n+reach n<radix P n by unfold reach; omega),
    show reach n+reach n+1=slots n by unfold slots; omega,
    Nat.mod_eq_of_lt (show slots n<radix P n by omega),
    Nat.mod_eq_of_lt hspace,sub,Nat.zero_mod,and_self]

private theorem advance {x : Cell n → Fin d} {A B : Fin n → ℕ} {t c : ℕ} {s v : Data}
    (ok : Done x X Y A B c t s) (ht : t < sampleSize x*slots n)
    (frame : MS.Frame s v (c+3*t) 3)
    (wrote : [v.mem (c+3*t),v.mem (c+3*t+1),v.mem (c+3*t+2)] =
      slotCodes x (trueRank X Y) (trueRank_inj X Y) A B
        ⟨t/slots n,(Nat.div_lt_iff_lt_mul (show 0<slots n from Nat.succ_pos _)).mpr ht⟩
        (t%slots n)) : Done x X Y A B c (t+1) v := by
  intro i r hr hit
  dsimp only
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hit) with lt|eq
  · rw [frame _ (by omega),frame _ (by omega),frame _ (by omega)]
    exact ok i r hr lt
  rw [eq]
  have div : t/slots n=i.val := by
    rw [←eq,Nat.mul_comm,Nat.mul_add_div (show 0<slots n from Nat.succ_pos _),
      Nat.div_eq_of_lt hr,Nat.add_zero]
  have rem : t%slots n=r := by rw [←eq,Nat.mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt hr]
  rw [rem,show (⟨t/slots n,_⟩ : Fin (sampleSize x))=i by exact Fin.ext div] at wrote
  exact wrote

structure Inv (s : Data) (x : Cell n → Fin d) (X Y : Fin n → ℝ)
    (A B : Fin n → ℕ) (a q b c t : ℕ) (v : Data) : Prop where
  ok : Ready v a q A B
  sample : Locate.Sample X Y x v b
  keep : Kept s v
  frame : MS.Frame s v c (3*t)
  wrote : Done x X Y A B c t v
  r66 : v.reg 66=reach n
  r67 : v.reg 67=slots n

private theorem loop_exec {s : Data} {a q : ℕ} {A B : Fin n → ℕ} (ok : Ready s a q A B)
    (hn : 120000000 ≤ n) (hf : 70 ≤ P.factor) (ha : a ≤ n^5)
    (hd : modelBits n+3 ≤ n^2) (fit : ∀ p, sums A B p < 2^modelBits n)
    (x : Cell n → Fin d) (b c : ℕ) (sample : Locate.Sample X Y x s b)
    (hm : 0 < sampleSize x) (hs : b+sampleSize x ≤ c) (hc : nextFree n a ≤ c)
    (space : c+3*(sampleSize x*slots n) < radix P n)
    (h68 : s.reg 68=sampleSize x) (h69 : s.reg 69=b) (h70 : s.reg 70=c) :
    ∃ u ≤ (2100*ell n+25)*(sampleSize x*slots n)+11, ∃ z,
      Exec P X Y tape (.seq (straight setup) (rangeLoop 64 65 1 step)) s u z ∧
      Inv s x X Y A B a q b c (sampleSize x*slots n) z := by
  have hp : 0<slots n := Nat.succ_pos _
  have pos := Nat.mul_pos hm hp
  have sz : sampleSize x+slots n < radix P n := by
    have := Nat.le_mul_of_pos_left (slots n) hm
    have := Nat.le_mul_of_pos_right (sampleSize x) hp
    omega
  obtain ⟨v,ev,mv,sv,v64,v65,v66,v67⟩ := setup_exec P X Y tape s _ hm sz (by omega)
    ok.base.2.1 ok.r45 h68
  let I := Inv s x X Y A B a q b c
  have init : I 0 v := by
    exact ⟨ok.move (fun i _ => congrFun mv i) (fun j hj => sv _ (by omega)),
      fun l => (congrFun mv _).trans (sample l),sv,fun i _ => congrFun mv i,
      fun _ _ _ h => (Nat.not_lt_zero _ h).elim,v66,v67⟩
  have hbody (t : ℕ) (ht : t < sampleSize x*slots n) (y : Data) (w : ℕ → Fin (radix P n))
      (cur : y.reg 64=0+t) (last : y.reg 65=0+sampleSize x*slots n-1)
      (one : y.reg 1=1) (inv : I t y) :
      ∃ u z, Exec P X Y w step y u z ∧ 0≤u ∧ u≤2100*ell n+22 ∧
        z.reg 64=0+t ∧ z.reg 65=0+sampleSize x*slots n-1 ∧ z.reg 1=1 ∧
        I (t+1) (z.write (radix P n) 64 (0+t+1)) := by
    obtain ⟨u,hu,z,ez,fz,sz',oz⟩ := step_exec P X Y w inv.ok x b c t inv.sample
      hn hf ha hd fit sz (by omega) (by omega) ht (by omega) inv.r66 inv.r67
      ((inv.keep 68 (by decide)).trans h68) ((inv.keep 69 (by decide)).trans h69)
      ((inv.keep 70 (by decide)).trans h70)
    have reg (j : ℕ) (hj : j<2 ∨ j=9 ∨ 40≤j ∧ j≤49 ∨ 68≤j) :
        (z.write (radix P n) 64 (0+t+1)).reg j=y.reg j :=
      (show _=z.reg j from if_neg (show j≠64 by omega)).trans (sz' _ (by omega))
    refine ⟨u,z,ez,Nat.zero_le _,hu,(sz' _ (by decide)).trans cur,
      (sz' _ (by decide)).trans last,(sz' _ (by decide)).trans one,
      inv.ok.move (fun l hl => fz l (by omega)) (fun j hj => reg _ (by omega)),
      fun l => (fz _ (by omega)).trans (inv.sample l),inv.keep.trans reg,
      fun j hj => (fz _ (by omega)).trans (inv.frame _ (by omega)),?_,?_,?_⟩
    · exact advance X Y (v:=z) inv.wrote ht fz oz
    · exact (sz' 66 (by decide)).trans inv.r66
    · exact (sz' 67 (by decide)).trans inv.r67
  obtain ⟨u,z,ez,_,high,_,_,_,out⟩ := exec_range_bounds (m:=sampleSize x*slots n)
    P X Y (dropTape tape 9) v step I (fun _ => 0) (fun _ => 2100*ell n+22)
    (cur:=64) (last:=65) (one:=1) (base:=0) (by decide) (by decide)
    (by omega) (by omega) v64 (by omega) (init.ok.base.2.1) init hbody
  rw [rangeCost_const] at high
  change u ≤ (2100*ell n+25)*(sampleSize x*slots n)+2 at high
  exact ⟨9+u,by omega,z,.seq ev ez,out⟩

end Record
theorem Ready.records {s : Data} {a q : ℕ} {A B : Fin n → ℕ} (ok : Ready s a q A B)
    (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
    (hn : 120000000 ≤ n) (hf : 70 ≤ P.factor) (ha : a ≤ n^5)
    (hd : modelBits n+3 ≤ n^2) (fit : ∀ p, sums A B p < 2^modelBits n)
    (x : Cell n → Fin d) (b c : ℕ) (sample : Locate.Sample X Y x s b)
    (hm : sampleSize x=sampleLength n) (hs : b+sampleSize x ≤ c) (hc : nextFree n a ≤ c)
    (space : c+42*n^2 < radix P n)
    (h68 : s.reg 68=sampleSize x) (h69 : s.reg 69=b) (h70 : s.reg 70=c) :
    ∃ u ≤ 30000*n^2, ∃ z, Exec P X Y tape recordCmd s u z ∧
      Ready z a q A B ∧ Locate.Sample X Y x z b ∧ Record.Kept s z ∧
      MS.Frame s z c (sampleSize x*recordLen n) ∧
      ∀ i : Fin (sampleSize x), recordRow n z c i.val =
        rowCodes x (trueRank X Y) (trueRank_inj X Y) A B i := by
  obtain ⟨_,bound,cost⟩ := records_bound hn
  rw [←hm] at bound cost
  have h9 := ok.base.2.2
  by_cases h : s.reg 68 ≤ s.reg 9
  · exact ⟨1,by omega,s,.ifTrue h .skip,ok,sample,fun _ _ => rfl,
      fun _ _ => rfl,fun i => False.elim (by have := i.isLt; omega)⟩
  have len : sampleSize x*recordLen n=3*(sampleSize x*slots n) := by unfold recordLen; ring
  obtain ⟨u,hu,z,ez,inv⟩ := Record.loop_exec P X Y (dropTape tape 1) ok
    hn hf ha hd fit x b c sample (by omega) hs hc (by omega) h68 h69 h70
  exact ⟨1+u+1,by omega,z,.ifFalse h ez,inv.ok,inv.sample,inv.keep,
    by rw [len]; exact inv.frame,inv.wrote.read⟩

theorem rowCodes_bound (x : Cell n → Fin d) (a : Cell n → ℕ) (ha : Function.Injective a)
    (A B : Fin n → ℕ) (i : Fin (sampleSize x)) (u : ℕ) (hu : u∈rowCodes x a ha A B i) :
    u ≤ modelBits n := by
  obtain ⟨r,_,hr⟩ := List.mem_flatMap.mp hu
  exact scaleCodes_bound _ _ _ _ hr

end XYSort.RAM.WT
end

-- Solutions.IndexScaleBridge
section
namespace XYSort.RAM.WT.Freq
open Bucket Endpt Finset
variable {n d : ℕ} [NeZero d] {x : Cell n → Fin d} {X Y : Fin n → ℝ}
theorem recordLen_pos (n : ℕ) : 0 < recordLen n := Nat.mul_pos (by decide) (Nat.succ_pos _)

noncomputable def rowKeys (x : Cell n → Fin d) (X Y : Fin n → ℝ)
    (A B : Fin n → ℕ) (col : Bool) : Keys := fun t =>
  if h : t/recordLen n<sampleSize x then
    let i : Fin (sampleSize x) := ⟨t/recordLen n,h⟩
    (coord (sampleEntry x (trueRank X Y) (trueRank_inj X Y) i) col,
      (rowCodes x (trueRank X Y) (trueRank_inj X Y) A B i).getD (t%recordLen n) 0)
  else (0,0)

theorem rowKeys_read {A B : Fin n → ℕ} {s : Data} {b c : ℕ}
    (sample : Locate.Sample X Y x s b)
    (rows : ∀ i : Fin (sampleSize x), recordRow n s c i.val =
        rowCodes x (trueRank X Y) (trueRank_inj X Y) A B i)
    (col : Bool) (i : ℕ) (hi : i < sampleSize x*recordLen n) :
    let f := rowKeys x X Y A B col
    (f i).1<n ∧ (f i).2<modelBits n+1 ∧ s.mem (c+i)=(f i).2 ∧
      (if col then s.mem (b+i/recordLen n)%n else s.mem (b+i/recordLen n)/n)=(f i).1 := by
  have pos := recordLen_pos n
  have lt := (Nat.div_lt_iff_lt_mul pos).mpr hi
  let j : Fin (sampleSize x) := ⟨i/recordLen n,lt⟩
  let p := sampleEntry x (trueRank X Y) (trueRank_inj X Y) j
  have h : i%recordLen n < (rowCodes x (trueRank X Y) (trueRank_inj X Y) A B j).length := by
    rw [←rows,recordRow_length]; exact Nat.mod_lt _ pos
  simp only [rowKeys,dif_pos lt]
  refine ⟨?_,?_,?_,?_⟩
  · change coord p col<n
    cases col
    · exact p.1.isLt
    · exact p.2.isLt
  · rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h]
    exact Nat.lt_succ_of_le (rowCodes_bound _ _ _ _ _ _ _ (List.getElem_mem h))
  · rw [←rows,recordRow,List.getD_eq_getElem?_getD,List.getElem?_map,
      List.getElem?_eq_getElem (show i%recordLen n < (List.range (recordLen n)).length by
        rw [List.length_range]; exact Nat.mod_lt _ pos),List.getElem_range]
    simp only [Option.map_some,Option.getD_some,Nat.add_assoc,Nat.div_add_mod']
  rw [sample j]
  cases col
  · exact indexCell_div p
  · exact indexCell_rem p

private theorem row_len (x : Cell n → Fin d) (X Y : Fin n → ℝ) (A B : Fin n → ℕ)
    (i : Fin (sampleSize x)) :
    (rowCodes x (trueRank X Y) (trueRank_inj X Y) A B i).length=recordLen n := by
  have len (l : List ℕ) :
      (l.flatMap (slotCodes x (trueRank X Y) (trueRank_inj X Y) A B i)).length=3*l.length := by
    induction l with
    | nil => rfl
    | cons r l ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]
      rfl
  exact (len _).trans (by rw [List.length_range]; rfl)

private theorem count_decode (l : List ℕ) (j : ℕ) :
    (decodeScales l).count j = l.count (j+1) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [show a::l=[a]++l by rfl,decodeScales_append,List.count_append,List.count_append,ih]
    congr 1
    by_cases h : 0<a
    · simp [decodeScales,h,List.count_cons,show a-1=j ↔ a=j+1 by omega]
    · rw [show a=0 by omega]
      simp [decodeScales]

private theorem count_getD (l : List ℕ) (j : ℕ) :
    (∑ i : Fin l.length, if l.getD i.val 0=j then 1 else 0) = l.count j := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.length_cons,List.count_cons,beq_iff_eq]
    rw [Fin.sum_univ_succ,Nat.add_comm]
    simp only [Fin.val_zero,Fin.val_succ,List.getD_eq_getElem?_getD,
      List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some] at ih ⊢
    rw [ih]

private theorem flatten (m k : ℕ) (f : ℕ → ℕ) :
    (∑ t ∈ range (m*k), f t) = ∑ i : Fin m, ∑ r : Fin k, f (k*i.val+r.val) := by
  rw [←Fin.sum_univ_eq_sum_range]
  symm
  rw [←Fintype.sum_prod_type (fun p : Fin m × Fin k => f (k*p.1.val+p.2.val))]
  apply Fintype.sum_equiv finProdFinEquiv
  intro p
  change f _= f (p.2.val+k*p.1.val)
  rw [Nat.add_comm]

private theorem rowKeys_get (x : Cell n → Fin d) (X Y : Fin n → ℝ) (A B : Fin n → ℕ)
    (col : Bool) (i : Fin (sampleSize x)) (r : Fin (recordLen n)) :
    rowKeys x X Y A B col (recordLen n*i.val+r.val) =
      (coord (sampleEntry x (trueRank X Y) (trueRank_inj X Y) i) col,
        (rowCodes x (trueRank X Y) (trueRank_inj X Y) A B i).getD r.val 0) := by
  simp only [rowKeys,Nat.mul_add_div (recordLen_pos n),Nat.div_eq_of_lt r.isLt,
    Nat.add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt r.isLt,dif_pos i.isLt]

private theorem count_rows (x : Cell n → Fin d) (X Y : Fin n → ℝ)
    (A B : Fin n → ℕ) (col : Bool) (g j : ℕ) :
    count (rowKeys x X Y A B col) (sampleSize x*recordLen n) g (j+1) =
      ∑ i : Fin (sampleSize x),
        if coord (sampleEntry x (trueRank X Y) (trueRank_inj X Y) i) col=g
        then (decodeScales (rowCodes x (trueRank X Y) (trueRank_inj X Y) A B i)).count j
        else 0 := by
  rw [count,flatten]
  apply sum_congr rfl
  intro i _
  simp only [rowKeys_get,Prod.mk.injEq]
  split
  next e =>
    simp only [e,true_and,count_decode]
    have eq := count_getD (rowCodes x (trueRank X Y) (trueRank_inj X Y) A B i) (j+1)
    rw [row_len] at eq
    exact eq
  next ne => simp [ne]

private theorem count_cells (x : Cell n → Fin d) (X Y : Fin n → ℝ)
    (A B : Fin n → ℕ) (col : Bool) (g j : ℕ) :
    count (rowKeys x X Y A B col) (sampleSize x*recordLen n) g (j+1) =
      ∑ p : Cell n, if coord p col=g then
        (scaleRecords x (trueRank X Y) (fun i => A i) (fun i => B i)
           (Lpar n) (modelBits n) p).count j else 0 := by
  rw [count_rows]
  let a := trueRank X Y
  have ha := trueRank_inj X Y
  have inj : Function.Injective (sampleEntry x a ha) := by
    intro u v h
    exact Fin.ext ((sampleEntry_spec x a ha u).2.symm.trans
      ((congrArg (sampleRank x a) h).trans (sampleEntry_spec x a ha v).2))
  apply Fintype.sum_of_injective _ inj
  · intro p hp
    have h : x p ≠ 0 := by
      intro eq
      let i : Fin (sampleSize x) := ⟨sampleRank x a p,sampleRank_lt_size a eq⟩
      exact hp ⟨i,sampleRank_inj ha (sampleEntry_spec x a ha i).1 eq (sampleEntry_spec x a ha i).2⟩
    simp [scaleRecords,sampleNeighbors,h]
  intro i
  rw [(rowCodes_perm x a ha A B i).count_eq]

private theorem line_count (R : Cell n → List ℕ) (p : Cell n) (col : Bool) (j : ℕ) :
    (∑ q : Cell n, if coord q col=coord p col then (R q).count j else 0) =
      if col then ∑ i : Fin n, (R (i,p.2)).count j else ∑ i : Fin n, (R (p.1,i)).count j := by
  rw [Fintype.sum_prod_type]
  cases col
  · rw [sum_comm]
    simp [coord,Fin.val_inj]
  · simp [coord,Fin.val_inj]

private theorem threshold_iff {r c j w : ℕ} (hn : 0<n) (hr : 0<r)
    (out : w≤j → c=0) :
    j+1<w+1 ∧ (n-1)/(4*r^2)+1≤c ↔ n≤4*r^2*c := by
  have h : (n-1)/(4*r^2)+1≤c ↔ n≤4*r^2*c := by
    change (n-1)/(4*r^2)<c ↔ _
    rw [Nat.div_lt_iff_lt_mul (by positivity),Nat.mul_comm c]
    omega
  rw [h]
  refine ⟨And.right,fun e => ⟨?_,e⟩⟩
  by_contra g
  rw [out (by omega),Nat.mul_zero] at e
  omega

theorem rowKeys_selected_nat (hn : 120000000 ≤ n) (x : Cell n → Fin d)
    (X Y : Fin n → ℝ) (A B : Fin n → ℕ) (col : Bool) (p : Cell n) :
    selected (rowKeys x X Y A B col) (sampleSize x*recordLen n) (coord p col)
      ((n-1)/(4*((Lpar n)^10)^2)+1) (modelBits n+1) =
        selectedScales x X Y (fun i => A i) (fun i => B i) col p := by
  have pos : 0<n := by omega
  have pr : 0<(Lpar n)^10 := pow_pos (pow_pos (width hn).1 _) _
  ext j
  have out : modelBits n ≤ j →
      count (rowKeys x X Y A B col) (sampleSize x*recordLen n) (coord p col) (j+1)=0 := by
    intro hj
    rw [count_cells]
    apply sum_eq_zero
    intro u _
    split
    · exact List.count_eq_zero_of_not_mem (fun h => hj.not_gt (scaleRecords_lt h))
    · rfl
  rw [mem_selected,threshold_iff pos pr out,count_cells,line_count]
  cases col <;> simp only [selectedScales,if_true,if_false,Bool.false_eq_true,
    columnScales,rowScales,mem_lineScales pos]

theorem rowKeys_selected {A B : Fin n → ℤ}
    (hn : 120000000 ≤ n) (h : Model X Y x A B) (col : Bool) (p : Cell n) :
    selected (rowKeys x X Y (toListNat A) (toListNat B) col) (sampleSize x*recordLen n)
      (coord p col) ((n-1)/(4*((Lpar n)^10)^2)+1) (modelBits n+1) =
        selectedScales x X Y A B col p := by
  have a : (fun i => (toListNat A i : ℤ))=A := by
    funext i
    exact Int.toNat_of_nonneg (h.pos i).1
  have b : (fun i => (toListNat B i : ℤ))=B := by
    funext i
    exact Int.toNat_of_nonneg (h.pos i).2
  rw [rowKeys_selected_nat hn,a,b]

end XYSort.RAM.WT.Freq
end

-- Solutions.ScaleScan
section
namespace XYSort.RAM.WT.Freq
open MS Endpt Filter
variable {n a q d : ℕ} [NeZero d] {X Y : Fin n → ℝ} {x : Cell n → Fin d}
  {A B : Fin n → ℤ} {s z : Data}
theorem power_run (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
    (s : Data) (j k : ℕ) (_hn : 1≤n) (hf : 70≤P.factor) (hj : j≠0)
    (h : k≤70) (eq : s.reg 0=n) :
    ∃ z, Exec P X Y tape (power j k) s (k+1) z ∧ z.mem=s.mem ∧
      (∀ i, i≠j → z.reg i=s.reg i) ∧ z.reg j=n^k := by
  induction k with
  | zero =>
    refine ⟨_,.prim (.const j 1),rfl,fun _ hi => if_neg hi,?_⟩
    have lim := radix_power_lt P n (a:=0) (by omega)
    simp [Prim.eval,Data.write,Nat.mod_eq_of_lt (show 1<radix P n by simpa using lim)]
  | succ k ih =>
    obtain ⟨w,ew,mw,sw,rw⟩ := ih (by omega)
    refine ⟨_,.seq ew (.prim (.bin j .mul j 0)),mw,fun i hi => ?_,?_⟩
    · exact (if_neg hi).trans (sw i hi)
    · have lim := radix_power_lt P n (a:=k+1) (by omega)
      simp only [Prim.eval,Data.write,if_true,Op.eval,rw,sw 0 (Ne.symm hj),
        eq,←pow_succ,Nat.mod_eq_of_lt lim]

theorem pow_room {u v : ℕ} (hn : 120000000 ≤ n) (hu : 2 ≤ u) (hv : u<v) :
    n^u+53*n^2 < n^v := by
  have hp := Nat.pow_le_pow_right (by omega : 0<n) hu
  have hx : 55*n^u ≤ n^v := by
    apply le_trans _ (Nat.pow_le_pow_right (by omega : 0<n) (show u+1≤v by omega))
    rw [pow_succ']; exact Nat.mul_le_mul_right _ (by omega)
  have : 1≤n^2 := Nat.one_le_pow _ _ (by omega)
  omega

structure SourceRows (X Y : Fin n → ℝ) (x : Cell n → Fin d) (A B : Fin n → ℤ)
    (a q k : ℕ) (s : Data) : Prop where
  ready : WT.Ready s a q (toListNat A) (toListNat B)
  sample : Locate.Sample X Y x s (1+4*n^2)
  feed : ∀ col, Feed s col n (sampleSize x*recordLen n) (modelBits n+1) (1+4*n^2) (n^6)
    (recordLen n) (n^2) (rowKeys x X Y (toListNat A) (toListNat B) col)
  r24 : s.reg 24=modelBits n+1
  r25 : s.reg 25=(n-1)/(4*((Lpar n)^10)^2)+1
  r26 : s.reg 26=1+4*n^2
  r27 : s.reg 27=n^6
  r28 : s.reg 28=recordLen n
  r29 : s.reg 29=sampleSize x*recordLen n
  r80 : s.reg 80=sampleSize x
  empty : ∀ i, n^k ≤ i → s.mem i=0

def Lists (X Y : Fin n → ℝ) (x : Cell n → Fin d) (A B : Fin n → ℤ)
    (b : ℕ) (col : Bool) (s : Data) :=
  ∀ p, Packed s (b+coord p col*(modelBits n+1)) (selectedScales x X Y A B col p)

theorem lists_move {b : ℕ} {col : Bool} (h : Lists X Y x A B b col s)
    (model : Model X Y x A B) (hn : 120000000≤n)
    (m : ∀ i<b+n*(modelBits n+1), z.mem i=s.mem i) : Lists X Y x A B b col z := by
  intro p
  apply (h p).move
  intro i hi
  rw [←rowKeys_selected hn model col p] at hi
  have bound := hi.trans (selected_le _ _ _ _ _)
  have hp : coord p col<n := by unfold coord; split; exact p.2.isLt; exact p.1.isLt
  have le := Nat.mul_le_mul_right (modelBits n+1) hp
  rw [Nat.succ_mul] at le
  exact m _ (by omega)

theorem Feed.move {l r h m W U V k : ℕ} {col : Bool} {f : Keys} (src : Feed s col n m W l r h U f)
    (lm : l+m≤k) (rm : r+m≤k) (mem : ∀ i < k, z.mem i=s.mem i) (le : U≤V) :
    Feed z col n m W l r h V f := by
  intro i hi
  have := Nat.div_le_self i h
  rw [mem _ (by omega),mem _ (by omega)]
  obtain ⟨u,v,w,r,t⟩ := src i hi
  exact ⟨u,v,w,r.trans_le le,t⟩

set_option maxHeartbeats 1200000 in
theorem scanAt_correct (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (hn : 120000000≤n) (hf : 70≤P.factor)
    (ha : a ≤ n^5) (sz : modelBits n+3≤n^2) (k : ℕ) (hl : 7≤k) (hk : k≤10) (col : Bool)
    (model : Model X Y x A B) (rows : SourceRows X Y x A B a q k s) :
    ∃ t ≤ 1600*n^2, ∃ z, Exec P X Y tape (scanAt k col) s t z ∧
      SourceRows X Y x A B a q (k+2) z ∧ Lists X Y x A B (n^(k+1)) col z ∧
      (∀ i < n^k, z.mem i=s.mem i) := by
  let m := sampleSize x*recordLen n
  have hm : m ≤ 42*n^2 := by unfold m; rw [model.size]; exact (records_bound hn).2.1
  have sa : 1+4*n^2 + m ≤ n^k := by
    have h := pow_room hn (u:=2) (v:=k) (by decide) (by omega)
    have v : 1≤n^2 := Nat.one_le_pow _ _ (by omega)
    omega
  have sb : n^6 + m ≤ n^k := by
    have h := pow_room hn (u:=6) (v:=k) (by decide) (by omega)
    omega
  have ww : n*(modelBits n+1) ≤ n^3 := by
    rw [pow_succ' n 2]; exact Nat.mul_le_mul_left _ (by omega)
  have hgap (i : ℕ) (hi : 3≤ i) : n^i+n*(modelBits n+1) ≤ n^(i+1) := by
    have le := Nat.pow_le_pow_right (by omega : 0<n) hi
    have lo : 2*n^i ≤ n^(i+1) := by rw [pow_succ']; exact Nat.mul_le_mul_right _ (by omega)
    omega
  have sep := hgap k (by omega)
  have ub : n^(k+1)+n*(modelBits n+1) ≤ n^(k+2) := hgap (k+1) (by omega)
  have lim := radix_power_lt P n (a:=k+2) (by omega)
  have r2 := radix_power_lt P n (a:=2) (by omega)
  have r1 := radix_power_lt P n (a:=1) (by omega)
  rw [pow_one] at r1
  obtain ⟨u,eu,mu,su,u22⟩ := power_run P X Y tape s 22 k (by omega) hf (by decide)
    (by omega) rows.ready.base.1
  obtain ⟨v,ev,mv,sv,v23⟩ := power_run P X Y (dropTape tape (k+1)) u 23 (k+1)
    (by omega) hf (by decide) (by omega) ((su 0 (by decide)).trans rows.ready.base.1)
  have eq := mv.trans mu
  have reg (j : ℕ) (hj : j<2 ∨ j=9 ∨ 23<j) :=
    (sv j (by omega)).trans (su j (by omega))
  have base : Base n v := Base.stays rows.ready.base (k:=23) reg
  have feed := (rows.feed col).move sa sb (fun i _ => congrFun eq i) r2.le
  obtain ⟨t,ht,z,ez,st,fr,packed⟩ := scan_correct P X Y
    (dropTape (dropTape tape (k+1)) (k+1+1)) col base (by omega)
    sa sb r1 (by omega) sep (ub.trans_lt lim) feed
    (fun i hi => (congrFun eq i).trans (rows.empty i hi))
    (Nat.succ_pos ((n-1)/(4*((Lpar n)^10)^2))) ((sv 22 (by decide)).trans u22) v23
    ((reg 24 (by decide)).trans rows.r24) ((reg 25 (by decide)).trans rows.r25)
    ((reg 26 (by decide)).trans rows.r26) ((reg 27 (by decide)).trans rows.r27)
    ((reg 28 (by decide)).trans rows.r28) ((reg 29 (by decide)).trans rows.r29)
  have mem (i : ℕ) (hi : i<n^k) := (fr i (Or.inl hi)).trans (congrFun eq i)
  have fix (j : ℕ) (hj : j<2 ∨ j=9 ∨ 23<j) := (st j (by omega)).trans (reg j hj)
  have nn : 1≤n^2 := Nat.one_le_pow _ _ (by omega)
  change t ≤ 34*m+3 at ht
  refine ⟨_,?_,z,.seq eu (.seq ev ez),?_,?_,mem⟩
  · omega
  · refine ⟨rows.ready.move (fun j hj => mem j (by have := index_below hn ha; omega))
      (fun j hj => fix j (by omega)),?_,fun b => (rows.feed b).move sa sb mem le_rfl,
      (fix 24 (by decide)).trans rows.r24,(fix 25 (by decide)).trans rows.r25,
      (fix 26 (by decide)).trans rows.r26,(fix 27 (by decide)).trans rows.r27,
      (fix 28 (by decide)).trans rows.r28,(fix 29 (by decide)).trans rows.r29,
      (fix 80 (by decide)).trans rows.r80,?_⟩
    · intro j
      have := Label.sample_size_bound x
      have := j.isLt
      have lr := pow_room hn (u:=2) (v:=k) (by decide) (by omega)
      rw [mem _ (by omega),rows.sample]
    · intro j hj
      rw [fr _ (Or.inr (by omega)),eq,rows.empty _ (by omega)]
  · intro p
    rw [←rowKeys_selected hn model col p]
    exact packed _ (by unfold coord; split; exact p.2.isLt; exact p.1.isLt)

end XYSort.RAM.WT.Freq
end

-- Solutions.GridSetup
section
namespace XYSort.RAM.Endpt.Build
open WT WT.Freq MS
variable {n a q m : ℕ} {P : Program}
def gridDict (n : ℕ) (b : Bool) := n^(if b then 65 else 63)

def gridPay (n : ℕ) (b : Bool) := n^(if b then 66 else 64)

structure GridBounds (P : Program) (n a q m : ℕ) (b : Bool) : Prop where
  room : Room P n a q (gridDict n b) (n^14) m (gridPay n b)
  sep : gridDict n b + (modelBits n+3+1)*q ≤ gridPay n b
  end_lt : gridPay n b + 13*((modelBits n+3+1)*q) < n^(if b then 67 else 65)
  start : 1+53*n^2 ≤ n^13
  rank : n^14+n^2+2 ≤ gridDict n b
  ids : n^13+n^2+1 ≤ gridDict n b
  fw : n^13+m+1 ≤ gridDict n b

theorem grid_bounds (b : Bool) (hn : 120000000 ≤ n) (hf : 70 ≤ P.factor)
    (ha : a ≤ n^5) (hq : q ≤ n^60) (hm : m ≤ n^2) (hd : modelBits n+3 ≤ n^2) :
    GridBounds P n a q m b := by
  have np : 0<n := by omega
  have step (k : ℕ) : 15*n^k ≤ n^(k+1) := by
    rw [pow_succ']; exact Nat.mul_le_mul_right _ (by omega)
  have one : 1 ≤ n^2 := Nat.one_le_pow _ _ np
  have ww : 15*n^2 ≤ n^3 := step 2
  have count : (modelBits n+3+1)*q ≤ n^63 :=
    (Nat.mul_le_mul (show modelBits n+3+1 ≤ n^3 by omega) hq).trans_eq
      (Nat.pow_add n 3 60).symm
  have dict : n^63 ≤ gridDict n b :=
    Nat.pow_le_pow_right np (by cases b <;> decide)
  have pay : 15*gridDict n b ≤ gridPay n b := by
    cases b
    · exact step 63
    · exact step 65
  have next : 15*gridPay n b ≤ n^(if b then 67 else 65) := by
    cases b
    · exact step 64
    · exact step 66
  have idx := (index_below hn ha).trans (Nat.pow_le_pow_right np (by decide : 6≤63))
  have limit := radix_power_lt P n (a:=if b then 67 else 65) (by split <;> omega)
  have lower := pow_room hn (u:=2) (v:=13) (by decide) (by decide)
  have rank := pow_room hn (u:=14) (v:=63) (by decide) (by decide)
  have ids := pow_room hn (u:=13) (v:=63) (by decide) (by decide)
  refine ⟨?_,by omega,by omega,by omega,by omega,by omega,by omega⟩
  exact ⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩,by omega,by omega,Or.inl (by omega),by omega⟩

private theorem power_safe_aux (j k : ℕ) (h : 42<j) : ClockSafe (power j k) := by
  have base : (j != 40 && j != 41 && j != 42) = true := by simp; omega
  induction k with
  | zero => exact base
  | succ k ih => exact Bool.and_eq_true_iff.mpr ⟨ih,base⟩

private theorem power_det_aux (j k : ℕ) (h : 42<j) : ClockDeterministic (power j k) := by
  have base : (clockOrdinary j && clockOrdinary 0) = true := by simp [clockOrdinary]; omega
  induction k with
  | zero => rfl
  | succ k ih => exact Bool.and_eq_true_iff.mpr ⟨ih,base⟩

theorem gridSetup_safe (b : Bool) : ClockSafe (gridSetup b) := by
  have link : ClockSafe (straight (gridLinks b)) := by cases b <;> rfl
  exact Bool.and_eq_true_iff.mpr ⟨power_safe_aux 54 _ (by decide),Bool.and_eq_true_iff.mpr
    ⟨power_safe_aux 56 _ (by decide),Bool.and_eq_true_iff.mpr
      ⟨power_safe_aux 60 _ (by decide),Bool.and_eq_true_iff.mpr
        ⟨power_safe_aux 64 _ (by decide),link⟩⟩⟩⟩

theorem gridSetup_det (b : Bool) : ClockDeterministic (gridSetup b) := by
  have link : ClockDeterministic (straight (gridLinks b)) := by cases b <;> rfl
  exact Bool.and_eq_true_iff.mpr ⟨power_det_aux 54 _ (by decide),Bool.and_eq_true_iff.mpr
    ⟨power_det_aux 56 _ (by decide),Bool.and_eq_true_iff.mpr
      ⟨power_det_aux 60 _ (by decide),Bool.and_eq_true_iff.mpr
        ⟨power_det_aux 64 _ (by decide),link⟩⟩⟩⟩

theorem gridSetup_correct (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
    (s : Data) (b : Bool) (hn : 120000000 ≤ n) (hf : 70 ≤ P.factor)
    (base : Base n s) (h80 : s.reg 80 ≤ n^2) :
    ∃ t ≤ 400, ∃ z, Exec P X Y tape (gridSetup b) s t z ∧ z.mem=s.mem ∧
      (∀ j, j<2 ∨ j=9 ∨ 40≤j ∧ j≤50 ∨ 80≤j ∧ j≠di b ∧ j≠pay b → z.reg j=s.reg j) ∧
      z.reg 54=gridDict n b ∧ z.reg 56=n^14 ∧ z.reg 60=gridPay n b ∧ z.reg 64=n^13 ∧
      z.reg 65=s.reg 80 ∧ z.reg (di b)=gridDict n b ∧ z.reg (pay b)=gridPay n b := by
  let i := if b then 65 else 63
  let k := if b then 66 else 64
  have hi : i ≤ 70 := by cases b <;> decide
  have hk : k ≤ 70 := by cases b <;> decide
  have pos : 1≤n := by omega
  obtain ⟨v,ev,mv,sv,v54⟩ := power_run P X Y tape s 54 i pos hf (by decide) hi base.1
  let t1 := dropTape tape (i+1)
  obtain ⟨w,ew,mw,sw,w56⟩ := power_run P X Y t1 v 56 14 pos hf (by decide) (by decide)
    ((sv 0 (by decide)).trans base.1)
  let t2 := dropTape t1 15
  obtain ⟨x,ex,mx,sx,x60⟩ := power_run P X Y t2 w 60 k pos hf (by decide) hk
    ((sw 0 (by decide)).trans ((sv 0 (by decide)).trans base.1))
  let t3 := dropTape t2 (k+1)
  obtain ⟨y,ey,my,sy,y64⟩ := power_run P X Y t3 x 64 13 pos hf (by decide) (by decide)
    ((sx 0 (by decide)).trans ((sw 0 (by decide)).trans ((sv 0 (by decide)).trans base.1)))
  have keep (j : ℕ) (hj : j<2 ∨ j=9 ∨ 40≤j ∧ j≤50 ∨ 80≤j) : y.reg j=s.reg j :=
    (sy j (by omega)).trans ((sx j (by omega)).trans
      ((sw j (by omega)).trans (sv j (by omega))))
  have y54 : y.reg 54=gridDict n b :=
    (sy 54 (by decide)).trans ((sx 54 (by decide)).trans ((sw 54 (by decide)).trans v54))
  have y56 := (sy 56 (by decide)).trans ((sx 56 (by decide)).trans w56)
  have y60 : y.reg 60=gridPay n b := (sy 60 (by decide)).trans x60
  have y9 := (keep 9 (by decide)).trans base.2.2
  have y80 := keep 80 (by decide)
  have ed : gridDict n b < radix P n := radix_power_lt P n (a:=i) (by omega)
  have ep : gridPay n b < radix P n := radix_power_lt P n (a:=k) (by omega)
  have es := h80.trans_lt (radix_power_lt P n (a:=2) (by omega))
  refine ⟨i+1+(15+(k+1+(14+3))),by omega,_,
    .seq ev (.seq ew (.seq ex (.seq ey (straight_exec P X Y (gridLinks b) (dropTape t3 14) y)))),
    my.trans (mx.trans (mw.trans mv)),?_,?_⟩
  · intro j hj
    simp only [gridLinks,calculate,Prim.eval,Data.write,show j≠pay b by
      cases b <;> simp [pay,di] at hj ⊢ <;> omega,show j≠di b by
      cases b <;> simp [pay,di] at hj ⊢ <;> omega,show j≠65 by omega,if_false]
    exact keep j (by omega)
  · cases b <;>
      simp (config := {decide := true}) only [gridLinks,di,pay,calculate,Prim.eval,Op.eval,
        Data.write,if_true,if_false,y9,y54,y56,y60,y64,y80,Nat.add_zero,Nat.mod_eq_of_lt ed,
        Nat.mod_eq_of_lt ep,Nat.mod_eq_of_lt es,and_self]

end XYSort.RAM.Endpt.Build
end

-- Solutions.OneGrid
section
namespace XYSort.RAM.Endpt.Build
open WT MS Trie Finset
variable {n a q m : ℕ} {s z : Data} {S : Finset (Cell n)}
  {e : ℕ → Cell n} {R : ℕ → ℕ} {A B : Fin n → ℕ} {b : Bool}
  {P : Program} {rank : Cell n → ℕ}
theorem putGrid_safe (b : Bool) : ClockSafe (putGrid b) :=
  Bool.and_eq_true_iff.mpr ⟨gridSetup_safe b,gridLoop_safe b⟩

theorem putGrid_det (b : Bool) : ClockDeterministic (putGrid b) :=
  Bool.and_eq_true_iff.mpr ⟨gridSetup_det b,gridLoop_det b⟩

def Preserve (s z : Data) (b : Bool) :=
  ∀ j, j<2 ∨ j=9 ∨ 40≤j ∧ j≤50 ∨ 80≤j ∧ j≠di b ∧ j≠pay b → z.reg j=s.reg j

theorem sample_cost (hn : 120000000≤n) (hs : m=sampleLength n) :
    (84000*(ell n)^2+3)*m+4+400 ≤ 170000*n^2 := by
  have pos := (parameter_bounds (n:=n) (by omega)).1
  have he : (ell n)^2 ≤ sampleDenom n := by
    unfold sampleDenom Lpar; rw [←pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  have h := Nat.mul_le_mul_right m he
  have m1 : m ≤ n^2 := hs.trans_le (sampleLength_le (by omega))
  have cost : sampleDenom n*m ≤ n^2+1 := by
    rw [hs,sampleLength,mul_comm]; exact Nat.div_mul_le_self _ _
  have big : 9≤n^2 := Nat.pow_le_pow_left (by omega : 3≤n) 2
  rw [add_mul,mul_assoc]
  omega

set_option maxHeartbeats 1300000 in
theorem putGrid_correct (prep : PrepareSpec prepareCmd)
    (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
    (hn : 120000000≤n) (hf : 70≤P.factor) (ha : a≤n^5) (hd : modelBits n+3≤n^2)
    (fit : ∀ y, sums A B y < 2^modelBits n) (hs : m=sampleLength n) (pos : 0<m)
    (src : SortedSample s A B S rank a q m e R) (b : Bool)
    (blank : ∀ j, gridDict n b ≤ j → s.mem j=0) :
    ∃ t ≤ 170000*n^2, ∃ z, Exec P X Y tape (putGrid b) s t z ∧ Preserve s z b ∧
      (∀ j, j<gridDict n b ∨ n^(if b then 67 else 65) ≤ j → z.mem j=s.mem j) ∧
      SortedSample z A B S rank a q m e R ∧
      z.reg (di b)=gridDict n b ∧ z.reg (pay b)=gridPay n b ∧
      Grid z b q S (reprF A B b) rank := by
  have hm := hs.trans_le (sampleLength_le (by omega))
  have bounds := grid_bounds b hn hf ha src.ok.small hm hd
  have cfg : Config P A B S rank b a q (gridDict n b) (gridPay n b) (n^13) (n^14) m e R :=
    ⟨hn,hf,ha,hd,fit,hm,bounds.room,bounds.sep,bounds.fw,src.sorted b,src.pad⟩
  obtain ⟨t,ht,v,ev,mv,sv,r54,r56,r60,r64,r65,rd,rp⟩ :=
    gridSetup_correct P X Y tape s b hn hf src.ok.base (src.r80.trans_le hm)
  have aux : Aux v A B a q (gridDict n b) (gridPay n b) (n^13) (n^14) m e R :=
    ⟨src.ok.move (fun _ _ => congrFun mv _) (fun j hj => sv j (by omega)),
      fun j hj => (congrFun mv _).trans (src.arr j hj),fun j hj =>
      (congrFun mv _).trans (src.ranks _ hj),r54,r56,r60,r64,r65.trans src.r80⟩
  obtain ⟨l,hl,z,ez,sz,frame,dict,pl⟩ := cfg.loop prep X Y (dropTape tape t) aux pos
    (fun j hj => (congrFun mv _).trans (blank j hj))
  have low := bounds.start
  have ids := bounds.ids
  have rp' := bounds.rank
  have sep := bounds.sep
  have le := bounds.end_lt
  have end70 : n^(if b then 67 else 65) ≤ n^70 :=
    Nat.pow_le_pow_right (by omega) (by cases b <;> decide)
  have sd := (sz (di b) (by unfold di; split <;> omega)).trans rd
  have sp := (sz (pay b) (by unfold pay; split <;> omega)).trans rp
  have mem (j : ℕ) (hj : j<gridDict n b ∨ n^(if b then 67 else 65) ≤ j) :=
    (frame j (by omega)).trans (congrFun mv j)
  have keep : Preserve s z b := fun j hj => (sz j (by omega)).trans (sv j hj)
  have cost := sample_cost hn hs
  refine ⟨t+l,by omega,z,.seq ev ez,keep,mem,?_,sd,sp,?_⟩
  · have idx := bounds.room.index.1
    exact ⟨src.ok.move (fun j hj => mem j (by omega)) (fun j hj => keep j (by omega)),
      (keep 80 (by unfold di pay; split <;> omega)).trans src.r80,src.sorted,src.pad,
      fun j hj => (mem _ (by omega)).trans (src.arr j hj),
      fun j hj => (mem _ (by omega)).trans (src.ranks j hj)⟩
  · refine ⟨by omega,by omega,by omega,by omega,?_,?_⟩
    · rw [sd]; exact dict
    · rw [sp]; exact pl

end XYSort.RAM.Endpt.Build
end

-- Solutions.EdgePrevious
section
namespace XYSort.RAM.Endpt.Build.ProbeEdge
open WT MS Trie
variable {n a q w m i j src dst : ℕ} {A B : Fin n → ℕ} {e : ℕ → Cell n}
  {P : Program} {s z : Data}
  (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
def Change (s z : Data) (dst : ℕ) :=
  z.mem=s.mem ∧ ∀ j, j<2 ∨ j=9 ∨ 40≤j ∧ j≠53 ∧ j≠61 ∧ j≠62 ∧ j≠68 ∧ j≠dst →
    z.reg j=s.reg j

def previous (b : Bool) (src dst : ℕ) : Cmd :=
  .ifLE src 9 (.const dst 0)
    (.seq (.bin 68 .sub src 1) (.seq (otherLcp b) (.bin dst .add 2 9)))

theorem previous_correct (g : Setup P s a q w m A B e) (atI : Here s e i)
    (b : Bool) (le : j ≤ m) (reg : s.reg src=j) (hd : 40≤dst) :
    ∃ t ≤ 1000*ell n+8, ∃ z, Exec P X Y tape (previous b src dst) s t z ∧
      Change s z dst ∧ z.reg dst =
        (if j=0 then 0 else lcp (modelBits n+3) (key A B b (e i)) (key A B b (e (j-1)))) := by
  have base := g.ok.base
  have room := g.room.1
  have bound := g.bound
  have z9 := base.2.2
  by_cases hz : j=0
  · refine ⟨2,by omega,_,.ifTrue (by omega) (.prim _),⟨rfl,fun _ _ => if_neg (by omega)⟩,?_⟩
    simp [Prim.eval,Data.write,hz]
  let v := s.write (radix P n) 68 (s.reg src+radix P n-s.reg 1)
  have init : Exec P X Y (dropTape tape 1) (.bin 68 .sub src 1) s 1 v := .prim _
  have kv : Quiet s v := ⟨rfl,fun _ _ => if_neg (by omega)⟩
  have v68 : v.reg 68=j-1 := by
    change (s.reg src+radix P n-s.reg 1)%radix P n=_
    rw [reg,base.2.1,show j+radix P n-1=j-1+radix P n by omega,Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  let w' := dropTape (dropTape tape 1) 1
  obtain ⟨t,ht,u,act,ku,out⟩ :=
    lcpOther X Y w' (g.move kv.same) (atI.move kv) b (by omega) v68
  have k := kv.trans ku
  have small : u.reg 2 < radix P n := by
    rw [out]
    exact (lcp_le _ _ _).trans_lt (by have := g.hd;omega)
  refine ⟨1+(1+(t+1))+1,by omega,_,.ifFalse (by omega) (.seq init (.seq act (.prim _))),
    ⟨k.1,fun l hl => Eq.trans (if_neg (by omega)) (k.2 l (by omega))⟩,?_⟩
  simp only [Prim.eval,Data.write,Op.eval,if_true,if_neg hz,
    (k.2 9 (by decide)).trans z9,add_zero,Nat.mod_eq_of_lt small]
  exact out

theorem readAnchor (g : Setup P s a q w m A B e) (hi : i<m) (atI : s.reg 63=i) :
    ∃ z, Exec P X Y tape (straight anchorOps) s 4 z ∧ PrepSame s z ∧ Here z e i := by
  have := g.room.1
  have h := g.fw
  have h₁ := (e i).1.isLt.trans (input_fits P)
  have h₂ := (e i).2.isLt.trans (input_fits P)
  have hid : (indexCell n (e i)).val < radix P n :=
    (indexCell n (e i)).isLt.trans (by omega)
  refine ⟨_,straight_exec P X Y anchorOps tape s,⟨rfl,?_⟩,⟨?_,?_,atI⟩⟩
  · intro k hk
    simp only [anchorOps,calculate,Prim.eval,Data.write,if_false,show k ≠ 2 by omega,
      show k ≠ 51 by omega,show k ≠ 52 by omega]
  all_goals
    simp (config := {decide := true}) only [anchorOps,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,g.r64,atI,g.ok.base.1,Nat.mod_eq_of_lt (show w+i<radix P n by omega),
      g.arr i hi,Nat.mod_eq_of_lt hid,indexCell_div,indexCell_rem,Nat.mod_eq_of_lt h₁,
      Nat.mod_eq_of_lt h₂]

theorem depth_correct (g : Setup P s a q w m A B e) (atI : Here s e i)
    (b leaf : Bool) (hi : i<m) :
    let v := key A B b ∘ e
    let D := modelBits n+3
    let r := edgeDepth v D i leaf
    ∃ t ≤ 1000*ell n+8, ∃ z, Exec P X Y tape (depthCmd b leaf) s t z ∧ PrepSame s z ∧
      Here z e i ∧ z.reg 55=r ∧ Anchor v D i r := by
  intro v D r
  cases leaf
  · obtain ⟨t,ht,z,run,k,depth⟩ := previous_correct X Y tape g atI b hi.le atI.pos
      (by decide : 40≤55)
    have eq : z.reg 55=edgeDepth v D i false := by
      rw [depth,lcp_symm]
      rfl
    refine ⟨t,ht,z,run,⟨k.1,fun l hl => k.2 l (by omega)⟩,⟨(k.2 51 (by decide)).trans atI.row,
      (k.2 52 (by decide)).trans atI.col,(k.2 63 (by decide)).trans atI.pos⟩,eq,?_⟩
    change Anchor v D i (edgeDepth v D i false)
    by_cases iz : i=0
    · exact .inl ⟨iz,by simp [edgeDepth,iz]⟩
    · exact .inr (.inr ⟨by omega,by simp [edgeDepth,iz]⟩)
  · have fit : D < radix P n := g.hd.trans_lt (by have := g.room.1;omega)
    refine ⟨1,by omega,_,.prim _,⟨rfl,fun _ _ => if_neg (by omega)⟩,
      ⟨atI.row,atI.col,atI.pos⟩,?_,.inr (.inl rfl)⟩
    change (s.reg 47+s.reg 9)%radix P n=D
    rw [g.ok.r47,g.ok.base.2.2,add_zero,Nat.mod_eq_of_lt fit]

end XYSort.RAM.Endpt.Build.ProbeEdge
end

-- Solutions.EdgeLow
section
namespace XYSort.RAM.Endpt.Build.ProbeEdge
open WT MS Trie
variable {n a q w m i l h r : ℕ} {A B : Fin n → ℕ} {e : ℕ → Cell n}
  {P : Program} {s z u : Data}
  (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
theorem Change.step (k : Change s z 58) (k' : Change z u 58) : Change s u 58 :=
  ⟨k'.1.trans k.1,fun j hj => (k'.2 j hj).trans (k.2 j hj)⟩

theorem Change.same58 (k : Change s z 58) : PrepSame s z :=
  ⟨k.1,fun j hj => k.2 j (by omega)⟩

private theorem right_correct (g : Setup P s a q w m A B e) (atI : Here s e i)
    (b : Bool) (hh : h ≤ m) (r59 : s.reg 59=h) :
    ∃ t ≤ 1000*ell n+7, ∃ z, Exec P X Y tape (rightLow b) s t z ∧ Quiet s z ∧
      z.reg 2 = (if h=m then 0 else lcp (modelBits n+3) (key A B b (e i)) (key A B b (e h))) := by
  have r65 := g.r65
  by_cases eq : h=m
  · refine ⟨2,by omega,_,.ifTrue (by omega) (.prim _),⟨rfl,fun _ _ => if_neg (by omega)⟩,?_⟩
    simp [Prim.eval,Data.write,eq]
  let v := s.write (radix P n) 68 (s.reg 59+s.reg 9)
  have save : Exec P X Y (dropTape tape 1) (.bin 68 .add 59 9) s 1 v := .prim _
  have k : Quiet s v := ⟨rfl,fun _ _ => if_neg (by omega)⟩
  have v68 : v.reg 68=h := by
    have room := g.room.1
    have bound := g.bound
    simp [v,Data.write,r59,g.ok.base.2.2,Nat.mod_eq_of_lt (show h<radix P n by omega)]
  obtain ⟨t,ht,z,run,kz,res⟩ := lcpOther X Y (dropTape (dropTape tape 1) 1)
    (g.move k.same) (atI.move k) b (by omega) v68
  rw [if_neg eq]
  exact ⟨1+(1+t)+1,by omega,z,.ifFalse (by omega) (.seq save run),k.trans kz,res⟩

private theorem larger_correct (one : s.reg 1=1)
    (fit : max (s.reg 58) (s.reg 2)+1<radix P n) :
    ∃ t ≤ 3, ∃ z, Exec P X Y tape (.ifLE 58 2 (.bin 53 .add 2 1) (.bin 53 .add 58 1)) s t z ∧
      Quiet s z ∧ z.reg 53=max (s.reg 58) (s.reg 2)+1 := by
  by_cases le : s.reg 58 ≤ s.reg 2
  · rw [max_eq_right le] at fit ⊢
    refine ⟨2,by decide,_,.ifTrue le (.prim _),⟨rfl,fun _ _ => if_neg (by omega)⟩,?_⟩
    simp [Prim.eval,Data.write,Op.eval,one,Nat.mod_eq_of_lt fit]
  · rw [max_eq_left (by omega : s.reg 2 ≤ s.reg 58)] at fit ⊢
    refine ⟨3,le_rfl,_,.ifFalse le (.prim _),⟨rfl,fun _ _ => if_neg (by omega)⟩,?_⟩
    simp [Prim.eval,Data.write,Op.eval,one,Nat.mod_eq_of_lt fit]

theorem low_correct (g : Setup P s a q w m A B e) (atI : Here s e i)
    (b : Bool) (hi : i<m) (hl : l ≤ m) (hh : h ≤ m)
    (r55 : s.reg 55=r) (r57 : s.reg 57=l) (r59 : s.reg 59=h) :
    ∃ t ≤ 2000*ell n+21, ∃ z, Exec P X Y tape (lowCmd b) s t z ∧ Change s z 58 ∧
      z.reg 58=(if r=0 then m else i) ∧
      z.reg 53=edgeLow (key A B b ∘ e) m (modelBits n+3) r i l h := by
  have room := g.room.1
  have bound := g.bound
  have hd := g.hd
  have zero := g.ok.base.2.2
  by_cases root : r=0
  · refine ⟨3,by omega,_,.ifTrue (by omega) (.seq (.prim _) (.prim _)),⟨rfl,?_⟩,?_⟩
    · intro k hk
      simp only [Prim.eval,Data.write,if_neg (show k≠53 by omega),if_neg (show k≠58 by omega)]
    simp [Prim.eval,Data.write,Op.eval,g.r65,zero,Nat.mod_eq_of_lt (show m<radix P n by omega),
      edgeLow,root]
  obtain ⟨t,ht,v,pre,kv,vl⟩ := previous_correct X Y (dropTape tape 1) g atI b hl r57
    (by decide : 40≤58)
  have ev : Exec P X Y (dropTape tape 1) (leftLow b) s t v := pre
  have vg := g.move kv.same58
  have vh : Here v e i := ⟨(kv.2 51 (by decide)).trans atI.row,(kv.2 52 (by decide)).trans atI.col,
    (kv.2 63 (by decide)).trans atI.pos⟩
  let t₁ := dropTape (dropTape tape 1) t
  obtain ⟨u,hu,y,ey,ky,yr⟩ := right_correct X Y t₁ vg vh b hh ((kv.2 59 (by decide)).trans r59)
  have yl := (ky.2 58 (by decide)).trans vl
  have small : max (y.reg 58) (y.reg 2)+1 < radix P n := by
    have ll := lcp_le (modelBits n+3) (key A B b (e i)) (key A B b (e (l-1)))
    have rr := lcp_le (modelBits n+3) (key A B b (e i)) (key A B b (e h))
    rw [yl,yr]
    split_ifs <;> omega
  obtain ⟨t',ht',z,ez,kz,res⟩ := larger_correct X Y (dropTape t₁ u)
    (vg.move ky.same).ok.base.2.1 small
  have k := ky.trans kz
  have z63 := (k.2 63 (by decide)).trans vh.pos
  have z9 := (vg.move k.same).ok.base.2.2
  refine ⟨1+(t+(u+(t'+1)))+1,by omega,_,
    .ifFalse (by omega) (.seq ev (.seq ey (.seq ez (.prim _)))),kv.step ⟨k.1,?_⟩,?_,?_⟩
  · intro j hj
    exact Eq.trans (if_neg (by omega)) (k.2 j (by omega))
  · simp [Prim.eval,Data.write,Op.eval,z63,z9,Nat.mod_eq_of_lt (show i<radix P n by omega),root]
  · change z.reg 53 = _
    rw [res,yl,yr,edgeLow,if_neg root]
    rfl

end XYSort.RAM.Endpt.Build.ProbeEdge
end

-- Solutions.EdgeCutStep
section
namespace XYSort.RAM.Endpt.Build.ProbeEdge
open WT MS Trie
variable {n a q w m i j r lo hi cut : ℕ} {A B : Fin n → ℕ} {e : ℕ → Cell n}
  {P : Program} {s z : Data}
  (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
private theorem choose_correct {yes no : Cmd} {F : Data → Prop}
    (hy : s.reg 3=s.reg 2 → ∀ w, ∃ u ≤ 2, ∃ v, Exec P X Y w yes s u v ∧ F v)
    (hn : s.reg 3≠s.reg 2 → ∀ w, ∃ u ≤ 2, ∃ v, Exec P X Y w no s u v ∧ F v) :
    ∃ t ≤ 5, ∃ v, Exec P X Y tape (choose yes no) s t v ∧ F v := by
  by_cases l : s.reg 3 ≤ s.reg 2
  · by_cases k : s.reg 2 ≤ s.reg 3
    · obtain ⟨u,hu,v,run,good⟩ := hy (by omega) (dropTape (dropTape tape 1) 1)
      exact ⟨1+(1+u),by omega,v,.ifTrue l (.ifTrue k run),good⟩
    · obtain ⟨u,hu,v,run,good⟩ := hn (by omega) (dropTape (dropTape tape 1) 1)
      exact ⟨1+(1+u+1),by omega,v,.ifTrue l (.ifFalse k run),good⟩
  obtain ⟨u,hu,v,run,good⟩ := hn (by omega) (dropTape tape 1)
  exact ⟨1+u+1,by omega,v,.ifFalse l run,good⟩

private theorem change_correct (right : Bool) (base : Base n s) (fit : j+2 < radix P n)
    (r38 : s.reg 38=lo+1) (r39 : s.reg 39=hi) (r68 : s.reg 68=j)
    (same : s.reg 3=s.reg 2 ↔ if right then j<cut else cut ≤ j) :
    ∃ t ≤ 5, ∃ v, Exec P X Y tape (changeCut right) s t v ∧ Quiet s v ∧
      v.reg 38=(if j<cut then j+1 else lo)+1 ∧ v.reg 39=(if j<cut then hi else j) := by
  let F (v : Data) := Quiet s v ∧ v.reg 38=(if j<cut then j+1 else lo)+1 ∧
    v.reg 39=(if j<cut then hi else j)
  have go (h : j<cut) (w : ℕ → Fin (radix P n)) :
      ∃ u ≤ 2, ∃ v, Exec P X Y w advanceCut s u v ∧ F v := by
    refine ⟨2,le_rfl,_,.seq (.prim _) (.prim _),⟨rfl,?_⟩,?_,by rw [if_pos h];exact r39⟩
    · intro k hk
      simp only [Prim.eval,Data.write,if_neg (show k≠38 by omega)]
    simp (config := {decide:=true}) only [Prim.eval,Data.write,Op.eval,if_true,if_false,
      base.2.1,r68,if_pos h,Nat.mod_eq_of_lt (show j+1<radix P n by omega),Nat.mod_eq_of_lt fit]
  have stop (h : ¬j<cut) (w : ℕ → Fin (radix P n)) :
      ∃ u ≤ 2, ∃ v, Exec P X Y w reduceCut s u v ∧ F v := by
    refine ⟨1,by decide,_,.prim _,⟨rfl,fun _ _ => if_neg (by omega)⟩,by rw [if_neg h];exact r38,?_⟩
    simp [Prim.eval,Data.write,Op.eval,r68,base.2.2,if_neg h,Nat.mod_eq_of_lt (show j<radix P n by omega)]
  cases right
  · simp only [Bool.false_eq_true,if_false] at same
    exact choose_correct X Y tape (F:=F) (fun eq => stop (by omega)) (fun eq => go (by omega))
  · simp only [if_true] at same
    exact choose_correct X Y tape (F:=F) (fun eq => go (by omega)) (fun eq => stop (by omega))

private theorem mid_correct (g : Setup P s a q w m A B e)
    (bounds : lo<hi) (hm : hi ≤ m) (rd : r ≤ modelBits n+3)
    (r38 : s.reg 38=lo+1) (r39 : s.reg 39=hi) (r55 : s.reg 55=r) :
    ∃ z, Exec P X Y tape (straight midpoint) s 5 z ∧ Quiet s z ∧
      z.reg 38=lo+1 ∧ z.reg 39=hi ∧ z.reg 53=r ∧ z.reg 68=(lo+hi)/2 := by
  have room := g.room.1
  have hm' := g.bound
  have hd := g.hd
  have dec : (lo+1+radix P n-1)%radix P n=lo := by
    rw [show lo+1+radix P n-1=lo+radix P n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  refine ⟨_,straight_exec P X Y midpoint tape s,⟨rfl,?_⟩,r38,r39,?_⟩
  · intro k hk
    simp only [midpoint,calculate,Prim.eval,Data.write,if_false,show k≠2 by omega,
      show k≠53 by omega,show k≠68 by omega]
  simp (config := {decide:=true}) only [midpoint,calculate,Prim.eval,Data.write,Op.eval,
    if_false,if_true,g.ok.base.2.1,g.ok.base.2.2,r38,r39,r55,dec,add_zero,
    Nat.mod_eq_of_lt (show lo+hi<radix P n by omega),Nat.mod_eq_of_lt (show 2<radix P n by omega),
    Nat.mod_eq_of_lt (show (lo+hi)/2<radix P n by omega),Nat.mod_eq_of_lt (show r<radix P n by omega),and_self]

theorem body_correct (g : Setup P s a q w m A B e) (atI : Here s e i)
    (b right : Bool) (bounds : lo<hi) (hm : hi ≤ m) (rd : r ≤ modelBits n+3)
    (r38 : s.reg 38=lo+1) (r39 : s.reg 39=hi) (r55 : s.reg 55=r)
    (test : r ≤ lcp (modelBits n+3) (key A B b (e i)) (key A B b (e ((lo+hi)/2))) ↔
      if right then (lo+hi)/2<cut else cut ≤ (lo+hi)/2) :
    let j := (lo+hi)/2
    ∃ t ≤ 352, ∃ z, Exec P X Y tape (cutBody b right) s t z ∧ Quiet s z ∧
      z.reg 38=(if j<cut then j+1 else lo)+1 ∧ z.reg 39=(if j<cut then hi else j) := by
  intro j
  have room := g.room
  have size := g.bound
  obtain ⟨v,init,kv,v38,v39,v53,v68⟩ := mid_correct X Y tape g bounds hm rd r38 r39 r55
  let t₁ := dropTape tape 5
  obtain ⟨u,load,ku,u38,u39,u53,u68,u61,u62⟩ :=
    readOther X Y t₁ (g.move kv.same) (j:=j) (by unfold j;omega) v68
  have k := kv.trans ku
  have hu := atI.move k
  let t₂ := dropTape t₁ 4
  obtain ⟨t,ht,z,run,kz,z38,z39,_,z3,z2⟩ :=
    PairQuery.compareAt_correct (g.move k.same).ok P X Y t₂ g.hn g.hf g.ha b (e i) (e j) r
      rd hu.row hu.col (u53.trans v53) u61 u62 (by omega)
  have eq : z.reg 3=z.reg 2 ↔ if right then j<cut else cut ≤ j := by
    rw [z3,z2]
    exact (PairQuery.same_prefix g.ok g.fit b (e i) (e j) r rd).trans test
  have k' := k.trans (show Quiet u z from ⟨kz.1,fun l h => kz.2 l (by omega)⟩)
  obtain ⟨t',ht',o,adj,ko,res⟩ :=
    change_correct X Y (dropTape t₂ t) right (g.move k'.same).ok.base (j:=j)
      (by unfold j;omega) (z38.trans (u38.trans v38)) (z39.trans (u39.trans v39))
      ((kz.2 68 (by decide)).trans u68) eq
  exact ⟨5+(4+(t+t')),by omega,o,.seq init (.seq load (.seq run adj)),k'.trans ko,res⟩

end XYSort.RAM.Endpt.Build.ProbeEdge
end

-- Solutions.EdgeCuts
section
namespace XYSort.RAM.Endpt.Build.ProbeEdge
open WT MS Trie
variable {n a q w m i r lo hi cut l h : ℕ} {A B : Fin n → ℕ} {e : ℕ → Cell n}
  {P : Program} {s z : Data}
  (X Y : Fin n → ℝ)
private theorem loop_correct (b right : Bool) (rd : r ≤ modelBits n+3)
    (fuel : ℕ) (tape : ℕ → Fin (radix P n)) (s : Data) (lo hi : ℕ)
    (g : Setup P s a q w m A B e) (atI : Here s e i)
    (r38 : s.reg 38=lo+1) (r39 : s.reg 39=hi) (r55 : s.reg 55=r)
    (low : lo≤cut) (up : cut≤hi) (hm : hi ≤ m) (len : hi-lo+1≤2^fuel)
    (test : ∀ j, lo ≤ j → j < hi →
      (r ≤ lcp (modelBits n+3) (key A B b (e i)) (key A B b (e j)) ↔
        if right then j<cut else cut ≤ j)) :
    ∃ t ≤ 354*fuel+2, ∃ z, Exec P X Y tape (cutLoop b right) s t z ∧ Quiet s z ∧ z.reg 39=cut := by
  induction fuel generalizing tape s lo hi with
  | zero =>
    rw [pow_zero] at len
    exact ⟨2,by omega,s,.whileFalse (by omega),⟨rfl,fun _ _ => rfl⟩,by omega⟩
  | succ fuel ih =>
    by_cases more : lo<hi
    · rw [pow_succ] at len
      let j := (lo+hi)/2
      have range : lo ≤ j ∧ j<hi := by unfold j; omega
      obtain ⟨t,ht,v,run,kv,v38,v39⟩ :=
        body_correct X Y (dropTape tape 1) g atI b right more hm rd r38 r39 r55
          (test j range.1 range.2)
      let L := if j<cut then j+1 else lo
      let H := if j<cut then hi else j
      have incl : lo ≤ L ∧ L ≤ cut ∧ cut ≤ H ∧ H ≤ hi := by
        unfold L H; split <;> omega
      have small : H-L+1≤2^fuel := by unfold H L j; split <;> omega
      obtain ⟨u,hu,z,tail,kz,out⟩ := ih (dropTape tape (1+t+1)) v L H (g.move kv.same)
        (atI.move kv) v38 v39 ((kv.2 55 (by decide)).trans r55)
        (by omega) (by omega) (by omega) small (fun j hj hj' => test j (by omega) (by omega))
      exact ⟨1+t+1+u,by omega,z,.whileTrue (by omega) run tail,kv.trans kz,out⟩
    · exact ⟨2,by omega,s,.whileFalse (by omega),⟨rfl,fun _ _ => rfl⟩,by omega⟩

variable (tape : ℕ → Fin (radix P n))
private theorem start_cut (right : Bool) (g : Setup P s a q w m A B e)
    (atI : Here s e i) (im : i<m) :
    ∃ z, Exec P X Y tape (straight (initCut right)) s 2 z ∧ Quiet s z ∧
      z.reg 38=(if right then i else 0)+1 ∧ z.reg 39=(if right then m else i) := by
  have room := g.room
  have bound := g.bound
  cases right <;> refine ⟨_,straight_exec P X Y (initCut _) tape s,⟨rfl,?_⟩,?_⟩
  all_goals
    first
    | intro k hk
      simp only [initCut,Bool.false_eq_true,if_true,if_false,calculate,Prim.eval,Data.write,
        show k≠38 by omega,show k≠39 by omega]
    | simp (config := {decide:=true}) only [initCut,calculate,Prim.eval,Data.write,Op.eval,
        if_false,if_true,g.ok.base.2.1,g.ok.base.2.2,atI.pos,g.r65,add_zero,zero_add,
        Nat.mod_eq_of_lt (show i<radix P n by omega),Nat.mod_eq_of_lt (show 1<radix P n by omega),
        Nat.mod_eq_of_lt (show i+1<radix P n by omega),Nat.mod_eq_of_lt (show m<radix P n by omega),and_self]

theorem one_cut (b right : Bool) (g : Setup P s a q w m A B e) (atI : Here s e i)
    (im : i<m) (rd : r ≤ modelBits n+3) (r55 : s.reg 55=r)
    (cs : Cuts (key A B b ∘ e) m (modelBits n+3) r (key A B b (e i)) l h) :
    let result := if right then h else l
    let dst := if right then 59 else 57
    ∃ t ≤ 708*ell n+5, ∃ z, Exec P X Y tape (cutCmd b right) s t z ∧ PrepSame s z ∧
      z.reg dst=result ∧ Here z e i ∧ z.reg 55=r ∧ z.reg 57=(if right then s.reg 57 else l) := by
  intro result dst
  let L := if right then i else 0
  let H := if right then m else i
  have matchI := (cs.match_iff im).mp rfl
  have hm := cs.end_le
  have bounds : L ≤ result ∧ result ≤ H ∧ H ≤ m := by
    unfold L result H; split <;> omega
  have test (j) (jl : L≤j) (jh : j<H) :
      r ≤ lcp (modelBits n+3) (key A B b (e i)) (key A B b (e j)) ↔
        if right then j<result else result ≤ j := by
    have iff : r ≤ lcp (modelBits n+3) (key A B b (e i)) (key A B b (e j)) ↔
        l ≤ j ∧ j < h := by
      have eq := PairQuery.same_prefix g.ok g.fit b (e i) (e j) r rd
      dsimp only at eq
      rw [←eq]
      rw [g.ok.exactKeys b r rd (e i) (e j),eq_comm]
      have e' := cs.match_iff (show j<m by omega)
      cases b <;> exact e'
    rw [iff]
    unfold L at jl
    unfold H at jh
    unfold result
    split_ifs at * <;> omega
  have lim : H-L+1 ≤ 2^(2*ell n) := by
    have he : 2*n ≤ 2^(ell n) := Nat.le_pow_clog (by decide) _
    have hb := Nat.pow_le_pow_left he 2
    rw [mul_pow,←pow_mul,mul_comm (ell n)] at hb
    have := g.bound
    have := g.hn
    have := Nat.le_self_pow (by decide : 2≠0) n
    omega
  obtain ⟨a',init,ka,l38,l39⟩ := start_cut X Y tape right g atI im
  obtain ⟨t,ht,u,run,ku,u39⟩ :=
    loop_correct X Y b right rd (2*ell n) (dropTape tape 2) a' L H (g.move ka.same)
      (atI.move ka) l38 l39 ((ka.2 55 (by decide)).trans r55) bounds.1 bounds.2.1 bounds.2.2 lim test
  have k := ka.trans ku
  have ff : result < radix P n := by have := g.bound; have := g.room.1;omega
  let z := u.write (radix P n) dst (u.reg 39 + u.reg 9)
  have save : Exec P X Y (dropTape (dropTape tape 2) t) (.bin dst .add 39 9) u 1 z := .prim _
  have zz : z.reg dst=result := by
    simp [z,Data.write,u39,(g.move k.same).ok.base.2.2,Nat.mod_eq_of_lt ff]
  have other (j) (hj : j ≠ dst) : z.reg j=u.reg j := if_neg hj
  have dest : dst=59 ∨ dst=57 := by unfold dst;split <;> simp
  have hu := atI.move k
  refine ⟨2+(t+1),by omega,z,.seq init (.seq run save),k.same.trans ⟨rfl,
    fun j hj => other j (by omega)⟩,zz,⟨(other 51 (by omega)).trans hu.row,
    (other 52 (by omega)).trans hu.col,(other 63 (by omega)).trans hu.pos⟩,
    (other 55 (by omega)).trans ((k.2 55 (by decide)).trans r55),?_⟩
  cases right
  · exact zz
  · exact (other 57 (by decide)).trans (k.2 57 (by decide))

end XYSort.RAM.Endpt.Build.ProbeEdge
end

-- Solutions.EdgePrepare
section
namespace XYSort.RAM.Endpt.Build
open WT MS Trie ProbeEdge
set_option maxHeartbeats 900000 in
theorem prepare_correct : PrepareSpec prepareCmd := by
  intro n a q i m w d u p A B S e P X Y tape s b leaf hn hf ha hd fit ok bound fw hi arr
    r54 r56 r60 r63 r64 r65 D f r sorted
  have g : Setup P s a q w m A B e := ⟨hn,hf,ha,hd,fit,ok,bound,fw,arr,r64,r65⟩
  obtain ⟨v,init,kv,anchor⟩ := readAnchor X Y tape g hi r63
  let t₁ := dropTape tape 4
  obtain ⟨t,ht,y,depth,ky,here,y55,valid⟩ := depth_correct X Y t₁ (g.move kv) anchor b leaf hi
  have rd : r ≤ D := node_bound (sorted.anchor_node hi valid)
  obtain ⟨l,h,cuts⟩ := sorted.cuts_exist hi D r
  let t₂ := dropTape t₁ t
  have gy := (g.move kv).move ky
  obtain ⟨tL,hL,zL,left,kL,z57,hzL,z55,_⟩ := one_cut X Y t₂ b false gy here hi rd y55 cuts
  let t₃ := dropTape t₂ tL
  obtain ⟨tR,hR,zR,right,kR,z59,hzR,z55',z57'⟩ :=
    one_cut X Y t₃ b true (gy.move kL) hzL hi rd z55 cuts
  let t₄ := dropTape t₃ tR
  have order : l ≤ m := cuts.order.trans cuts.end_le
  obtain ⟨t₀,h₀,z,low,kz,z58,z53⟩ :=
    low_correct X Y t₄ ((gy.move kL).move kR) hzR b hi order cuts.end_le z55'
      (z57'.trans z57) z59
  have k := (((kv.trans ky).trans kL).trans kR).trans kz.same58
  have he := (parameter_bounds (show 2≤n by omega)).1
  refine ⟨4+(t+(tL+(tR+t₀))),by omega,z,l,h,
    .seq init (.seq depth (.seq left (.seq right low))),k,valid,cuts,?_,z53⟩
  exact ⟨(kz.2 51 (by decide)).trans hzR.row,(kz.2 52 (by decide)).trans hzR.col,
    (k.2 54 (by decide)).trans r54,(kz.2 55 (by decide)).trans z55',
    (k.2 56 (by decide)).trans r56,(kz.2 57 (by decide)).trans (z57'.trans z57),
    z58,(kz.2 59 (by decide)).trans z59,(k.2 60 (by decide)).trans r60⟩

end XYSort.RAM.Endpt.Build
end

-- Solutions.BothGrids
section
namespace XYSort.RAM.Endpt.Build
open WT MS Trie Finset
variable {n a q m : ℕ} {s z : Data} {S : Finset (Cell n)}
  {e : ℕ → Cell n} {R : ℕ → ℕ} {A B : Fin n → ℕ} {b : Bool}
  {P : Program} {rank f : Cell n → ℕ}
theorem grids_safe : ClockSafe grids :=
  Bool.and_eq_true_iff.mpr ⟨putGrid_safe false,putGrid_safe true⟩

theorem grids_det : ClockDeterministic grids :=
  Bool.and_eq_true_iff.mpr ⟨putGrid_det false,putGrid_det true⟩

theorem copy_grid {top : ℕ} (pos : 0<q) (g : Grid s b q S f rank) (rd : z.reg (di b)=s.reg (di b))
    (rp : z.reg (pay b)=s.reg (pay b))
    (sep : s.reg (di b)+(modelBits n+3+1)*q ≤ s.reg (pay b))
    (endp : s.reg (pay b)+13*((modelBits n+3+1)*q)<top)
    (mem : ∀ j<top, z.mem j=s.mem j) : Grid z b q S f rank := by
  refine ⟨by rw [rd]; exact g.loD,by rw [rd]; exact g.hiD,
    by rw [rp]; exact g.loP,by rw [rp]; exact g.hiP,?_,?_⟩
  · rw [rd]; intro k hk c hc
    have bound := index_last hk hc
    exact (mem (s.reg (di b)+k*q+c) (by omega)).trans (g.dict k hk c hc)
  · rw [rp]; intro k hk v r hit
    obtain ⟨x,hx,node,entry,last,words⟩ := g.payload _ hk _ _ hit
    have lim := record_bound (base:=s.reg (pay b)) (v:=v) hk pos
    refine ⟨x,hx,node,entry,(mem _ (by omega)).trans last,?_⟩
    intro j hj use
    exact (words _ hj use).move (fun i hi => mem _ (by unfold recordSlot; omega))

set_option maxHeartbeats 1400000 in
theorem grids_correct (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
    (hn : 120000000≤n) (hf : 70≤P.factor) (ha : a≤n^5) (hd : modelBits n+3≤n^2)
    (fit : ∀ y, sums A B y < 2^modelBits n) (hs : m=sampleLength n) (pos : 0<m)
    (src : SortedSample s A B S rank a q m e R) (blank : ∀ j, n^16 ≤ j → s.mem j=0) :
    ∃ t ≤ 340000*n^2, ∃ z, Exec P X Y tape grids s t z ∧
      (∀ j, j<2 ∨ j=9 ∨ 40≤j ∧ j≤50 ∨ j=80 ∨ j=81 ∨ j=82 → z.reg j=s.reg j) ∧
      (∀ j<n^13, z.mem j=s.mem j) ∧ WT.Ready z a q A B ∧
      ∀ b, Grid z b q S (reprF A B b) rank := by
  have hm := hs.trans_le (sampleLength_le (by omega))
  have room := grid_bounds false hn hf ha src.ok.small hm hd
  have addr : n^16 ≤ gridDict n false := Nat.pow_le_pow_right (by omega) (by decide)
  obtain ⟨t,ht,v,ev,rv,fv,sv,vd,vp,grid⟩ := putGrid_correct prepare_correct P X Y tape hn hf ha hd
    fit hs pos src false (fun j hj => blank j (addr.trans hj))
  have addr' : n^16 ≤ gridDict n true := Nat.pow_le_pow_right (by omega) (by decide)
  obtain ⟨u,hu,z,ez,rz,fz,sz,_,_,grid'⟩ := putGrid_correct prepare_correct P X Y (dropTape tape t)
    hn hf ha hd fit hs pos sv true (fun j hj => (fv j (Or.inr hj)).trans (blank _ (addr'.trans hj)))
  refine ⟨t+u,by omega,z,.seq ev ez,?_,?_,sz.ok,?_⟩
  · intro j hj
    exact (rz j (by simp [di,pay]; omega)).trans (rv j (by simp [di,pay]; omega))
  · intro j hj
    have lim : n^13≤n^16 := Nat.pow_le_pow_right (by omega) (by decide)
    exact (fz j (Or.inl (hj.trans_le (lim.trans addr')))).trans
      (fv j (Or.inl (hj.trans_le (lim.trans addr))))
  · intro b
    cases b
    · exact copy_grid (top:=gridDict n true) src.ok.pos grid (rz _ (by decide)) (rz _ (by decide))
        (by rw [vd,vp]; exact room.sep) (by rw [vp]; exact room.end_lt) (fun j hj => fz j (Or.inl hj))
    · exact grid'

end XYSort.RAM.Endpt.Build
end

-- Solutions.TreeGenCount
section
namespace XYSort.RAM.WT.TG
open MS Finset
def times (xs : List ℕ) (w c : ℕ) := (xs.filter fun x => x / w == c).length

theorem times_dyadic (xs : List ℕ) (nd : xs.Nodup) (j c : ℕ) :
    times xs (2^j) c = (xs.toFinset ∩ dyadicI j c).card := by
  unfold times
  rw [← List.toFinset_card_of_nodup (nd.filter _)]
  congr 1
  ext x
  simp only [List.mem_toFinset,List.mem_filter,beq_iff_eq,mem_inter,dyadicI,mem_Ico]
  have hp := Nat.two_pow_pos j
  have l := Nat.le_div_iff_mul_le hp (x:=c) (y:=x)
  have h := Nat.div_lt_iff_lt_mul hp (x:=x) (y:=c+1)
  apply and_congr_right; intro _; rw [← l, ← h]; omega

variable {n : ℕ} (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
private theorem countRead_correct (s : Data) (a i y w : ℕ)
    (fit : a+i < radix P n) (sm : y < radix P n)
    (one : s.reg 1 = 1) (r4 : s.reg 4 = i+1) (r8 : s.reg 8 = w) (r22 : s.reg 22 = a)
    (mem : s.mem (a+i) = y) :
    ∃ z, Exec P X Y tape (straight countRead) s 4 z ∧ Stable s z 3 ∧
      z.mem = s.mem ∧ z.reg 3 = y/w := by
  refine ⟨_,straight_exec P X Y countRead tape s,?_,rfl,?_⟩
  · intro j hj
    simp only [countRead,calculate,Prim.eval,Data.write,show j ≠ 3 by omega,
      show j ≠ 2 by omega,if_false]
  · have id : i+1+radix P n-1 = i+radix P n := by omega
    have fi : i < radix P n := by omega
    have fy := (Nat.div_le_self y w).trans_lt sm
    simp (config := {decide:=true}) only [countRead,calculate,Prim.eval,Data.write,Op.eval,
      if_false,if_true,one,r4,r8,r22,id,Nat.add_mod_right,Nat.mod_eq_of_lt fi,
      Nat.mod_eq_of_lt fit,mem,Nat.mod_eq_of_lt sm,Nat.mod_eq_of_lt fy]

private theorem countCheck_correct (s : Data) (y c v : ℕ)
    (fit : v+1 < radix P n) (one : s.reg 1 = 1) (r3 : s.reg 3=y)
    (r5 : s.reg 5=v) (r7 : s.reg 7=c) :
    ∃ t ≤ 4, ∃ z, Exec P X Y tape countCheck s t z ∧ z.mem = s.mem ∧
      (∀ j, j≠5 → z.reg j=s.reg j) ∧ z.reg 5 = if y=c then v+1 else v := by
  by_cases b : y ≤ c
  · by_cases a : c ≤ y
    · refine ⟨3,by decide,_,.ifTrue (by omega) (.ifTrue (by omega) (.prim _)),rfl,
        fun j h => if_neg h,?_⟩
      simp [Prim.eval,Data.write,Op.eval,one,r5,Nat.mod_eq_of_lt fit,show y=c by omega]
    · exact ⟨3,by decide,s,.ifTrue (by omega) (.ifFalse (by omega) .skip),rfl,
        fun _ _ => rfl,r5.trans (if_neg (by omega)).symm⟩
  exact ⟨2,by decide,s,.ifFalse (by omega) .skip,rfl,fun _ _ => rfl,
    r5.trans (if_neg (by omega)).symm⟩

theorem count_correct (s : Data) (a w c : ℕ) (xs : List ℕ)
    (fit : a+xs.length+1 < radix P n) (sm : ∀ y ∈ xs, y < radix P n)
    (one : s.reg 1=1) (r4 : s.reg 4=1) (r5 : s.reg 5=0) (r7 : s.reg 7=c)
    (r8 : s.reg 8=w) (r22 : s.reg 22=a) (r23 : s.reg 23=xs.length)
    (mem : Count.At s a xs) :
    ∃ t ≤ 11*xs.length+2, ∃ z, Exec P X Y tape countCmd s t z ∧
      Stable s z 5 ∧ z.mem=s.mem ∧ z.reg 5=times xs w c := by
  let I := fun i z => Stable s z 5 ∧ z.mem=s.mem ∧ z.reg 5=times (xs.take i) w c
  have start : I 0 s := ⟨fun _ _ => rfl,rfl,by simp [r5,times]⟩
  have step (i : ℕ) (hi : i < xs.length) (b : Data) (u : ℕ → Fin (radix P n))
      (h4 : b.reg 4 = 1+i) (h23 : b.reg 23=1+xs.length-1) (ho : b.reg 1=1)
      (inv : I i b) :
      ∃ t d, Exec P X Y u countBody b t d ∧ 0 ≤ t ∧ t ≤ 8 ∧
        d.reg 4 = 1+i ∧ d.reg 23=1+xs.length-1 ∧ d.reg 1=1 ∧
        I (i+1) (d.write (radix P n) 4 (1+i+1)) := by
    obtain ⟨bs,bm,bv⟩ := inv
    obtain ⟨v,ev,vs,vm,vy⟩ := countRead_correct P X Y u b a i xs[i] w
      (by omega) (sm _ (List.getElem_mem hi)) ho (by omega) ((bs 8 (by decide)).trans r8)
      ((bs 22 (by decide)).trans r22) (by rw [bm,mem i hi])
    have fv : times (xs.take i) w c + 1 < radix P n := by
      have h : times (xs.take i) w c ≤ (xs.take i).length := List.length_filter_le _ _
      rw [List.length_take] at h
      omega
    obtain ⟨t,ht,d,ed,dm,ds,dv⟩ := countCheck_correct P X Y (dropTape u 4) v (xs[i]/w) c
      (times (xs.take i) w c) fv ((vs 1 (by decide)).trans ho) vy
      ((vs 5 (by decide)).trans bv) ((vs 7 (by decide)).trans ((bs 7 (by decide)).trans r7))
    have keep (j : ℕ) (hj : j<2 ∨ j=9 ∨ 3<j ∧ j≠5) :
        d.reg j = b.reg j := (ds j (by omega)).trans (vs j (by omega))
    refine ⟨4+t,d,.seq ev ed,by omega,by omega,(keep 4 (by decide)).trans h4,
      (keep 23 (by decide)).trans h23,(keep 1 (by decide)).trans ho,?_,dm.trans (vm.trans bm),?_⟩
    · intro j hj
      simp only [Data.write,show j≠4 by omega,if_false]
      exact (keep j (by omega)).trans (bs j hj)
    · change d.reg 5=_
      rw [dv,List.take_succ_eq_append_getElem hi]
      unfold times
      rw [List.filter_append,List.length_append]
      by_cases h : xs[i]/w=c <;> simp [h]
  obtain ⟨t,z,ex,_,cost,_,_,_,stable,mz,endp⟩ := exec_range_bounds (cur:=4) (last:=23)
    (one:=1) (base:=1) (m:=xs.length) P X Y tape s countBody I (fun _ => 0) (fun _ => 8)
    (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) one start step
  rw [rangeCost_const] at cost
  rw [List.take_length] at endp
  exact ⟨t,cost,z,ex,stable,mz,endp⟩

end XYSort.RAM.WT.TG
end

-- Solutions.TreeGenChoice
section
namespace XYSort.RAM.WT.TG
open Finset Trie
def idx (xs : List ℕ) (k : ℕ) := xs[k%xs.length]?.getD 0

def score (D : ℕ) (xs : List ℕ) (k : ℕ) :=
  k/xs.length * (D+1) + idx xs k

def edgeL (xs : List ℕ) (k : ℕ) :=
  idx xs k / 2^(k/xs.length) * 2^(k/xs.length)

def edgeR (xs : List ℕ) (k : ℕ) :=
  edgeL xs k + 2^(k/xs.length)

def good (xs : List ℕ) (k : ℕ) :=
  idx xs k ∈ anchors xs.toFinset (k/xs.length)

variable {D W k j x : ℕ} {xs : List ℕ}
theorem idx_mem (hm : 0<xs.length) (k : ℕ) : idx xs k ∈ xs := by
  unfold idx
  rw [List.getElem?_eq_getElem (Nat.mod_lt k hm),Option.getD_some]
  exact List.getElem_mem _

theorem index_exists {x : ℕ} (hx : x ∈ xs) (j : ℕ) :
    ∃ k < (j+1)*xs.length, k/xs.length=j ∧ idx xs k=x := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
  have hm : 0<xs.length := by omega
  refine ⟨j*xs.length+i,by rw [Nat.succ_mul]; omega,?_,?_⟩
  · rw [Nat.add_comm,Nat.add_mul_div_right _ _ hm,Nat.div_eq_of_lt hi,Nat.zero_add]
  · unfold idx
    rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hi,
      List.getElem?_eq_getElem hi,Option.getD_some]

theorem score_lt (hm : 0 < xs.length) (bd : ∀ y∈xs, y ≤ D) (hk : k<W*xs.length) :
    score D xs k < W*(D+1) := by
  have h := Nat.mul_le_mul_right (D+1) (show k/xs.length+1 ≤ W from (Nat.div_lt_iff_lt_mul hm).mpr hk)
  rw [Nat.succ_mul] at h
  have := bd _ (idx_mem hm k)
  unfold score
  omega

theorem good_iff (nd : xs.Nodup) (hm : 0<xs.length) (k : ℕ) :
    good xs k ↔
      let w := 2^(k/xs.length)
      let v := times xs w (idx xs k/w)
      xs.length ≤ 3*v ∧ 3*v ≤ 2*xs.length := by
  simp only [good,anchors,mem_filter,List.mem_toFinset,idx_mem hm,true_and,
    times_dyadic _ nd,List.toFinset_card_of_nodup nd]

structure Best (D W : ℕ) (xs : List ℕ) (i b l r : ℕ) : Prop where
  origin : b = W*(D+1) ∨ ∃ k < i, good xs k ∧ b=score D xs k ∧ l=edgeL xs k ∧ r=edgeR xs k
  least : ∀ k < i, good xs k → b ≤ score D xs k

variable {b l r : ℕ}
theorem Best.init (D W : ℕ) (xs : List ℕ) (l r : ℕ) :
    Best D W xs 0 (W*(D+1)) l r := ⟨.inl rfl,by simp⟩

theorem Best.update (h : Best D W xs k b l r) (hg : good xs k) (hb : score D xs k ≤ b) :
    Best D W xs (k+1) (score D xs k) (edgeL xs k) (edgeR xs k) := by
  refine ⟨.inr ⟨k,by omega,hg,rfl,rfl,rfl⟩,?_⟩
  intro i hi hy
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi|rfl
  · exact hb.trans (h.least i hi hy)
  exact le_rfl

theorem Best.skip (h : Best D W xs k b l r) (hna : good xs k → b ≤ score D xs k) :
    Best D W xs (k+1) b l r := by
  refine ⟨?_,?_⟩
  · rcases h.origin with eq | ⟨u,hu,hy,eb,el,er⟩
    · exact .inl eq
    · exact .inr ⟨u,by omega,hy,eb,el,er⟩
  intro i hi hy
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi|rfl
  · exact h.least i hi hy
  exact hna hy

theorem split_lt {Q : Finset ℕ} (hq : 1<Q.card) (bd : ∀ y ∈ Q, y≤D) (hw : D<2^W) :
    splitLevel Q hq < W := by
  by_contra! h
  have wide := hw.trans_le (Nat.pow_le_pow_right (by decide : 0<2) h)
  obtain ⟨x,hx⟩ := splitLevel_ok Q hq
  obtain ⟨m,_,upper⟩ := mem_filter.mp hx
  rw [Nat.div_eq_of_lt ((bd _ m).trans_lt wide)] at upper
  have sub : Q ⊆ dyadicI (splitLevel Q hq) 0 := by
    intro y hy
    simpa [dyadicI] using (bd _ hy).trans_lt wide
  rw [inter_eq_left.mpr sub] at upper
  omega

theorem Best.finish (h : Best D W xs (W*xs.length) b l r)
    (big : 1<xs.toFinset.card) (bd : ∀ y ∈ xs, y≤D) (hw : D<2^W) :
    l=left D xs.toFinset ∧ r=stop D xs.toFinset := by
  let j := splitLevel xs.toFinset big
  let x := (anchors xs.toFinset j).min' (splitLevel_ok _ big)
  have jx : x ∈ anchors xs.toFinset j := min'_mem _ _
  have xmem : x ∈ xs := List.mem_toFinset.mp (mem_filter.mp jx).1
  have hm := List.length_pos_of_mem xmem
  have hj : j<W := split_lt big (fun y hy => bd y (List.mem_toFinset.mp hy)) hw
  obtain ⟨i,hi,ij,ix⟩ := index_exists xmem j
  have hwi := hi.trans_le (Nat.mul_le_mul_right xs.length (show j+1 ≤ W from hj))
  have hg : good xs i := by unfold good; rw [ij,ix]; exact jx
  have top := h.least i hwi hg
  have lt := top.trans_lt (score_lt hm bd hwi)
  obtain ⟨k,hk,valid,rfl,rfl,rfl⟩ := h.origin.resolve_left lt.ne
  have lo : j ≤ k/xs.length := Nat.find_min' (anchor_exists _ big) ⟨_,valid⟩
  unfold score at top
  rw [ij,ix] at top
  have kj : k/xs.length=j := by
    by_contra ne
    have le := Nat.mul_le_mul_right (D+1) (show j+1 ≤ k/xs.length by omega)
    rw [Nat.succ_mul] at le
    have := bd _ xmem
    omega
  rw [kj] at top
  unfold good at valid
  rw [kj] at valid
  have xmin : x ≤ idx xs k := min'_le _ _ valid
  have kx : idx xs k=x := by omega
  rw [left,stop,dif_pos big,dif_pos big,edgeR,edgeL,kj,kx,Nat.succ_mul]
  exact ⟨rfl,rfl⟩

end XYSort.RAM.WT.TG
end

-- Solutions.TreeGenProbe
section
namespace XYSort.RAM.WT.TG
open MS Finset
variable {n D W a k : ℕ} {xs : List ℕ}
  (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
structure Room (B D W a m : ℕ) : Prop where
  d : D+1+2^W < B
  mem : a+m+1 < B
  len : 3*m < B
  prod : W*m+1 < B
  key : W*(D+1) < B

theorem Room.mono {B m m' a' : ℕ} (cap : Room B D W a m) (hle : m' ≤ m)
    (ha : a'+m'+1 < B) : Room B D W a' m' :=
  ⟨cap.d,ha,by have := cap.len; omega,by have := cap.prod; have := Nat.mul_le_mul_left W hle; omega,cap.key⟩

theorem probe_read (cap : Room (radix P n) D W a xs.length)
    (hm : 0 < xs.length) (bd : ∀ y ∈ xs, y≤D)
    (hk : k < W*xs.length) (one : s.reg 1=1)
    (r14 : s.reg 14=D+1) (r18 : s.reg 18=1+k)
    (r22 : s.reg 22=a) (r23 : s.reg 23=xs.length)
    (mem : Count.At s a xs) :
    ∃ z, Exec P X Y tape (straight probeList) s 11 z ∧ Stable s z 11 ∧ z.mem=s.mem ∧
      z.reg 4=1 ∧ z.reg 5=0 ∧ z.reg 6=score D xs k ∧
      z.reg 7=idx xs k / 2^(k/xs.length) ∧ z.reg 8=2^(k/xs.length) := by
  have j := (Nat.div_lt_iff_lt_mul hm).mpr hk
  have i := Nat.mod_lt k hm
  have area := cap.mem
  have size := cap.d
  have p := Nat.two_pow_pos W
  have f1 : 1 < radix P n := by omega
  have fk : k < radix P n := by have := cap.prod; omega
  have fj := (Nat.div_le_self k xs.length).trans_lt fk
  have fi : k%xs.length < radix P n := by omega
  have fa : a+k%xs.length < radix P n := by omega
  have memi : s.mem (a+k%xs.length) = idx xs k := by
    rw [mem _ i,idx,List.getElem?_eq_getElem i,Option.getD_some]
  have fx := (bd _ (idx_mem hm k)).trans_lt (show D < radix P n by omega)
  have fw := (Nat.pow_le_pow_right (by decide : 0<2) j.le).trans_lt
    (show 2^W < radix P n by omega)
  have fc := (Nat.div_le_self (idx xs k) (2^(k/xs.length))).trans_lt fx
  have fs := (score_lt hm bd hk).trans cap.key
  unfold score at fs
  have fl : k/xs.length*(D+1) < radix P n := by omega
  have sub : 1+k+radix P n-1 = k+radix P n := by omega
  refine ⟨_,straight_exec P X Y probeList tape s,?_,rfl,?_⟩
  · intro j hj
    simp only [probeList,calculate,Prim.eval,Data.write,if_false,show j≠2 by omega,
      show j≠3 by omega,show j≠4 by omega,show j≠5 by omega,show j≠6 by omega,
      show j≠7 by omega,show j≠8 by omega,show j≠10 by omega,show j≠11 by omega]
  · simp (config := {decide:=true}) only [probeList,calculate,Prim.eval,Data.write,Op.eval,
      if_false,if_true,one,r14,r18,r22,r23,sub,Nat.add_mod_right,Nat.mod_eq_of_lt fk,
      Nat.mod_eq_of_lt fj,Nat.mod_eq_of_lt fi,Nat.mod_eq_of_lt fa,memi,Nat.mod_eq_of_lt fx,
      Nat.shiftLeft_eq,one_mul,Nat.mod_eq_of_lt fw,Nat.mod_eq_of_lt fc,Nat.mod_eq_of_lt fl,
      Nat.mod_eq_of_lt fs,Nat.mod_eq_of_lt f1,Nat.zero_mod,score,and_self]

theorem probe_take (cap : Room (radix P n) D W a xs.length)
    (hm : 0 < xs.length) (bd : ∀ y ∈ xs, y≤D)
    (hk : k < W*xs.length) (zero : s.reg 9=0)
    (r6 : s.reg 6=score D xs k) (r7 : s.reg 7=idx xs k / 2^(k/xs.length))
    (r8 : s.reg 8=2^(k/xs.length)) :
    ∃ z, Exec P X Y tape (straight takeList) s 3 z ∧ (∀ j, j<2 ∨ j=9 ∨ 11<j ∧ j<15 ∨ 17<j → z.reg j=s.reg j) ∧ z.mem=s.mem ∧
      z.reg 17=score D xs k ∧ z.reg 16=edgeL xs k ∧ z.reg 15=edgeR xs k := by
  have fs := (score_lt hm bd hk).trans cap.key
  have d := (bd _ (idx_mem hm k))
  have j := (Nat.div_lt_iff_lt_mul hm).mpr hk
  have wp := Nat.two_pow_pos W
  have w := Nat.pow_le_pow_right (by decide : 0<2) j.le
  have l := Nat.div_mul_le_self (idx xs k) (2^(k/xs.length))
  have fl : edgeL xs k < radix P n := by unfold edgeL; have := cap.d; omega
  have fr : edgeR xs k < radix P n := by unfold edgeR edgeL; have := cap.d; omega
  unfold edgeR edgeL at fr
  unfold edgeL at fl
  refine ⟨_,straight_exec P X Y takeList tape s,?_,rfl,?_⟩
  · intro j hj
    simp only [takeList,calculate,Prim.eval,Data.write,if_false,show j≠15 by omega,
      show j≠16 by omega,show j≠17 by omega]
  · simp (config := {decide:=true}) only [takeList,calculate,Prim.eval,Data.write,Op.eval,
      if_false,if_true,zero,r6,r7,r8,Nat.add_zero,Nat.mod_eq_of_lt fs,
      Nat.mod_eq_of_lt fl,Nat.mod_eq_of_lt fr,edgeR,edgeL,and_self]

theorem probe_test (cap : Room (radix P n) D W a xs.length)
    (hm : 0 < xs.length) (bd : ∀ y ∈ xs, y≤D) (nd : xs.Nodup)
    (hk : k < W*xs.length) (zero : s.reg 9=0)
    (r5 : s.reg 5=3*times xs (2^(k/xs.length)) (idx xs k / 2^(k/xs.length)))
    (r6 : s.reg 6=score D xs k) (r7 : s.reg 7=idx xs k / 2^(k/xs.length))
    (r8 : s.reg 8=2^(k/xs.length)) (r13 : s.reg 13=2*xs.length) (r23 : s.reg 23=xs.length)
    (best : Best D W xs k (s.reg 17) (s.reg 16) (s.reg 15)) :
    ∃ t ≤ 6, ∃ z, Exec P X Y tape testCmd s t z ∧ (∀ j, j<2 ∨ j=9 ∨ 11<j ∧ j<15 ∨ 17<j → z.reg j=s.reg j) ∧ z.mem=s.mem ∧
      Best D W xs (k+1) (z.reg 17) (z.reg 16) (z.reg 15) := by
  have g : good xs k ↔ s.reg 23 ≤ s.reg 5 ∧ s.reg 5 ≤ s.reg 13 := by
    rw [r23,r5,r13,good_iff nd hm]
  by_cases lo : s.reg 23 ≤ s.reg 5
  · by_cases hi : s.reg 5 ≤ s.reg 13
    · by_cases less : s.reg 6 ≤ s.reg 17
      · obtain ⟨z,ez,sz,mz,u,v,w⟩ := probe_take P X Y
          (dropTape (dropTape (dropTape tape 1) 1) 1) s cap hm bd hk zero r6 r7 r8
        refine ⟨6,by decide,z,.ifTrue lo (.ifTrue hi (.ifTrue less ez)),sz,mz,?_⟩
        rw [u,v,w]
        exact best.update (g.mpr ⟨lo,hi⟩) (r6 ▸ less)
      exact ⟨4,by decide,s,.ifTrue lo (.ifTrue hi (.ifFalse less .skip)),
        fun _ _ => rfl,rfl,best.skip (fun _ => by omega)⟩
    exact ⟨3,by decide,s,.ifTrue lo (.ifFalse hi .skip),
      fun _ _ => rfl,rfl,best.skip (fun h => (hi (g.mp h).2).elim)⟩
  exact ⟨2,by decide,s,.ifFalse lo .skip,
    fun _ _ => rfl,rfl,best.skip (fun h => (lo (g.mp h).1).elim)⟩

def Hold (s z : Data) := ∀ j, j<2 ∨ j=9 ∨ 11<j ∧ j<15 ∨ 17<j → z.reg j=s.reg j

set_option maxHeartbeats 800000 in
theorem probe_correct (cap : Room (radix P n) D W a xs.length)
    (hm : 0 < xs.length) (bd : ∀ y ∈ xs, y≤D) (nd : xs.Nodup)
    (hk : k < W*xs.length) (base : Base n s)
    (r12 : s.reg 12=3) (r13 : s.reg 13=2*xs.length)
    (r14 : s.reg 14=D+1) (r18 : s.reg 18=1+k)
    (r22 : s.reg 22=a) (r23 : s.reg 23=xs.length)
    (mem : Count.At s a xs)
    (best : Best D W xs k (s.reg 17) (s.reg 16) (s.reg 15)) :
    ∃ t ≤ 11*xs.length+20, ∃ z, Exec P X Y tape probeCmd s t z ∧ Hold s z ∧ z.mem=s.mem ∧
      Best D W xs (k+1) (z.reg 17) (z.reg 16) (z.reg 15) := by
  obtain ⟨v,ev,sv,mv,v4,v5,v6,v7,v8⟩ := probe_read P X Y tape s cap hm bd hk base.2.1
    r14 r18 r22 r23 mem
  have sm (y : ℕ) (hy : y∈xs) : y < radix P n := by have := cap.d; have := bd _ hy; have := Nat.two_pow_pos W; omega
  have vm : Count.At v a xs := by intro i hi; rw [mv,mem i hi]
  obtain ⟨t,ht,d,ed,sd,md,d5⟩ := count_correct P X Y (dropTape tape 11) v a _ _ xs cap.mem sm
    ((sv 1 (by decide)).trans base.2.1) v4 v5 v7 v8
    ((sv 22 (by decide)).trans r22) ((sv 23 (by decide)).trans r23) vm
  let e := d.write (radix P n) 5 (d.reg 12 * d.reg 5)
  let U := dropTape (dropTape tape 11) t
  have ee : Exec P X Y U (.bin 5 .mul 12 5) d 1 e := .prim _
  have keep (j : ℕ) (hj : j<2 ∨ j=9 ∨ 11<j) : e.reg j=s.reg j := by
    have hd : e.reg j=d.reg j := if_neg (by omega)
    exact hd.trans ((sd j (by omega)).trans (sv j hj))
  have e5 : e.reg 5=3*times xs (2^(k/xs.length)) (idx xs k/2^(k/xs.length)) := by
    have lim : times xs (2^(k/xs.length)) (idx xs k/2^(k/xs.length)) ≤ xs.length :=
      List.length_filter_le _ _
    have bound := (Nat.mul_le_mul_left 3 lim).trans_lt cap.len
    simp only [e,Data.write,if_true,sd 12 (by decide),sv 12 (by decide),r12,d5,Nat.mod_eq_of_lt bound]
  have eb : Best D W xs k (e.reg 17) (e.reg 16) (e.reg 15) := by
    rw [keep 17 (by decide),keep 16 (by decide),keep 15 (by decide)]
    exact best
  obtain ⟨u,hu,z,ez,sz,mz,bz⟩ := probe_test P X Y (dropTape U 1) e cap hm bd nd hk
    ((keep 9 (by decide)).trans base.2.2) e5 ((sd 6 (by decide)).trans v6)
    ((sd 7 (by decide)).trans v7) ((sd 8 (by decide)).trans v8)
    ((keep 13 (by decide)).trans r13) ((keep 23 (by decide)).trans r23) eb
  exact ⟨11+(t+(1+u)),by omega,z,.seq ev (.seq ed (.seq ee ez)),
    fun j hj => (sz j hj).trans (keep j (by omega)),mz.trans (md.trans mv),bz⟩

end XYSort.RAM.WT.TG
end

-- Solutions.TreeGenNode
section
namespace XYSort.RAM.WT.TG
open MS Finset
variable {n D W a : ℕ} {xs : List ℕ}
  (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
theorem setup_correct (cap : Room (radix P n) D W a xs.length)
    (big : 1 < xs.length) (one : s.reg 1=1) (r23 : s.reg 23=xs.length)
    (r24 : s.reg 24=D) (r25 : s.reg 25=W) :
    ∃ z, Exec P X Y tape (straight setupList) s 6 z ∧ Stable s z 19 ∧ z.mem=s.mem ∧
      z.reg 12=3 ∧ z.reg 13=2*xs.length ∧ z.reg 14=D+1 ∧ z.reg 17=W*(D+1) ∧
      z.reg 18=1 ∧ z.reg 19=W*xs.length := by
  have p := Nat.two_pow_pos W
  have l := cap.len
  have f1 : 1 < radix P n := by omega
  have f3 : 3 < radix P n := by omega
  have f13 : xs.length+xs.length < radix P n := by omega
  have f14 : D+1 < radix P n := by have := cap.d; omega
  have f19 : W*xs.length < radix P n := by have := cap.prod; omega
  refine ⟨_,straight_exec P X Y setupList tape s,?_,rfl,?_⟩
  · intro j hj
    simp only [setupList,calculate,Prim.eval,Data.write,if_false,show j≠12 by omega,
      show j≠13 by omega,show j≠14 by omega,show j≠17 by omega,show j≠18 by omega,
      show j≠19 by omega]
  simp (config := {decide:=true}) only [setupList,calculate,Prim.eval,Data.write,Op.eval,
    if_false,if_true,one,r23,r24,r25,Nat.mod_eq_of_lt f1,Nat.mod_eq_of_lt f3,
    Nat.mod_eq_of_lt f13,Nat.mod_eq_of_lt f14,Nat.mod_eq_of_lt cap.key,
    Nat.mod_eq_of_lt f19,two_mul,and_self]

def nodeTime (W m : ℕ) := (11*m+23)*(W*m)+12

set_option maxHeartbeats 1200000 in
theorem main_correct (cap : Room (radix P n) D W a xs.length)
    (big : 1 < xs.length) (hw : D < 2^W) (bd : ∀ y ∈ xs, y≤D) (nd : xs.Nodup)
    (base : Base n s) (r22 : s.reg 22=a) (r23 : s.reg 23=xs.length)
    (r24 : s.reg 24=D) (r25 : s.reg 25=W) (mem : Count.At s a xs) :
    ∃ t ≤ (11*xs.length+23)*(W*xs.length)+8, ∃ z, Exec P X Y tape mainCmd s t z ∧
      Stable s z 19 ∧ z.mem=s.mem ∧ z.reg 16=left D xs.toFinset ∧ z.reg 15=stop D xs.toFinset := by
  obtain ⟨v,ev,sv,mv,v12,v13,v14,v17,v18,v19⟩ := setup_correct P X Y tape s cap big
    base.2.1 r23 r24 r25
  let I := fun k (b : Data) => Stable s b 19 ∧ b.mem=s.mem ∧ b.reg 12=3 ∧
    b.reg 13=2*xs.length ∧ b.reg 14=D+1 ∧ Best D W xs k (b.reg 17) (b.reg 16) (b.reg 15)
  have start : I 0 v := ⟨sv,mv,v12,v13,v14,by rw [v17]; exact Best.init ..⟩
  have step (i : ℕ) (hi : i < W*xs.length) (b : Data) (u : ℕ → Fin (radix P n))
      (h18 : b.reg 18 = 1+i) (h19 : b.reg 19=1+W*xs.length-1) (ho : b.reg 1=1)
      (inv : I i b) :
      ∃ t d, Exec P X Y u probeCmd b t d ∧ 0 ≤ t ∧ t ≤ 11*xs.length+20 ∧
        d.reg 18 = 1+i ∧ d.reg 19=1+W*xs.length-1 ∧ d.reg 1=1 ∧
        I (i+1) (d.write (radix P n) 18 (1+i+1)) := by
    obtain ⟨bs,bm,b12,b13,b14,best⟩ := inv
    have bb : Base n b := ⟨(bs 0 (by decide)).trans base.1,ho,(bs 9 (by decide)).trans base.2.2⟩
    obtain ⟨t,ht,d,ed,ds,dm,dv⟩ := probe_correct P X Y u b cap (by omega) bd nd hi bb b12 b13
      b14 h18 ((bs 22 (by decide)).trans r22) ((bs 23 (by decide)).trans r23)
      (fun i h => by rw [bm,mem i h]) best
    refine ⟨t,d,ed,Nat.zero_le _,ht,(ds 18 (by decide)).trans h18,
      (ds 19 (by decide)).trans h19,(ds 1 (by decide)).trans ho,?_,dm.trans bm,
      (ds 12 (by decide)).trans b12,(ds 13 (by decide)).trans b13,(ds 14 (by decide)).trans b14,dv⟩
    intro j hj
    simp only [Data.write,show j≠18 by omega,if_false]
    exact (ds j (by omega)).trans (bs j hj)
  obtain ⟨t,z,ex,_,cost,_,_,_,stable,mz,_,_,_,best⟩ := exec_range_bounds (cur:=18) (last:=19)
    (one:=1) (base:=1) (m:=W*xs.length) P X Y (dropTape tape 6) v probeCmd I
    (fun _ => 0) (fun _ => 11*xs.length+20) (by decide) (by decide) (by omega)
    (by rw [Nat.add_comm];exact cap.prod) (by omega) (by omega)
    ((sv 1 (by decide)).trans base.2.1) start step
  rw [rangeCost_const, show 11*xs.length+20+3=11*xs.length+23 by omega] at cost
  have big' : 1<xs.toFinset.card := by rw [List.toFinset_card_of_nodup nd]; exact big
  exact ⟨6+t,by omega,z,.seq ev ex,stable,mz,best.finish big' bd hw⟩

theorem gen_correct (cap : Room (radix P n) D W a xs.length)
    (hw : D < 2^W) (bd : ∀ y ∈ xs, y≤D) (nd : xs.Nodup)
    (base : Base n s) (r22 : s.reg 22=a) (r23 : s.reg 23=xs.length)
    (r24 : s.reg 24=D) (r25 : s.reg 25=W) (mem : Count.At s a xs) :
    ∃ t ≤ nodeTime W xs.length, ∃ z, Exec P X Y tape genCmd s t z ∧
      Stable s z 19 ∧ z.mem=s.mem ∧ z.reg 16=left D xs.toFinset ∧ z.reg 15=stop D xs.toFinset := by
  have h1 := base.2.1
  have h9 := base.2.2
  have fd : D+1 < radix P n := by have := cap.d; have := Nat.two_pow_pos W; omega
  by_cases zero : xs.length=0
  · have hle : s.reg 23 ≤ s.reg 9 := by omega
    refine ⟨3,by unfold nodeTime; omega,_,.ifTrue hle
      (straight_exec P X Y emptyList (dropTape tape 1) s),?_,rfl,?_⟩
    · intro j hj
      simp only [emptyList,calculate,Prim.eval,Data.write,show j≠16 by omega,show j≠15 by omega,if_false]
    rw [List.length_eq_zero_iff.mp zero]
    simp [emptyList,calculate,Prim.eval,Data.write,Op.eval,r24,h1,Nat.mod_eq_of_lt fd,left,stop]
  have gt : ¬ s.reg 23 ≤ s.reg 9 := by omega
  by_cases le : xs.length ≤ 1
  · have hle : s.reg 23 ≤ s.reg 1 := by omega
    obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp (show xs.length=1 by omega)
    have fx : x < radix P n := by have := bd x (by simp); omega
    have eq := mem 0 (by simp)
    simp only [Nat.add_zero,List.getElem_cons_zero] at eq
    refine ⟨5,by unfold nodeTime; omega,_,.ifFalse gt (.ifTrue hle
      (straight_exec P X Y singleList (dropTape (dropTape tape 1) 1) s)),?_,rfl,?_⟩
    · intro j hj
      simp only [singleList,calculate,Prim.eval,Data.write,show j≠16 by omega,show j≠15 by omega,if_false]
    simp [singleList,calculate,Prim.eval,Data.write,r22,eq,Nat.mod_eq_of_lt fx,left,stop]
  obtain ⟨t,ht,z,ex,out⟩ := main_correct P X Y (dropTape (dropTape tape 1) 1) s cap
    (by omega) hw bd nd base r22 r23 r24 r25 mem
  exact ⟨1+(1+t+1)+1,by unfold nodeTime;omega,z,.ifFalse gt (.ifFalse (by omega) ex),out⟩

end XYSort.RAM.WT.TG
end

-- Solutions.TreeGenFilter
section
namespace XYSort.RAM.WT.TG
open MS Finset
def keep (l h k y : ℕ) : Bool :=
  if h ≤ 0 then false
  else if h ≤ y then if k ≤ 0 then true else if k ≤ 1 then false else true
  else if l ≤ y then if k ≤ 0 then false else if k ≤ 1 then true else false
  else if k ≤ 0 then true else false

theorem child_filter (D : ℕ) (xs : List ℕ) (k : ℕ) :
    (xs.filter (keep (left D xs.toFinset) (stop D xs.toFinset) k)).toFinset =
      planChild xs.toFinset k := by
  by_cases big : 1 < xs.toFinset.card
  · let j := Trie.splitLevel xs.toFinset big
    let c := Trie.splitIndex xs.toFinset big
    have pos : 0 < (c+1)*2^j := Nat.mul_pos (Nat.succ_pos _) (Nat.two_pow_pos _)
    have ord : c*2^j < (c+1)*2^j := by rw [Nat.succ_mul];exact Nat.lt_add_of_pos_right (Nat.two_pow_pos _)
    have keep_iff (l h y : ℕ) (hp : 0 < h) (hl : l < h) :
        keep l h k y ↔
        if k=0 then ¬ (l ≤ y ∧ y < h)
        else if k=1 then l ≤ y ∧ y < h else h ≤ y := by
      unfold keep
      split_ifs <;> simp <;> omega
    ext y
    simp only [left,stop,planChild,dif_pos big,List.mem_toFinset,List.mem_filter]
    rw [keep_iff _ _ y pos ord]
    split_ifs <;> simp [dyadicI,c,j]
  · ext y
    simp [planChild,stop,big,keep]

variable {n : ℕ} (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
theorem select_correct (l h k y : ℕ) (one : s.reg 1=1) (zero : s.reg 9=0)
    (r4 : s.reg 4=y) (r26 : s.reg 26=l) (r27 : s.reg 27=h) (r28 : s.reg 28=k) :
    ∃ t ≤ 13, Exec P X Y tape selectCmd s t
      (if keep l h k y then calculate P X Y tape s pushList else s) := by
  have put (u : ℕ → Fin (radix P n)) :
      Exec P X Y u pushCmd s 3 (calculate P X Y tape s pushList) :=
    straight_exec P X Y pushList u s
  unfold keep
  split
  · exact ⟨_,by decide,.ifTrue (by omega) .skip⟩
  split
  · split
    · exact ⟨_,by decide,.ifFalse (by omega) (.ifTrue (by omega) (.ifTrue (by omega) (put _)))⟩
    split
    · exact ⟨_,by decide,.ifFalse (by omega) (.ifTrue (by omega) (.ifFalse (by omega) (.ifTrue (by omega) .skip)))⟩
    · exact ⟨_,by decide,.ifFalse (by omega) (.ifTrue (by omega) (.ifFalse (by omega) (.ifFalse (by omega) (put _))))⟩
  split
  · split
    · exact ⟨_,by decide,.ifFalse (by omega) (.ifFalse (by omega) (.ifTrue (by omega) (.ifTrue (by omega) .skip)))⟩
    split
    · exact ⟨_,by decide,.ifFalse (by omega) (.ifFalse (by omega) (.ifTrue (by omega) (.ifFalse (by omega) (.ifTrue (by omega) (put _)))))⟩
    · exact ⟨_,by decide,.ifFalse (by omega) (.ifFalse (by omega) (.ifTrue (by omega) (.ifFalse (by omega) (.ifFalse (by omega) .skip))))⟩
  split
  · exact ⟨_,by decide,.ifFalse (by omega) (.ifFalse (by omega) (.ifFalse (by omega) (.ifTrue (by omega) (put _))))⟩
  · exact ⟨_,by decide,.ifFalse (by omega) (.ifFalse (by omega) (.ifFalse (by omega) (.ifFalse (by omega) .skip)))⟩

private theorem push_correct (ys : List ℕ) (d y : ℕ)
    (one : s.reg 1=1) (r3 : s.reg 3=ys.length) (r4 : s.reg 4=y) (r29 : s.reg 29=d)
    (fd : d+ys.length+1 < radix P n)
    (mem : Count.At s d ys) :
    let z := calculate P X Y tape s pushList
    (∀ j, j ≠ 3 → j ≠ 5 → z.reg j = s.reg j) ∧ Frame s z (d+ys.length) 1 ∧
    z.reg 3=(ys++[y]).length ∧ Count.At z d (ys++[y]) := by
  let z := calculate P X Y tape s pushList
  have fm : d+ys.length < radix P n := by omega
  have fl : ys.length+1 < radix P n := by omega
  have addr (i : ℕ) : z.mem i = if i=d+ys.length then y else s.mem i := by
    simp [z,pushList,calculate,Prim.eval,Data.write,Data.store,Op.eval,r3,r4,r29,Nat.mod_eq_of_lt fm]
  refine ⟨?_,?_,?_,?_⟩
  · intro j a b
    simp only [pushList,calculate,Prim.eval,Data.write,Data.store,a,b,if_false]
  · intro i hi
    exact (addr i).trans (if_neg (by omega))
  · simp [pushList,calculate,Prim.eval,Data.write,Data.store,Op.eval,r3,one,Nat.mod_eq_of_lt fl]
  · intro i hi
    change z.mem _ = _
    rw [addr]
    by_cases lt : i<ys.length
    · rw [if_neg (by omega),mem i lt,List.getElem_append_left lt]
    · have eq : i=ys.length := by simp at hi; omega
      subst i
      simp

theorem filter_correct (a d l h k : ℕ) (xs : List ℕ)
    (fit : d+xs.length+1 < radix P n) (before : a+xs.length ≤ d)
    (sm : ∀ y ∈ xs, y < radix P n) (one : s.reg 1=1) (zero : s.reg 9=0)
    (r2 : s.reg 2=1) (r3 : s.reg 3=0) (r22 : s.reg 22=a) (r23 : s.reg 23=xs.length)
    (r26 : s.reg 26=l) (r27 : s.reg 27=h) (r28 : s.reg 28=k) (r29 : s.reg 29=d)
    (mem : Count.At s a xs) :
    let ys := xs.filter (keep l h k)
    ∃ t ≤ 19*xs.length+2, ∃ z, Exec P X Y tape filterCmd s t z ∧
      Stable s z 5 ∧ Frame s z d ys.length ∧ z.reg 3=ys.length ∧ Count.At z d ys := by
  let J (ys : List ℕ) (z : Data) :=
    Stable s z 5 ∧ Frame s z d ys.length ∧ z.reg 3=ys.length ∧ Count.At z d ys
  let I (i : ℕ) := J ((xs.take i).filter (keep l h k))
  have start : I 0 s := by
    simp only [I,List.take_zero,List.filter_nil]
    exact ⟨fun _ _ => rfl,fun _ _ => rfl,r3,fun _ hi => by simp at hi⟩
  have step (i : ℕ) (hi : i < xs.length) (b : Data) (u : ℕ → Fin (radix P n))
      (h2 : b.reg 2 = 1+i) (h23 : b.reg 23=1+xs.length-1) (ho : b.reg 1=1)
      (inv : I i b) :
      ∃ t v, Exec P X Y u filterBody b t v ∧ 0 ≤ t ∧ t ≤ 16 ∧
        v.reg 2 = 1+i ∧ v.reg 23=1+xs.length-1 ∧ v.reg 1=1 ∧
        I (i+1) (v.write (radix P n) 2 (1+i+1)) := by
    let ys := (xs.take i).filter (keep l h k)
    obtain ⟨bs,bf,br,bm⟩ := inv
    let c := calculate P X Y u b fetchList
    have cs (j : ℕ) (hj : j ≠ 4) : c.reg j=b.reg j := by
      simp only [c,fetchList,calculate,Prim.eval,Data.write,hj,if_false]
    have keepReg (j : ℕ) (hj : j < 2 ∨ j = 9 ∨ 5 < j) : c.reg j=s.reg j :=
      (cs j (by omega)).trans (bs j hj)
    have ca : c.reg 4=xs[i] := by
      have r := (bs 22 (by decide)).trans r22
      have fm : b.mem (a+i) = xs[i] := (bf _ (by omega)).trans (mem i hi)
      have fy := sm _ (List.getElem_mem hi)
      have sub : 1+i+radix P n-1 = i+radix P n := by omega
      have fi : i < radix P n := by omega
      have fa : a+i < radix P n := by omega
      simp (config := {decide:=true}) only [c,fetchList,calculate,Prim.eval,Op.eval,Data.write,
        if_true,if_false,h2,ho,sub,Nat.add_mod_right,Nat.mod_eq_of_lt fi,r,Nat.mod_eq_of_lt fa,
        fm,Nat.mod_eq_of_lt fy]
    have co := (cs 1 (by decide)).trans ho
    obtain ⟨t,ht,ex⟩ := select_correct P X Y (dropTape u 3) c l h k xs[i] co
      ((keepReg 9 (by decide)).trans zero) ca ((keepReg 26 (by decide)).trans r26)
      ((keepReg 27 (by decide)).trans r27) ((keepReg 28 (by decide)).trans r28)
    have finish (v : Data) (ev : Exec P X Y (dropTape u 3) selectCmd c t v)
        (vs : ∀ j, j≠3 → j≠5 → v.reg j=c.reg j)
        (out : Frame s v d ((xs.take (i+1)).filter (keep l h k)).length ∧
          v.reg 3=((xs.take (i+1)).filter (keep l h k)).length ∧
          Count.At v d ((xs.take (i+1)).filter (keep l h k))) :
        ∃ t v, Exec P X Y u filterBody b t v ∧ 0 ≤ t ∧ t ≤ 16 ∧
          v.reg 2 = 1+i ∧ v.reg 23=1+xs.length-1 ∧ v.reg 1=1 ∧
          I (i+1) (v.write (radix P n) 2 (1+i+1)) := by
      refine ⟨3+t,v,.seq (straight_exec P X Y fetchList u b) ev,by omega,by omega,
        (vs 2 (by decide) (by decide)).trans ((cs 2 (by decide)).trans h2),
        (vs 23 (by decide) (by decide)).trans ((cs 23 (by decide)).trans h23),
        (vs 1 (by decide) (by decide)).trans co,?_,out.1,out.2⟩
      intro j hj
      simp only [Data.write,show j≠2 by omega,if_false]
      exact (vs j (by omega) (by omega)).trans (keepReg j hj)
    by_cases q : keep l h k xs[i]
    · rw [if_pos q] at ex
      have len : ys.length ≤ i := (List.length_filter_le _ _).trans (by rw [List.length_take];omega)
      obtain ⟨vs,vf,vr,vm⟩ := push_correct P X Y (dropTape u 3) c ys d xs[i] co
        ((cs 3 (by decide)).trans br) ca ((keepReg 29 (by decide)).trans r29) (by omega) bm
      apply finish _ ex vs
      rw [List.take_succ_eq_append_getElem hi,List.filter_append]
      simp only [List.filter_cons,q,if_true,List.filter_nil]
      refine ⟨?_,vr,vm⟩
      intro f hf
      change f < d ∨ d+(ys++[xs[i]]).length ≤ f at hf
      simp only [List.length_append,List.length_cons,List.length_nil] at hf
      exact (vf f (by omega)).trans (bf f (by change f < d ∨ d+ys.length ≤ f;omega))
    · rw [if_neg q] at ex
      apply finish _ ex (fun _ _ _ => rfl)
      rw [List.take_succ_eq_append_getElem hi,List.filter_append]
      simp only [List.filter_cons,q,Bool.false_eq_true,if_false,List.filter_nil,List.append_nil]
      exact ⟨bf,(cs 3 (by decide)).trans br,bm⟩
  obtain ⟨t,z,ex,_,cost,_,_,_,out⟩ := exec_range_bounds (cur:=2) (last:=23)
    (one:=1) (base:=1) (m:=xs.length) P X Y tape s filterBody I (fun _ => 0) (fun _ => 16)
    (by decide) (by decide) (by omega) (by omega) r2 (by omega) one start step
  rw [rangeCost_const] at cost
  unfold I at out
  rw [List.take_length] at out
  exact ⟨t,cost,z,ex,out⟩

end XYSort.RAM.WT.TG
end

-- Solutions.TreeGenRow
section
namespace XYSort.RAM.WT.TG
open MS Finset
def Row (s : Data) (a m : ℕ) (Q : Finset ℕ) : Prop :=
  ∃ xs : List ℕ, xs.length ≤ m ∧ xs.Nodup ∧ xs.toFinset=Q ∧
    s.mem a=xs.length ∧ Count.At s (a+1) xs

def Pair (s : Data) (p D : ℕ) (Q : Finset ℕ) : Prop :=
  s.mem p=left D Q ∧ s.mem (p+1)=stop D Q

def addr (b m u : ℕ) := b+u*(m+1)

theorem addr_next (b m u : ℕ) : addr b m (u+1) = addr b m u + (m+1) := by
  unfold addr
  rw [Nat.succ_mul,Nat.add_assoc]

theorem addr_le {b m u v : ℕ} (h : u ≤ v) : addr b m u ≤ addr b m v :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

theorem addr_gap {b m u v : ℕ} (h : u < v) : addr b m u + (m+1) ≤ addr b m v := by
  rw [← addr_next]
  exact addr_le h

def preserve (s z : Data) := ∀ j, j<2 ∨ j=9 ∨ j=24 ∨ j=25 ∨ 29<j → z.reg j=s.reg j

variable {n b p m i D : ℕ} {Q : Finset ℕ} {xs : List ℕ}
  (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
set_option maxHeartbeats 2000000 in
theorem init_correct
    (fd : addr b m (i+1)+m+2 < radix P n) (fp : p+2*(i+1) ≤ b)
    (fit : 2*(D+1) < radix P n) (f3 : 3 < radix P n)
    (len : xs.length ≤ m) (bd : ∀ y ∈ Q, y ≤ D) (one : s.reg 1=1)
    (r30 : s.reg 30=b) (r31 : s.reg 31=m+1) (r34 : s.reg 34=i+1) (r59 : s.reg 59=p)
    (mem : s.mem (addr b m (i/3))=xs.length) (pair : Pair s (p+2*(i/3)) D Q) :
    ∃ z, Exec P X Y tape (straight rowInit) s 18 z ∧ preserve s z ∧ z.mem=s.mem ∧
      z.reg 2=1 ∧ z.reg 3=0 ∧ z.reg 20=addr b m (i+1) ∧
      z.reg 22=addr b m (i/3)+1 ∧ z.reg 23=xs.length ∧
      z.reg 26=left D Q ∧ z.reg 27=stop D Q ∧
      z.reg 28=i%3 ∧ z.reg 29=addr b m (i+1)+1 := by
  have sep := addr_gap (b:=b) (m:=m) (show i/3 < i+1 by omega)
  have pos : b ≤ addr b m (i/3) := Nat.le_add_right _ _
  have fl := (probe_bounds bd).1.trans_lt fit
  have fh := (probe_bounds bd).2.trans_lt fit
  have f1 : 1 < radix P n := by omega
  have fi : i < radix P n := by omega
  have fdiv : i/3 < radix P n := by omega
  have frem : i%3 < radix P n := by omega
  have f2 : i/3+i/3 < radix P n := by omega
  have f7 : p+(i/3+i/3) < radix P n := by omega
  have f8 : p+(i/3+i/3)+1 < radix P n := by omega
  have f20 : addr b m (i+1) < radix P n := by omega
  have f22 : addr b m (i/3) < radix P n := by omega
  have f22' : addr b m (i/3)+1 < radix P n := by omega
  have f23 : xs.length < radix P n := by omega
  have f29 : addr b m (i+1)+1 < radix P n := by omega
  have fm20 : (i+1)*(m+1) < radix P n := by unfold addr at f20;omega
  have fm22 : i/3*(m+1) < radix P n := by unfold addr at f22;omega
  have sub : i+1+radix P n-1=i+radix P n := by omega
  obtain ⟨pl,ph⟩ := pair
  rw [two_mul] at pl ph
  refine ⟨_,straight_exec P X Y rowInit tape s,?_,rfl,?_⟩
  · intro j hj
    simp only [rowInit,calculate,Prim.eval,Data.write,if_false,show j≠2 by omega,
      show j≠3 by omega,show j≠7 by omega,show j≠8 by omega,show j≠20 by omega,
      show j≠22 by omega,show j≠23 by omega,show j≠26 by omega,show j≠27 by omega,
      show j≠28 by omega,show j≠29 by omega]
  · unfold addr at f20 f22 f22' f29 mem ⊢
    simp (config := {decide:=true}) only [rowInit,calculate,Prim.eval,Data.write,Op.eval,
      if_false,if_true,one,r30,r31,r34,r59,Nat.mod_eq_of_lt f1,Nat.mod_eq_of_lt f3,sub,
      Nat.add_mod_right,Nat.mod_eq_of_lt fi,Nat.mod_eq_of_lt fdiv,Nat.mod_eq_of_lt frem,
      Nat.mod_eq_of_lt fm20,Nat.mod_eq_of_lt fm22,Nat.mod_eq_of_lt f20,Nat.mod_eq_of_lt f22,
      Nat.mod_eq_of_lt f22',Nat.mod_eq_of_lt f29,mem,Nat.mod_eq_of_lt f23,Nat.mod_eq_of_lt f2,
      Nat.mod_eq_of_lt f7,Nat.mod_eq_of_lt f8,pl,ph,Nat.mod_eq_of_lt fl,Nat.mod_eq_of_lt fh,
      Nat.zero_mod,and_self]

theorem row_correct
    (fd : addr b m (i+1)+m+2 < radix P n) (fp : p+2*(i+1) ≤ b)
    (fit : 2*(D+1) < radix P n) (f3 : 3 < radix P n)
    (bd : ∀ y ∈ Q, y ≤ D) (base : Base n s)
    (r30 : s.reg 30=b) (r31 : s.reg 31=m+1) (r34 : s.reg 34=i+1) (r59 : s.reg 59=p)
    (row : Row s (addr b m (i/3)) m Q) (pair : Pair s (p+2*(i/3)) D Q) :
    ∃ t ≤ 19*m+21, ∃ z, Exec P X Y tape rowCmd s t z ∧ preserve s z ∧
      Frame s z (addr b m (i+1)) (m+1) ∧ Row z (addr b m (i+1)) m (planChild Q (i%3)) := by
  obtain ⟨xs,len,nd,rfl,m0,mem⟩ := row
  obtain ⟨u,eu,us,um,u2,u3,u20,u22,u23,u26,u27,u28,u29⟩ :=
    init_correct P X Y tape s fd fp fit f3 len bd base.2.1 r30 r31 r34 r59 m0 pair
  have sep := addr_gap (b:=b) (m:=m) (show i/3 < i+1 by omega)
  have small (y : ℕ) (hy : y ∈ xs) : y < radix P n := by
    have := bd _ (List.mem_toFinset.mpr hy)
    omega
  obtain ⟨t,ht,v,ev,vs,vf,v3,vm⟩ := filter_correct P X Y (dropTape tape 18) u
    (addr b m (i/3)+1) (addr b m (i+1)+1) _ _ _ xs (by omega) (by omega) small
    ((us 1 (by decide)).trans base.2.1) ((us 9 (by decide)).trans base.2.2)
    u2 u3 u22 u23 u26 u27 u28 u29 (fun j h => by rw [um,mem j h])
  let ys := xs.filter (keep (left D xs.toFinset) (stop D xs.toFinset) (i%3))
  have v20 := (vs 20 (by decide)).trans u20
  have yl : ys.length ≤ m := (List.length_filter_le _ _).trans len
  refine ⟨18+(t+1),by omega,v.store 20 3,.seq eu (.seq ev (.prim _)),?_,?_,ys,yl,
    nd.filter _,child_filter _ _ _,?_,?_⟩
  · intro j hj
    exact (vs j (by omega)).trans (us j hj)
  · intro j hj
    simp only [Data.store,v20,if_neg (show j≠addr b m (i+1) by omega)]
    rw [vf j (by change j < addr b m (i+1)+1 ∨ addr b m (i+1)+1+ys.length ≤ j; omega),um]
  · simp only [Data.store,v20,if_true,v3,ys]
  · intro j hj
    simp only [Data.store,v20,if_neg (show addr b m (i+1)+1+j≠addr b m (i+1) by omega)]
    exact vm j hj

end XYSort.RAM.WT.TG
end

-- Solutions.TreeGenStore
section
namespace XYSort.RAM.WT.TG
open MS Finset
theorem nodeTime_le {m l : ℕ} (W : ℕ) (h : l ≤ m) : nodeTime W l ≤ nodeTime W m :=
  Nat.add_le_add_right (Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left W h)) _

variable {n b p m i D W : ℕ} {Q : Finset ℕ} {xs : List ℕ}
  (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
theorem read_correct (fd : addr b m i + m + 2 < radix P n)
    (len : xs.length ≤ m) (one : s.reg 1=1)
    (r30 : s.reg 30=b) (r31 : s.reg 31=m+1) (r34 : s.reg 34=i)
    (mem : s.mem (addr b m i)=xs.length) :
    ∃ z, Exec P X Y tape (straight readList) s 4 z ∧ Stable s z 23 ∧ z.mem=s.mem ∧
      z.reg 22=addr b m i+1 ∧ z.reg 23=xs.length := by
  have f22 : addr b m i < radix P n := by omega
  have f22' : addr b m i+1 < radix P n := by omega
  have f23 : xs.length < radix P n := by omega
  have fm : i*(m+1) < radix P n := by unfold addr at f22;omega
  refine ⟨_,straight_exec P X Y readList tape s,?_,rfl,?_⟩
  · intro j hj
    simp only [readList,calculate,Prim.eval,Data.write,if_false,show j≠22 by omega,
      show j≠23 by omega]
  · unfold addr at f22 f22' mem ⊢
    simp (config := {decide:=true}) only [readList,calculate,Prim.eval,Data.write,Op.eval,
      if_false,if_true,one,r30,r31,r34,Nat.mod_eq_of_lt fm,Nat.mod_eq_of_lt f22,mem,
      Nat.mod_eq_of_lt f23,Nat.mod_eq_of_lt f22',and_self]

theorem put_correct (fp : p+2*i+1 < radix P n) (one : s.reg 1=1)
    (r15 : s.reg 15=stop D Q) (r16 : s.reg 16=left D Q) (r34 : s.reg 34=i) (r59 : s.reg 59=p) :
    ∃ z, Exec P X Y tape (straight installList) s 5 z ∧ Stable s z 2 ∧
      Frame s z (p+2*i) 2 ∧ Pair z (p+2*i) D Q := by
  rw [two_mul] at fp ⊢
  let z := calculate P X Y tape s installList
  have fa : i+i < radix P n := by omega
  have fb : p+(i+i) < radix P n := by omega
  have mem (j : ℕ) : z.mem j =
      if j=p+(i+i)+1 then stop D Q else if j=p+(i+i) then left D Q else s.mem j := by
    simp (config := {decide:=true}) only [z,installList,calculate,Prim.eval,Data.write,Data.store,
      Op.eval,if_false,if_true,one,r15,r16,r34,r59,Nat.mod_eq_of_lt fa,Nat.mod_eq_of_lt fb,
      Nat.mod_eq_of_lt fp]
  refine ⟨z,straight_exec P X Y installList tape s,?_,?_,?_,?_⟩
  · intro j hj
    simp only [z,installList,calculate,Prim.eval,Data.write,Data.store,if_false,show j≠2 by omega]
  · intro j hj
    rw [mem,if_neg (by omega),if_neg (by omega)]
  · rw [mem,if_neg (by omega),if_pos rfl]
  · rw [mem,if_pos rfl]

theorem install_correct
    (cap : Room (radix P n) D W (addr b m i+1) m)
    (fp : p+2*i+1 < radix P n) (hw : D < 2^W)
    (bd : ∀ y ∈ Q, y ≤ D) (base : Base n s)
    (r24 : s.reg 24=D) (r25 : s.reg 25=W)
    (r30 : s.reg 30=b) (r31 : s.reg 31=m+1) (r34 : s.reg 34=i) (r59 : s.reg 59=p)
    (row : Row s (addr b m i) m Q) :
    ∃ t ≤ nodeTime W m+9, ∃ z, Exec P X Y tape installCmd s t z ∧ preserve s z ∧
      Frame s z (p+2*i) 2 ∧ Pair z (p+2*i) D Q := by
  obtain ⟨xs,len,nd,rfl,m0,mem⟩ := row
  have fd := cap.mem
  obtain ⟨u,eu,us,um,u22,u23⟩ := read_correct (b:=b) (m:=m) (i:=i) P X Y tape s
    (by omega) len base.2.1 r30 r31 r34 m0
  have ub : Base n u := ⟨(us 0 (by decide)).trans base.1,(us 1 (by decide)).trans base.2.1,
    (us 9 (by decide)).trans base.2.2⟩
  obtain ⟨t,ht,v,ev,vs,vm,v16,v15⟩ := gen_correct P X Y (dropTape tape 4) u
    (cap.mono (a':=addr b m i+1) len (by omega)) hw (fun _ h => bd _ (List.mem_toFinset.mpr h))
    nd ub u22 u23 ((us 24 (by decide)).trans r24) ((us 25 (by decide)).trans r25)
    (fun j h => by rw [um,mem j h])
  have stable (j : ℕ) (hj : j<2 ∨ j=9 ∨ 23<j) : v.reg j=s.reg j :=
    (vs j (by omega)).trans (us j hj)
  obtain ⟨z,ez,zs,zf,zp⟩ := put_correct P X Y (dropTape (dropTape tape 4) t) v fp
    ((stable 1 (by decide)).trans base.2.1) v15 v16 ((stable 34 (by decide)).trans r34)
    ((stable 59 (by decide)).trans r59)
  have := nodeTime_le W len
  refine ⟨4+(t+5),by omega,z,.seq eu (.seq ev ez),?_,?_,zp⟩
  · intro j hj
    exact (zs j (by omega)).trans (stable j (by omega))
  · intro j hj
    rw [zf j hj,vm,um]

end XYSort.RAM.WT.TG
end

-- Solutions.TreeGenStep
section
namespace XYSort.RAM.WT.TG
open MS Finset
def Done (s : Data) (b p m D : ℕ) (Q : Finset ℕ) (i : ℕ) : Prop :=
  (i=0 → Row s b m Q) ∧
  ∀ j < i, Row s (addr b m j) m (Qstate D Q j) ∧ Pair s (p+2*j) D (Qstate D Q j)

def Away (a l x : ℕ) : Prop := x < a ∨ a+l ≤ x

def Saves (s z : Data) (b p m i : ℕ) : Prop :=
  ∀ x, Away (p+2*i) 2 x → (0 < i → Away (addr b m i) (m+1) x) → z.mem x=s.mem x

theorem Row.transport {s z : Data} {a m : ℕ} {Q : Finset ℕ}
    (h : Row s a m Q) (eq : ∀ x, a ≤ x → x < a+(m+1) → z.mem x=s.mem x) :
    Row z a m Q := by
  obtain ⟨xs,len,nd,rfl,m0,atx⟩ := h
  exact ⟨xs,len,nd,rfl,(eq a le_rfl (by omega)).trans m0,
    fun j hj => (eq _ (by omega) (by omega)).trans (atx j hj)⟩

variable {n b p m i D W : ℕ} {Q : Finset ℕ}
  (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
theorem prepare_correct
    (fd : addr b m i+m+2 < radix P n) (fp : p+2*i+2 ≤ b)
    (fit : 2*(D+1) < radix P n) (f3 : 3 < radix P n)
    (bd : ∀ y ∈ Q, y ≤ D) (base : Base n s)
    (r30 : s.reg 30=b) (r31 : s.reg 31=m+1) (r34 : s.reg 34=i) (r59 : s.reg 59=p)
    (done : Done s b p m D Q i) :
    ∃ t ≤ 19*m+23, ∃ z, Exec P X Y tape prepareCmd s t z ∧ preserve s z ∧
      (∀ x, (0 < i → Away (addr b m i) (m+1) x) → z.mem x=s.mem x) ∧
      Row z (addr b m i) m (Qstate D Q i) := by
  have zero := base.2.2
  cases i with
  | zero =>
    refine ⟨1,by omega,s,.ifTrue (by omega) .skip,fun _ _ => rfl,fun _ _ => rfl,?_⟩
    simpa [addr] using done.1 rfl
  | succ i =>
    obtain ⟨row,pair⟩ := done.2 (i/3) (by omega)
    obtain ⟨t,ht,z,ex,zs,zf,zr⟩ := row_correct (p:=p) P X Y (dropTape tape 1) s
      fd (by omega) fit f3 (fun y hy => bd _ (Qstate_subset D Q _ hy)) base
      r30 r31 r34 r59 row pair
    refine ⟨1+t+1,by omega,z,.ifFalse (by omega) ex,zs,fun x h => zf x (h (by omega)),?_⟩
    rw [Qstate]
    exact zr

def stepTime (W m : ℕ) := nodeTime W m + 19*m + 32

set_option maxHeartbeats 1000000 in
theorem step_correct
    (cap : Room (radix P n) D W (addr b m i+1) m)
    (fp : p+2*i+2 ≤ b) (f3 : 3 < radix P n) (hw : D < 2^W)
    (bd : ∀ y ∈ Q, y ≤ D) (base : Base n s)
    (r24 : s.reg 24=D) (r25 : s.reg 25=W)
    (r30 : s.reg 30=b) (r31 : s.reg 31=m+1) (r34 : s.reg 34=i) (r59 : s.reg 59=p)
    (done : Done s b p m D Q i) :
    ∃ t ≤ stepTime W m, ∃ z, Exec P X Y tape stepCmd s t z ∧ preserve s z ∧
      Saves s z b p m i ∧ Done z b p m D Q (i+1) := by
  have fd := cap.mem
  have fit : 2*(D+1) < radix P n := by have := cap.d;omega
  have pos : b ≤ addr b m i := Nat.le_add_right _ _
  obtain ⟨t,ht,u,eu,us,uf,ur⟩ := prepare_correct (b:=b) (m:=m) (i:=i) P X Y tape s
    (by omega) fp fit f3 bd base r30 r31 r34 r59 done
  have ub : Base n u := ⟨(us 0 (by decide)).trans base.1,(us 1 (by decide)).trans base.2.1,
    (us 9 (by decide)).trans base.2.2⟩
  obtain ⟨v,hv,z,ez,zs,zf,zp⟩ := install_correct (p:=p) P X Y (dropTape tape t) u cap
    (by omega) hw (fun y hy => bd _ (Qstate_subset D Q _ hy)) ub
    ((us 24 (by decide)).trans r24) ((us 25 (by decide)).trans r25)
    ((us 30 (by decide)).trans r30) ((us 31 (by decide)).trans r31)
    ((us 34 (by decide)).trans r34) ((us 59 (by decide)).trans r59) ur
  have save : Saves s z b p m i := fun x h1 h2 => (zf x h1).trans (uf x h2)
  refine ⟨t+v,by unfold stepTime;omega,z,.seq eu ez,fun j hj => (zs j hj).trans (us j hj),
    save,fun h => by omega,?_⟩
  intro j hj
  by_cases h : j=i
  · subst j
    exact ⟨ur.transport (fun x hx _ => zf x (by omega)),zp⟩
  have lt : j < i := by omega
  have gap := addr_gap (b:=b) (m:=m) lt
  have start : b ≤ addr b m j := Nat.le_add_right _ _
  obtain ⟨row,pair⟩ := done.2 j lt
  refine ⟨row.transport (fun x hx hx' => save x (by unfold Away; omega)
    (fun _ => by unfold Away;omega)),?_,?_⟩
  · exact (save _ (by unfold Away;omega) (fun _ => by unfold Away;omega)).trans pair.1
  · exact (save _ (by unfold Away;omega) (fun _ => by unfold Away;omega)).trans pair.2

end XYSort.RAM.WT.TG
end

-- Solutions.TreeGenPower
section
namespace XYSort.RAM.WT.TG
open MS
def Retain (s z : Data) :=
  ∀ j, j<2 ∨ j=9 ∨ j=24 ∨ j=25 ∨ j=30 ∨ j=31 ∨ 35<j → z.reg j=s.reg j

variable {n r : ℕ}
  (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
theorem power_correct (fit : 3^(r+1) < radix P n) (one : s.reg 1=1) (r39 : s.reg 39=r) :
    ∃ t ≤ 4*r+7, ∃ z, Exec P X Y tape powerCmd s t z ∧ Retain s z ∧ z.mem=s.mem ∧
      z.reg 34=0 ∧ z.reg 35=3^(r+1)-1 := by
  have le : 3 ≤ 3^(r+1) := by
    simpa using Nat.pow_le_pow_right (by decide : 0<3) (show 1≤r+1 by omega)
  have bound : 1+r < radix P n := by
    have e := (Nat.lt_two_pow_self (n:=r+1)).trans_le
      (Nat.pow_le_pow_left (by decide : 2 ≤ 3) (r+1))
    omega
  have f1 : 1 < radix P n := by omega
  have f3 : 3 < radix P n := by omega
  let a := calculate P X Y tape s powInit
  have ast (j : ℕ) (hj : j≠32 ∧ j≠33 ∧ j≠35) : a.reg j=s.reg j := by
    simp only [a,powInit,calculate,Prim.eval,Data.write,hj.1,hj.2.1,hj.2.2,if_false]
  have a33 : a.reg 33=1 := Nat.mod_eq_of_lt f1
  have a39 := (ast 39 (by decide)).trans r39
  let I (i : ℕ) (b : Data) :=
    Retain s b ∧ b.mem=s.mem ∧ b.reg 32=3 ∧ b.reg 35=3^(i+1)
  have start : I 0 a := ⟨fun j hj => ast _ (by omega),rfl,Nat.mod_eq_of_lt f3,Nat.mod_eq_of_lt f3⟩
  have step (i : ℕ) (hi : i<r) (b : Data) (u : ℕ → Fin (radix P n))
      (h33 : b.reg 33=1+i) (h39 : b.reg 39=1+r-1) (ho : b.reg 1=1)
      (inv : I i b) :
      ∃ t d, Exec P X Y u (.bin 35 .mul 35 32) b t d ∧ 0 ≤ t ∧ t ≤ 1 ∧
        d.reg 33=1+i ∧ d.reg 39=1+r-1 ∧ d.reg 1=1 ∧
        I (i+1) (d.write (radix P n) 33 (1+i+1)) := by
    obtain ⟨bs,bm,b32,b35⟩ := inv
    refine ⟨1,_,.prim _,by omega,by omega,h33,h39,ho,?_,bm,b32,?_⟩
    · intro j hj
      simp only [Prim.eval,Data.write,show j≠33 by omega,show j≠35 by omega,if_false]
      exact bs j hj
    · have bound' := (Nat.pow_le_pow_right (by decide : 0<3)
        (show i+1+1≤r+1 by omega)).trans_lt fit
      change (b.reg 35*b.reg 32)%radix P n=_
      rw [b35,b32,← Nat.pow_succ,Nat.mod_eq_of_lt bound']
  obtain ⟨t,z,ex,_,cost,_,_,_,zs,zm,_,z35⟩ := exec_range_bounds (cur:=33) (last:=39)
    (one:=1) (base:=1) (m:=r) P X Y (dropTape tape 3) a (.bin 35 .mul 35 32)
    I (fun _ => 0) (fun _ => 1) (by decide) (by decide) (by omega) bound a33 (by omega)
    ((ast 1 (by decide)).trans one) start step
  rw [rangeCost_const] at cost
  refine ⟨3+(t+2),by omega,_,.seq (straight_exec P X Y powInit tape s)
    (.seq ex (straight_exec P X Y powFinish _ z)),?_,zm,?_,?_⟩
  · intro j hj
    simp only [powFinish,calculate,Prim.eval,Data.write,show j≠34 by omega,
      show j≠35 by omega,if_false]
    exact zs j hj
  · exact Nat.zero_mod _
  · have z1 := (zs 1 (by decide)).trans one
    have sub : 3^(r+1)+radix P n-1=3^(r+1)-1+radix P n := by omega
    have endp : 3^(r+1)-1 < radix P n := by omega
    simp [powFinish,calculate,Prim.eval,Data.write,Op.eval,z35,z1,sub,Nat.mod_eq_of_lt endp]

end XYSort.RAM.WT.TG
end

-- Solutions.TreeGen
section
namespace XYSort.RAM.WT.TG
open MS Finset
def nodes (Q : Finset ℕ) := 3^(treeRounds Q+1)

def treeTime (W m : ℕ) (Q : Finset ℕ) :=
  4*treeRounds Q+9+(stepTime W m+3)*nodes Q

/-- A frame for the plan and all scratch rows other than row zero. -/
def Outside (s z : Data) (b p m N : ℕ) :=
  ∀ x, (x < p ∨ p+2*N ≤ x) → (x < b+(m+1) ∨ addr b m N ≤ x) → z.mem x=s.mem x

variable {n b p m D W : ℕ} {Q : Finset ℕ}
  (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
set_option maxHeartbeats 1500000 in
theorem tree_correct (cap : Room (radix P n) D W (b+1) m)
    (sep : p+2*nodes Q ≤ b) (fit : addr b m (nodes Q)+1 < radix P n) (hw : D < 2^W)
    (bd : ∀ y ∈ Q, y ≤ D) (base : Base n s)
    (r24 : s.reg 24=D) (r25 : s.reg 25=W) (r30 : s.reg 30=b) (r31 : s.reg 31=m+1)
    (r39 : s.reg 39=treeRounds Q) (r59 : s.reg 59=p) (root : Row s b m Q) :
    ∃ t ≤ treeTime W m Q, ∃ z, Exec P X Y tape treeCmd s t z ∧ Retain s z ∧
      Outside s z b p m (nodes Q) ∧ Plan z D Q := by
  have space : b ≤ addr b m (nodes Q) := Nat.le_add_right _ _
  have Npos : 0 < nodes Q := Nat.pow_pos (by decide)
  have Ns : nodes Q < radix P n := by omega
  have f3 : 3 < radix P n := by have := cap.mem;omega
  obtain ⟨t,ht,a,ea,as',am,a34,a35⟩ := power_correct P X Y tape s Ns base.2.1 r39
  let I (i : ℕ) (z : Data) := Retain s z ∧ Outside s z b p m (nodes Q) ∧ Done z b p m D Q i
  have start : I 0 a := ⟨as',fun _ _ _ => by rw [am],fun _ =>
    root.transport (fun _ _ _ => by rw [am]),fun _ h => by omega⟩
  have step (i : ℕ) (hi : i < nodes Q) (u : Data) (w : ℕ → Fin (radix P n))
      (h34 : u.reg 34=0+i) (h35 : u.reg 35=0+nodes Q-1) (ho : u.reg 1=1)
      (inv : I i u) :
      ∃ t v, Exec P X Y w stepCmd u t v ∧ 0 ≤ t ∧ t ≤ stepTime W m ∧
        v.reg 34=0+i ∧ v.reg 35=0+nodes Q-1 ∧ v.reg 1=1 ∧
        I (i+1) (v.write (radix P n) 34 (0+i+1)) := by
    obtain ⟨us,uf,ud⟩ := inv
    have ub : Base n u := ⟨(us 0 (by decide)).trans base.1,ho,(us 9 (by decide)).trans base.2.2⟩
    have gap := addr_gap (b:=b) (m:=m) hi
    obtain ⟨t,ht,v,ev,vs,vf,vd⟩ := step_correct (p:=p) P X Y w u
      (cap.mono (a':=addr b m i+1) le_rfl (by omega)) (by omega) f3 hw bd ub
      ((us 24 (by decide)).trans r24) ((us 25 (by decide)).trans r25)
      ((us 30 (by decide)).trans r30) ((us 31 (by decide)).trans r31) (by omega)
      ((us 59 (by decide)).trans r59) ud
    refine ⟨t,v,ev,by omega,ht,(vs 34 (by decide)).trans h34,(vs 35 (by decide)).trans h35,
      (vs 1 (by decide)).trans ho,?_,?_,vd⟩
    · intro j hj
      simp only [Data.write,show j≠34 by omega,if_false]
      exact (vs j (by omega)).trans (us j hj)
    · intro x x1 x2
      refine (vf x (by unfold Away;omega) ?_).trans (uf x x1 x2)
      intro pos
      have lo := addr_gap (b:=b) (m:=m) pos
      simp only [addr,Nat.zero_mul,Nat.add_zero] at lo
      unfold Away
      unfold addr at gap x2 ⊢
      omega
  obtain ⟨v,z,ex,_,cost,_,_,_,zs,zf,zd⟩ := exec_range_bounds (cur:=34) (last:=35)
    (one:=1) (base:=0) (m:=nodes Q) P X Y (dropTape tape t) a stepCmd I
    (fun _ => 0) (fun _ => stepTime W m) (by decide) (by decide) (by omega) (by omega)
    a34 (by rw [Nat.zero_add];exact a35) ((as' 1 (by decide)).trans base.2.1) start step
  rw [rangeCost_const] at cost
  refine ⟨t+v,by unfold treeTime;omega,z,.seq ea ex,zs,zf,?_⟩
  intro j hj
  rw [zs 59 (by decide),r59]
  exact (zd.2 j hj).2

end XYSort.RAM.WT.TG
end

-- Solutions.TreeGenStart
section
namespace XYSort.RAM.WT.TG
open MS Finset
def buildTime (W : ℕ) (Q : Finset ℕ) := logTime Q.card + 6 + treeTime W Q.card Q

def Same (s z : Data) :=
  ∀ j, j<2 ∨ j=9 ∨ j=24 ∨ j=25 ∨ j=30 ∨ 35<j ∧ j≠39 → z.reg j=s.reg j

variable {n b p D W : ℕ} {Q : Finset ℕ}
  (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
theorem start_correct (space : nodes Q+1 < radix P n) (one : s.reg 1 = 1)
    (r30 : s.reg 30=b) (root : Row s b Q.card Q) :
    ∃ z, Exec P X Y tape startCmd s (logTime Q.card+6) z ∧ Same s z ∧ z.mem=s.mem ∧
      z.reg 31=Q.card+1 ∧ z.reg 39=treeRounds Q := by
  have logfit : 2^(Nat.clog 2 Q.card)+1 < radix P n := by
    have le : Nat.clog 2 Q.card ≤ treeRounds Q+1 := by unfold treeRounds;omega
    have lim := (Nat.pow_le_pow_right (by decide : 0<2) le).trans
      (Nat.pow_le_pow_left (by decide : 2≤3) _)
    unfold nodes at space;omega
  have f39 : treeRounds Q < radix P n := by
    have lim := (Nat.lt_two_pow_self (n:=treeRounds Q+1)).trans_le
      (Nat.pow_le_pow_left (by decide : 2≤3) _)
    unfold nodes at space;omega
  have f31 : Q.card+1 < radix P n := by have := Nat.le_pow_clog (by decide : 1<2) Q.card;omega
  have fm : Q.card < radix P n := by omega
  have f1 : 1 < radix P n := by omega
  have f5 : Nat.clog 2 Q.card + Nat.clog 2 Q.card < radix P n := by unfold treeRounds at f39;omega
  have count : s.mem b=Q.card := by
    obtain ⟨xs,_,nd,rfl,c,_⟩ := root
    rw [c,List.toFinset_card_of_nodup nd]
  let a := calculate P X Y tape s startList
  have a1 : a.reg 1=Q.card := by
    simp [a,startList,calculate,Prim.eval,Data.write,r30,count,Nat.mod_eq_of_lt fm]
  have a3 : a.reg 3=1 := Nat.mod_eq_of_lt f1
  obtain ⟨v,ev,v5,vs,vm⟩ := exec_logSetup P X Y (dropTape tape 2) a a1 a3 logfit
  have v1 := (vs 1 (by decide) (by decide)).trans a1
  have v3 := (vs 3 (by decide) (by decide)).trans a3
  rw [show logTime Q.card+6=2+(logTime Q.card+4) by omega]
  refine ⟨_,.seq (straight_exec P X Y startList tape s)
    (.seq ev (straight_exec P X Y startFinish _ v)),?_,vm,?_⟩
  · intro j hj
    by_cases h1 : j=1
    · subst j
      exact (Nat.mod_eq_of_lt f1).trans one.symm
    simp only [startFinish,calculate,Prim.eval,Data.write,show j≠31 by omega,h1,
      show j≠39 by omega,if_false]
    rw [vs j (by omega) (by omega)]
    simp only [a,startList,calculate,Prim.eval,Data.write,h1,show j≠3 by omega,if_false]
  · rw [treeRounds,two_mul] at f39 ⊢
    simp (config := {decide:=true}) only [startFinish,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,v1,v3,v5,Nat.mod_eq_of_lt f1,Nat.mod_eq_of_lt f31,
      Nat.mod_eq_of_lt f5,Nat.mod_eq_of_lt f39,and_self]

theorem build_correct (cap : Room (radix P n) D W (b+1) Q.card)
    (sep : p+2*nodes Q ≤ b) (fit : addr b Q.card (nodes Q)+1 < radix P n) (hw : D < 2^W)
    (bd : ∀ y ∈ Q, y ≤ D) (base : Base n s)
    (r24 : s.reg 24=D) (r25 : s.reg 25=W) (r30 : s.reg 30=b) (r59 : s.reg 59=p)
    (root : Row s b Q.card Q) :
    ∃ t ≤ buildTime W Q, ∃ z, Exec P X Y tape buildCmd s t z ∧ Same s z ∧
      Outside s z b p Q.card (nodes Q) ∧ z.reg 39=treeRounds Q ∧ Plan z D Q := by
  have lo : b ≤ addr b Q.card (nodes Q) := Nat.le_add_right _ _
  obtain ⟨u,eu,us,um,u31,u39⟩ := start_correct (Q:=Q) P X Y tape s
    (by omega) base.2.1 r30 root
  have ub : Base n u := ⟨(us 0 (by decide)).trans base.1,(us 1 (by decide)).trans base.2.1,
    (us 9 (by decide)).trans base.2.2⟩
  obtain ⟨v,hv,z,ez,zs,zf,zp⟩ := tree_correct P X Y (dropTape tape (logTime Q.card+6)) u
    cap sep fit hw bd ub ((us 24 (by decide)).trans r24) ((us 25 (by decide)).trans r25)
    ((us 30 (by decide)).trans r30) u31 u39 ((us 59 (by decide)).trans r59)
    (root.transport (fun _ _ _ => by rw [um]))
  refine ⟨logTime Q.card+6+v,Nat.add_le_add_left hv _,z,.seq eu ez,?_,?_,
    (zs 39 (by decide)).trans u39,zp⟩
  · intro j hj
    exact (zs j (by omega)).trans (us j hj)
  · intro x h1 h2
    rw [zf x h1 h2,um]

end XYSort.RAM.WT.TG
end

-- Solutions.TreeGenBudget
section
namespace XYSort.RAM.WT.TG
open MS Finset Filter
theorem build_le {R W : ℕ} {Q : Finset ℕ}
    (hr : 1 ≤ R) (wm : W ≤ R) (cn : Q.card ≤ R)
    (tn : nodes Q ≤ R) : buildTime W Q ≤ 1000*R^4 := by
  have rounds : treeRounds Q ≤ R := by
    have h := (Nat.lt_two_pow_self (n:=treeRounds Q+1)).trans_le
      (Nat.pow_le_pow_left (by decide : 2≤3) _)
    unfold nodes at tn;omega
  have cl : Nat.clog 2 Q.card ≤ R := by unfold treeRounds at rounds;omega
  have low : R ≤ R^3 := Nat.le_self_pow (by decide) _
  have high : R ≤ R^4 := Nat.le_self_pow (by decide) _
  have main : (11*Q.card+23)*(W*Q.card) ≤ 34*R^3 := calc
    _ ≤ (34*R)*(R*R) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul wm cn)
    _ = _ := by ring
  have all : (stepTime W Q.card+3)*nodes Q ≤ 100*R^4 := calc
    _ ≤ (100*R^3)*R := Nat.mul_le_mul (by unfold stepTime nodeTime;omega) tn
    _ = _ := by ring
  unfold buildTime logTime treeTime
  omega

structure Fast (n : ℕ) (Q : Finset ℕ) : Prop where
  time : buildTime (Trie.height (modelBits n+3)) Q ≤ n
  m : Q.card ≤ n
  w : Trie.height (modelBits n+3) ≤ n
  count : nodes Q ≤ n
  bd : ∀ y ∈ Q, y ≤ modelBits n+3

theorem fast_eventually :
    ∀ᶠ n : ℕ in atTop, ∀ H : Finset ℕ, H.card ≤ 72*(Lpar n)^22 → Fast n (choiceSet n H) := by
  filter_upwards [eventually_ge_atTop 2,eventually_plan_size,
    eventually_polylog (1000 * (2^6*(2^11)^4)^4) (180*4) (by decide)] with n hn plans poly
  intro H size
  let R := (2^6*(2^11)^4)*(ell n)^180
  let Q := choiceSet n H
  have poly' : 1000*R^4 ≤ n := by
    unfold R
    rw [mul_pow, ←pow_mul (ell n),← Nat.mul_assoc]
    exact poly
  have he : 0 < ell n := by have := (parameter_bounds hn).1;omega
  have hr : 1 ≤ R := by change 0 < R; unfold R;positivity
  have rs : R ≤ n := by have : R ≤ R^4 := Nat.le_self_pow (by decide) _;omega
  have cn : Q.card ≤ 2^10 * (ell n)^45 := Trie.model_candidate_bound hn H size
  have c : Q.card ≤ R := cn.trans
    (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right he (by decide)))
  have w : Trie.height (modelBits n+3) ≤ R := by
    have h := Trie.model_height hn
    have h' : ell n ≤ (ell n)^180 := Nat.le_self_pow (by decide) _
    unfold R;omega
  have tn : nodes Q ≤ R := (Nat.pow_le_pow_right (by decide : 0 < 3)
    (show treeRounds Q+1 ≤ treeRounds Q+2 by omega)).trans (plan_power hn Q cn)
  exact ⟨(build_le hr w c tn).trans poly',c.trans rs,w.trans rs,tn.trans rs,(plans H size).2.2⟩

theorem height_lt (D : ℕ) : D < 2^(Trie.height D) := Nat.le_pow_clog (by decide) (D+1)

theorem height_le (D : ℕ) : 2^(Trie.height D) ≤ 2*(D+1) := by
  unfold Trie.height
  by_cases big : 1<D+1
  · have pos := Nat.clog_pos (by decide : 1<2) big
    have prev := Nat.pow_pred_clog_lt_self (by decide : 1<2) big
    rw [← Nat.succ_pred_eq_of_pos pos,pow_succ];omega
  · have z : Nat.clog 2 (D+1) ≤ 0 := Nat.clog_le_of_le_pow (by simp;omega)
    rw [Nat.eq_zero_of_le_zero z,pow_zero];omega

variable {n b : ℕ} {Q : Finset ℕ}
theorem fast_space (hn : 120000000 ≤ n) (bits : modelBits n ≤ n^2)
    (small : Fast n Q) (P : Program) (hf : 70 ≤ P.factor) (fb : b ≤ n^69) :
    Room (radix P n) (modelBits n+3) (Trie.height (modelBits n+3)) (b+1) Q.card := by
  have high := radix_power_lt P n (a:=70) (by omega)
  have gap : 10*n^69 ≤ n^70 := by
    rw [show 70=69+1 by decide,pow_succ,mul_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  have e2 : n^2 ≤ n^69 := Nat.pow_le_pow_right (by omega) (by decide)
  have e3 : n^3 ≤ n^69 := Nat.pow_le_pow_right (by omega) (by decide)
  have en : n ≤ n^69 := Nat.le_self_pow (by decide) _
  have m := small.m
  have prod := Nat.mul_le_mul small.w small.m
  rw [← pow_two] at prod
  have key := Nat.mul_le_mul small.w (show modelBits n+3+1 ≤ n^2+4 by omega)
  rw [Nat.mul_add n,← Nat.pow_succ',show Nat.succ 2=3 by rfl] at key
  have sl := height_le (modelBits n+3)
  exact ⟨by omega,by omega,by omega,by omega,by omega⟩

theorem padding (hn : 120000000 ≤ n) (small : Fast n Q) :
    2*n + nodes Q*(Q.card+1) + 1 ≤ n^5 := by
  have me := Nat.mul_le_mul small.count (Nat.succ_le_succ small.m)
  rw [Nat.mul_succ n,←pow_two,Nat.succ_eq_add_one] at me
  have e2 : n ≤ n^2 := Nat.le_self_pow (by decide) _
  have e3 : 6*n^2 ≤ n^5 := by
    rw [show 5=3+2 by decide,pow_add]
    exact Nat.mul_le_mul_right _ ((show 6≤n by omega).trans (Nat.le_self_pow (by decide) _))
  omega

end XYSort.RAM.WT.TG
end

-- Solutions.ChoicesList
section
namespace XYSort.RAM.WT.TG
open Finset Trie Freq
theorem packed_row {s : Data} {p : ℕ} {H : Finset ℕ} (h : Packed s p H) :
    Row s p H.card H := by
  obtain ⟨xs,nd,rfl,len,mem⟩ := h
  exact ⟨xs,by rw [List.toFinset_card_of_nodup nd],nd,rfl,len,mem⟩

def roundsFor (D m : ℕ) := (height D+1)*3*m

def candidateAt (D : ℕ) (xs : List ℕ) (i : ℕ) :=
  let u := i/xs.length
  let j := u/3
  let h := idx xs i + (u%3+1)
  (D-h) / 2^j * 2^j

def choicesTo (D : ℕ) (xs : List ℕ) (i : ℕ) := (range i).image (candidateAt D xs)

theorem candidateAt_le (D : ℕ) (xs : List ℕ) (i : ℕ) :
    candidateAt D xs i ≤ D :=
  (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)

theorem choicesTo_le {D i : ℕ} {xs : List ℕ} {x : ℕ} (h : x ∈ choicesTo D xs i) :
    x ≤ D := by
  obtain ⟨u,_,rfl⟩ := mem_image.mp h
  exact candidateAt_le _ _ _

theorem choicesTo_step (D : ℕ) (xs : List ℕ) (i : ℕ) :
    choicesTo D xs (i+1) = insert (candidateAt D xs i) (choicesTo D xs i) := by
  rw [choicesTo,range_add_one,image_insert]; rfl

theorem choicesTo_card (D : ℕ) (xs : List ℕ) {i j : ℕ} (h : i ≤ j) :
    (choicesTo D xs i).card ≤ (choicesTo D xs j).card :=
  card_le_card (image_mono (candidateAt D xs) (range_mono h))

theorem choicesTo_full (D : ℕ) (xs : List ℕ) :
    choicesTo D xs (roundsFor D xs.length) = candidates D (depths D xs.toFinset) := by
  unfold choicesTo candidates
  ext x
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    have hlt := mem_range.mp hi
    unfold roundsFor at hlt
    have pos : 0<xs.length := Nat.pos_of_mul_pos_left (Nat.zero_le i |>.trans_lt hlt)
    have layer : i/xs.length < (height D+1)*3 := (Nat.div_lt_iff_lt_mul pos).mpr hlt
    have wh : i/xs.length/3 < height D+1 := (Nat.div_lt_iff_lt_mul (by decide)).mpr layer
    let f := i/xs.length%3
    refine mem_image.mpr ⟨(D-(idx xs i+(f+1)), i/xs.length/3),mem_product.mpr
      ⟨mem_biUnion.mpr ⟨idx xs i,List.mem_toFinset.mpr (idx_mem pos i),?_⟩,mem_range.mpr wh⟩,rfl⟩
    simp only [mem_insert,mem_singleton]
    unfold f; omega
  · intro h
    obtain ⟨⟨w,j⟩,hw,rfl⟩ := mem_image.mp h
    obtain ⟨dep,hj⟩ := mem_product.mp hw
    obtain ⟨s,hs,hw⟩ := mem_biUnion.mp dep
    simp only [mem_insert,mem_singleton] at hw
    have jh : j<height D+1 := mem_range.mp hj
    have e : ∃ f < 3, w=D-(s+(f+1)) := by
      rcases hw with h|h|h
      · exact ⟨0,by decide,h⟩
      · exact ⟨1,by decide,h⟩
      · exact ⟨2,by decide,h⟩
    obtain ⟨f,hf,rfl⟩ := e
    obtain ⟨i,hi,hq,hx⟩ := index_exists (List.mem_toFinset.mp hs) (j*3+f)
    have hj' : j*3+f+1 ≤ (height D+1)*3 := by omega
    refine mem_image.mpr ⟨i,mem_range.mpr (hi.trans_le (Nat.mul_le_mul_right _ hj')),?_⟩
    simp only [candidateAt,hq,hx,show (j*3+f)%3=f by omega,show (j*3+f)/3=j by omega]

end XYSort.RAM.WT.TG
end

-- Solutions.TreeGenLayout
section
namespace XYSort.RAM.WT.TG
open MS Finset Filter Endpt
def span (n : ℕ) := 2*n+n*n^5

def src (n a i : ℕ) := a+i*(modelBits n+1)

def slot (n g i : ℕ) := g+2*n+i*n^5

structure Layout (n a g : ℕ) : Prop where
  lo : 1+53*n^2 ≤ g
  sep : a+n*(modelBits n+1) ≤ g
  hi : g+2*n+n*n^5 ≤ n^69

variable {n a g i j p : ℕ}
theorem slot_gap (n g : ℕ) (h : j < i) : slot n g j + n^5 ≤ slot n g i := by
  have := Nat.mul_le_mul_right (n^5) h
  change (j+1)*n^5 ≤ _ at this
  rw [Nat.succ_mul] at this
  unfold slot;omega

theorem slot_lo (n g i : ℕ) : g+2*n ≤ slot n g i := Nat.le_add_right _ _

theorem src_bound (lay : Layout n a g) (hi : i < n) : src n a i + (modelBits n+1) ≤ g := by
  have le := Nat.mul_le_mul_right (modelBits n+1) (show i+1≤n from hi)
  rw [Nat.succ_mul] at le
  unfold src
  have := lay.sep
  omega

theorem end_space (hn : 120000000 ≤ n) : n^69 < n^70 := by
  have h : 2*n^69 ≤ n^70 := by
    rw [show 70=69+1 by decide,pow_succ,mul_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  have : n ≤ n^69 := Nat.le_self_pow (by decide) _
  omega

def Preserve (s z : Data) :=
  ∀ j, j<2 ∨ j=9 ∨ j=24 ∨ j=25 ∨ 40≤j ∧ j≤52 ∨ 80≤j → z.reg j=s.reg j

theorem Preserve.base {s z : Data} (h : Preserve s z) (hs : Base n s) : Base n z :=
  ⟨(h 0 (by decide)).trans hs.1,(h 1 (by decide)).trans hs.2.1,(h 9 (by decide)).trans hs.2.2⟩

variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
set_option maxHeartbeats 1800000 in
theorem dir_setup (col : Bool) (hn : 120000000 ≤ n) (hf : 70 ≤ P.factor)
    (lay : Layout n a g) (hi : i < n) (base : Base n s)
    (r24 : s.reg 24=modelBits n+3) (r51 : s.reg 51=a) (r52 : s.reg 52=i+1)
    (rd : s.reg (dir col)=g) :
    ∃ z, Exec P X Y tape (straight (setupDir col)) s 15 z ∧ Preserve s z ∧ z.mem=s.mem ∧
      z.reg 26=src n a i ∧ z.reg 30=slot n g i+2*n ∧ z.reg 53=g+2*i ∧ z.reg 59=slot n g i := by
  have high := (end_space hn).trans (radix_power_lt P n (a:=70) (by omega))
  have cap := lay.hi
  have source := src_bound lay hi
  have before := slot_lo n g i
  have gap : slot n g i+n^5 ≤ n^69 := (slot_gap n g hi).trans cap
  have le2 : 2*n ≤ n^5 := by
    rw [show 5=4+1 by decide,pow_succ]
    exact Nat.mul_le_mul_right _ ((show 2 ≤ n by omega).trans (Nat.le_self_pow (by decide) _))
  have f5 : n^5 < radix P n := by omega
  have f4 : n^4 < radix P n := (Nat.pow_le_pow_right (by omega) (by decide)).trans_lt f5
  have f2 : n^2 < radix P n := (Nat.pow_le_pow_right (by omega) (by decide)).trans_lt f5
  have fi : i < radix P n := by omega
  have f30 : slot n g i+2*n < radix P n := by omega
  have f59 : slot n g i < radix P n := by omega
  have f59' : g+2*n < radix P n := by omega
  have fn : 2*n < radix P n := by omega
  have fp : i*n^5 < radix P n := by unfold slot at f59;omega
  have f53 : g+2*i < radix P n := by omega
  have f53' : 2*i < radix P n := by omega
  have f26 : src n a i < radix P n := by omega
  have f26' : i*(modelBits n+1) < radix P n := by unfold src at f26;omega
  have fb : modelBits n+1 < radix P n := by omega
  have fb' : modelBits n+2 < radix P n := by
    have low := lay.lo
    have slotN : n ≤ n*n^5 := Nat.le_mul_of_pos_right n (Nat.pow_pos (by omega))
    omega
  have sub : i+1+radix P n-1=i+radix P n := by omega
  have sub1 : modelBits n+3+radix P n-1=modelBits n+2+radix P n := by omega
  have sub2 : modelBits n+2+radix P n-1=modelBits n+1+radix P n := by omega
  have mul2 : n*n=n^2 := (pow_two _).symm
  have mul4 : n^2*n^2=n^4 := (pow_add n 2 2).symm
  have mul5 : n^4*n=n^5 := (pow_succ n 4).symm
  have dr : 80 ≤ dir col := by unfold dir;split <;> decide
  refine ⟨_,straight_exec P X Y (setupDir col) tape s,?_,rfl,?_⟩
  · intro j hj
    simp only [setupDir,calculate,Prim.eval,Data.write,if_false,show j≠2 by omega,
      show j≠3 by omega,show j≠4 by omega,show j≠5 by omega,show j≠26 by omega,
      show j≠30 by omega,show j≠53 by omega,show j≠59 by omega]
  · unfold src at f26 ⊢
    unfold slot at f30 f59 ⊢
    simp (config := {decide:=true}) only [setupDir,calculate,Prim.eval,Data.write,Op.eval,
      if_false,if_true,base.1,base.2.1,r24,r51,r52,rd,sub,sub1,sub2,Nat.add_mod_right,
      show dir col≠2 by omega,show dir col≠3 by omega,show dir col≠4 by omega,
      show dir col≠5 by omega,show dir col≠26 by omega,show dir col≠30 by omega,
      show dir col≠53 by omega,show dir col≠59 by omega,
      Nat.mod_eq_of_lt fb,Nat.mod_eq_of_lt fb',Nat.mod_eq_of_lt fi,Nat.mod_eq_of_lt f26',
      Nat.mod_eq_of_lt f26,mul2,mul4,mul5,Nat.mod_eq_of_lt f2,Nat.mod_eq_of_lt f4,
      Nat.mod_eq_of_lt f5,Nat.mod_eq_of_lt fp,← two_mul,Nat.mod_eq_of_lt fn,
      Nat.mod_eq_of_lt f59',Nat.mod_eq_of_lt f59,Nat.mod_eq_of_lt f30,
      Nat.mod_eq_of_lt f53',Nat.mod_eq_of_lt f53,and_self]

end XYSort.RAM.WT.TG
end

-- Solutions.TreeGenBlock
section
namespace XYSort.RAM.WT.TG
open MS Finset Filter Endpt
def ChoicePass (n : ℕ) (cmd : Cmd) : Prop :=
  ∀ (P : Program), 70 ≤ P.factor → ∀ (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
    (s : Data) (a b : ℕ) (H : Finset ℕ),
    a ≤ n^69 → b ≤ n^69 → Apart a (H.card+1) b ((choiceSet n H).card+1) →
    H.card ≤ 72*(Lpar n)^22 → (∀ h ∈ H, h+3 ≤ modelBits n+3) → Base n s →
    s.reg 24=modelBits n+3 → s.reg 25=Trie.height (modelBits n+3) →
    s.reg 26=a → s.reg 30=b → Freq.Packed s a H →
    ∃ t ≤ n, ∃ z, Exec P X Y tape cmd s t z ∧ Stable s z 23 ∧
      Frame s z b ((choiceSet n H).card+1) ∧ Freq.Packed z b (choiceSet n H)

structure Inputs (n : ℕ) (H : Finset ℕ) : Prop where
  size : H.card ≤ 72*(Lpar n)^22
  scale : ∀ h ∈ H, h+3 ≤ modelBits n+3

structure Large (n : ℕ) : Prop where
  hn : 120000000 ≤ n
  bits : modelBits n ≤ n^2
  maxRows : 72*(Lpar n)^22 ≤ modelBits n
  fast : ∀ H : Finset ℕ, H.card ≤ 72*(Lpar n)^22 → Fast n (choiceSet n H)

theorem large_eventually : ∀ᶠ n : ℕ in atTop, Large n := by
  filter_upwards [eventually_ge_atTop 120000000,modelBits_eventually,
    eventually_polylog 72 (2*22) (by decide),fast_eventually] with n hn bits row fast
  have lim : n ≤ modelBits n := by
    have he := (parameter_bounds (show 2≤n by omega)).1
    have x : n ≤ 120000000*n := Nat.le_mul_of_pos_left _ (by decide)
    have y : 120000000*n ≤ 120000000*n*ell n := Nat.le_mul_of_pos_right _ (by omega)
    rw [modelBits,if_pos hn];omega
  rw [pow_mul] at row
  exact ⟨hn,bits.1,row.trans lim,fast⟩

variable {n a g i p : ℕ} {H : Finset ℕ} {cmd : Cmd}
  (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
theorem block_correct (hf : 70 ≤ P.factor) (lg : Large n)
    (pass : ChoicePass n cmd) (small : Inputs n H) (base : Base n s)
    (sep : a+(modelBits n+1) ≤ p) (lim : p+n^5 ≤ n^69)
    (r24 : s.reg 24=modelBits n+3) (r25 : s.reg 25=Trie.height (modelBits n+3))
    (r26 : s.reg 26=a) (r30 : s.reg 30=p+2*n) (r59 : s.reg 59=p)
    (pack : Freq.Packed s a H) :
    ∃ t ≤ 2*n, ∃ z, Exec P X Y tape (blockCmd cmd) s t z ∧ Same s z ∧
      Frame s z p (n^5) ∧ z.reg 39=treeRounds (choiceSet n H) ∧
      AtPlan z p (modelBits n+3) (choiceSet n H) := by
  let Q := choiceSet n H
  have fast : Fast n Q := lg.fast H small.size
  have pad := padding lg.hn fast
  have srcSize := small.size.trans lg.maxRows
  have srcBound : a ≤ n^69 := by omega
  have endBound : p+2*n ≤ n^69 := by omega
  obtain ⟨t,ht,u,eu,us,uf,up⟩ := pass P hf X Y tape s a (p+2*n) H srcBound endBound
    (Or.inl (by omega)) small.size small.scale base r24 r25 r26 r30 pack
  have ub : Base n u := ⟨(us 0 (by decide)).trans base.1,(us 1 (by decide)).trans base.2.1,
    (us 9 (by decide)).trans base.2.2⟩
  have cap := fast_space lg.hn lg.bits fast P hf endBound
  have upper : addr (p+2*n) Q.card (nodes Q)+1 ≤ p+n^5 := by unfold addr;omega
  have high := (end_space lg.hn).trans (radix_power_lt P n (a:=70) (by omega))
  obtain ⟨v,hv,z,ez,zs,zf,z39,zp⟩ := build_correct (p:=p) P X Y (dropTape tape t) u cap
    (by have := fast.count;omega) (by omega) (height_lt _) fast.bd ub
    ((us 24 (by decide)).trans r24) ((us 25 (by decide)).trans r25)
    ((us 30 (by decide)).trans r30) ((us 59 (by decide)).trans r59) (packed_row up)
  have same : Same s z := fun j hj => (zs j hj).trans (us j (by omega))
  have fit := fast.time
  refine ⟨t+v,by omega,z,.seq eu ez,same,?_,z39,?_⟩
  · intro x hx
    have count := fast.count
    have lo : 1 ≤ nodes Q := Nat.pow_pos (by decide)
    have size : Q.card+1 ≤ nodes Q*(Q.card+1) := Nat.le_mul_of_pos_left _ lo
    have lo' : p+2*nodes Q ≤ p+2*n := by omega
    rw [zf x (by omega) (by omega)]
    apply uf x
    change x < p+2*n ∨ p+2*n+(Q.card+1) ≤ x
    omega
  · intro j hj
    have pr := zp j hj
    rw [same 59 (by decide),r59] at pr
    exact pr

end XYSort.RAM.WT.TG
end

-- Solutions.TreeGenGuide
section
namespace XYSort.RAM.WT.TG
open MS Finset Endpt
def Entry (s : Data) (n g i : ℕ) (H : Finset ℕ) :=
  s.mem (g+2*i)=treeRounds (choiceSet n H) ∧ s.mem (g+2*i+1)=slot n g i ∧
    AtPlan s (slot n g i) (modelBits n+3) (choiceSet n H)

variable {n a g i j p : ℕ} {H : Finset ℕ} {cmd : Cmd}
  (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
theorem header_correct (fit : g+2*i+1 < radix P n) (one : s.reg 1=1)
    (r39 : s.reg 39=treeRounds (choiceSet n H)) (r53 : s.reg 53=g+2*i)
    (r59 : s.reg 59=slot n g i) (hi : i < n)
    (plan : AtPlan s (slot n g i) (modelBits n+3) (choiceSet n H)) :
    ∃ z, Exec P X Y tape (straight headerList) s 3 z ∧ Stable s z 2 ∧
      Frame s z (g+2*i) 2 ∧ Entry z n g i H := by
  let z := calculate P X Y tape s headerList
  have mem (x : ℕ) : z.mem x =
      if x=g+2*i+1 then slot n g i else if x=g+2*i then treeRounds (choiceSet n H)
        else s.mem x := by
    simp (config := {decide:=true}) only [z,headerList,calculate,Prim.eval,Data.write,
      Data.store,Op.eval,if_false,if_true,one,r39,r53,r59,Nat.mod_eq_of_lt fit]
  have fr : Frame s z (g+2*i) 2 := by
    intro x hx;rw [mem,if_neg (by omega),if_neg (by omega)]
  refine ⟨z,straight_exec P X Y headerList tape s,?_,fr,?_,?_,?_⟩
  · intro k hk
    simp only [z,headerList,calculate,Prim.eval,Data.write,Data.store,if_false,show k≠2 by omega]
  · rw [mem,if_neg (by omega),if_pos rfl]
  · rw [mem,if_pos rfl]
  · intro k hk
    have pos := slot_lo n g i
    change z.mem (slot n g i+2*k)=_ ∧ z.mem (slot n g i+2*k+1)=_
    rw [fr _ (by omega),fr _ (by omega)]
    exact plan k hk

theorem entry_correct (col : Bool) (hf : 70 ≤ P.factor) (lg : Large n)
    (pass : ChoicePass n cmd) (small : Inputs n H) (base : Base n s)
    (lay : Layout n a g) (hi : i<n)
    (r24 : s.reg 24=modelBits n+3) (r25 : s.reg 25=Trie.height (modelBits n+3))
    (r51 : s.reg 51=a) (r52 : s.reg 52=i+1) (rd : s.reg (dir col)=g)
    (pack : Freq.Packed s (src n a i) H) :
    ∃ t ≤ 2*n+18, ∃ z, Exec P X Y tape (entryCmd col cmd) s t z ∧ Preserve s z ∧
      (∀ x, Away (g+2*i) 2 x → Away (slot n g i) (n^5) x → z.mem x=s.mem x) ∧
      Entry z n g i H := by
  obtain ⟨u,eu,us,um,u26,u30,u53,u59⟩ := dir_setup P X Y tape s col lg.hn hf lay hi
    base r24 r51 r52 rd
  have bound : slot n g i+n^5 ≤ n^69 := (slot_gap n g hi).trans lay.hi
  have start := slot_lo n g i
  have pu : Freq.Packed u (src n a i) H := by
    obtain ⟨xs,nd,eq,len,mem⟩ := pack
    exact ⟨xs,nd,eq,by rw [um,len],fun x hx => by rw [um,mem x hx]⟩
  obtain ⟨t,ht,v,ev,vs,vf,v39,vp⟩ := block_correct (p:=slot n g i) P X Y
    (dropTape tape 15) u hf lg pass small (us.base base)
    ((src_bound lay hi).trans (by omega)) bound ((us 24 (by decide)).trans r24)
    ((us 25 (by decide)).trans r25) u26 u30 u59 pu
  have high := (end_space lg.hn).trans (radix_power_lt P n (a:=70) (by omega))
  obtain ⟨z,ez,zs,zf,ze⟩ := header_correct (g:=g) P X Y (dropTape (dropTape tape 15) t) v
    (by omega) ((vs 1 (by decide)).trans (us.base base).2.1) v39
    ((vs 53 (by decide)).trans u53) ((vs 59 (by decide)).trans u59) hi vp
  refine ⟨15+(t+3),by omega,z,.seq eu (.seq ev ez),?_,?_,ze⟩
  · intro j hj
    exact (zs j (by omega)).trans ((vs j (by omega)).trans (us j hj))
  · intro x hx hy
    rw [zf x hx,vf x hy,um]

theorem Entry.guide {s : Data} (lg : Large n) (small : Inputs n H)
    (lay : Layout n a g) (hi : i<n) (entry : Entry s n g i H) :
    Guide n s (g+2*i) (choiceSet n H) := by
  obtain ⟨depth,ptr,plan⟩ := entry
  have hi' := end_space lg.hn
  have pos := slot_lo n g i
  have bound : slot n g i+n^5 ≤ n^69 := (slot_gap n g hi).trans lay.hi
  have lo := lay.lo
  have hn := lg.hn
  have room : 2*n+3 ≤ n^5 := by
    have lim : 3*n ≤ n^5 := by
      rw [show 5=4+1 by decide,pow_succ]
      exact Nat.mul_le_mul_right _ ((show 3 ≤ n by omega).trans (Nat.le_self_pow (by decide) _))
    omega
  have fast := (lg.fast H small.size).count
  have rlt : treeRounds (choiceSet n H) ≤ n := by
    have h := (Nat.lt_two_pow_self (n:=treeRounds (choiceSet n H)+1)).trans_le
      (Nat.pow_le_pow_left (by decide : 2≤3) _)
    unfold nodes at fast;omega
  refine ⟨by omega,by omega,depth,by omega,by omega,by omega,?_⟩
  rw [ptr]
  exact plan

theorem Entry.move {s z : Data} (lg : Large n) (small : Inputs n H)
    (entry : Entry s n g i H)
    (head : ∀ x, g+2*i ≤ x → x < g+2*i+2 → z.mem x=s.mem x)
    (body : ∀ x, slot n g i ≤ x → x < slot n g i+n^5 → z.mem x=s.mem x) :
    Entry z n g i H := by
  obtain ⟨depth,ptr,plan⟩ := entry
  refine ⟨(head _ (by omega) (by omega)).trans depth,(head _ (by omega) (by omega)).trans ptr,?_⟩
  intro j hj
  have fast := lg.fast H small.size
  have pad := padding lg.hn fast
  have cnt := fast.count
  change j < nodes (choiceSet n H) at hj
  change z.mem (slot n g i+2*j)=_ ∧ z.mem (slot n g i+2*j+1)=_
  rw [body _ (by omega) (by omega),body _ (by omega) (by omega)]
  exact plan j hj

end XYSort.RAM.WT.TG
end

-- Solutions.ChoicesPush
section
namespace XYSort.RAM.WT.TG
open Finset MS Freq
private theorem times_one (xs : List ℕ) (c : ℕ) : times xs 1 c = 0 ↔ c ∉ xs := by
  rw [times,List.length_eq_zero_iff]
  simp [List.filter_eq_nil_iff]
  exact ⟨fun h hc => h _ hc rfl, fun h a ha e => h (e ▸ ha)⟩

variable {n p c m : ℕ} {H : Finset ℕ}
  (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
theorem pushKey_correct (fit : p+m+2 < radix P n) (cap : (insert c H).card ≤ m)
    (small : ∀ y∈H, y < radix P n)
    (one : s.reg 1=1) (zero : s.reg 9=0) (r4 : s.reg 4=1) (r5 : s.reg 5=0)
    (r7 : s.reg 7=c) (r8 : s.reg 8=1)
    (r22 : s.reg 22=p+1) (r23 : s.reg 23=H.card) (r30 : s.reg 30=p)
    (pack : Packed s p H) :
    ∃ t ≤ 11*m+7, ∃ z, Exec P X Y tape pushKey s t z ∧ Stable s z 5 ∧
      Frame s z p (m+1) ∧ Packed z p (insert c H) := by
  have size := pack.size
  have lim : H.card ≤ m := (card_le_card (subset_insert c H)).trans cap
  obtain ⟨xs,nd,hx,len,mem⟩ := pack
  have l : xs.length=H.card := len.symm.trans size
  obtain ⟨t,ht,a,run,keep,am,cnt⟩ := count_correct P X Y tape s (p+1) 1 c xs
    (by omega) (fun y h => small y (by rw [←hx];exact List.mem_toFinset.mpr h))
    one r4 r5 r7 r8 r22 (r23.trans l.symm) mem
  have one' := (keep 1 (by decide)).trans one
  have zero' := (keep 9 (by decide)).trans zero
  have ap : Packed a p H := ⟨xs,nd,hx,by rw [am,len],fun i hi => by rw [am,mem i hi]⟩
  have a7 := (keep 7 (by decide)).trans r7
  have a22 := (keep 22 (by decide)).trans r22
  have a23 := (keep 23 (by decide)).trans r23
  have a30 := (keep 30 (by decide)).trans r30
  by_cases h : c ∈ H
  · have nz : times xs 1 c ≠ 0 := fun e =>
      (times_one xs c).mp e (List.mem_toFinset.mp (hx.symm ▸ h))
    refine ⟨t+2,by omega,a,.seq run (.ifFalse (by omega) .skip),keep,
      fun i _ => congrFun am i,?_⟩
    rwa [insert_eq_of_mem h]
  · have eq : times xs 1 c = 0 := (times_one xs c).mpr (by simpa [←hx] using h)
    rw [card_insert_of_notMem h] at cap
    let w := dropTape (dropTape tape t) 1
    let z := calculate P X Y w a saveKey
    have write (j : ℕ) : z.mem j = if j=p then H.card+1 else
        if j=p+1+H.card then c else a.mem j := by
      simp (config := {decide:=true}) only [z,calculate,saveKey,Prim.eval,Data.write,Data.store,
        Op.eval,if_true,if_false,a22,a23,a7,a30,one',
        Nat.mod_eq_of_lt (show p+1+H.card<radix P n by omega),
        Nat.mod_eq_of_lt (show H.card+1<radix P n by omega)]
    refine ⟨t+5,by omega,z,.seq run (.ifTrue (by omega) (straight_exec P X Y saveKey w a)),?_,?_,?_⟩
    · intro j hj
      simp only [z,calculate,saveKey,Prim.eval,Data.write,Data.store,if_false,
        show j≠2 by omega,show j≠3 by omega,keep j hj]
    · intro j hj
      rw [write,if_neg (by omega),if_neg (by omega),am]
    · apply ap.push h
      · rw [write,if_pos rfl,ap.size]
      · rw [ap.size,write,if_neg (by omega),if_pos rfl]
      · intro i hi
        rw [ap.size] at hi
        rw [write,if_neg (by omega),if_neg (by omega)]

end XYSort.RAM.WT.TG
end

-- Solutions.ChoicesFetch
section
namespace XYSort.RAM.WT.TG
open Finset Trie MS Freq
def keepChoice (s z : Data) :=
  ∀ k, k<2 ∨ k=9 ∨ 8<k ∧ k≠23 → z.reg k = s.reg k

variable {n D b p i : ℕ} {xs : List ℕ} {H : Finset ℕ}
  (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
set_option maxHeartbeats 900000 in
theorem fetchOps_correct (hi : i < roundsFor D xs.length)
    (lim : roundsFor D xs.length + 1 < radix P n)
    (wide : 2^(height D)<radix P n) (fit : D+3 < radix P n)
    (src : b+xs.length+1 < radix P n) (size : H.card < radix P n)
    (bd : ∀ x ∈ xs, x+3 ≤ D)
    (one : s.reg 1=1) (r18 : s.reg 18=3) (r19 : s.reg 19=xs.length)
    (r20 : s.reg 20=1+i) (r24 : s.reg 24=D) (r26 : s.reg 26=b) (r30 : s.reg 30=p)
    (arr : Count.At s (b+1) xs) (out : Packed s p H) :
    ∃ z, Exec P X Y tape (straight fetchOps) s 18 z ∧ keepChoice s z ∧ z.mem=s.mem ∧
      z.reg 4=1 ∧ z.reg 5=0 ∧ z.reg 7=candidateAt D xs i ∧ z.reg 8=1 ∧ z.reg 23=H.card := by
  have fi : i < radix P n := by omega
  unfold roundsFor at hi
  have pos : 0<xs.length := Nat.pos_of_mul_pos_left (Nat.zero_le i |>.trans_lt hi)
  have layer : i/xs.length < (height D+1)*3 := (Nat.div_lt_iff_lt_mul pos).mpr hi
  have hj : i/xs.length/3 < height D+1 := (Nat.div_lt_iff_lt_mul (by decide)).mpr layer
  let u := i/xs.length
  let j := u/3
  let h := idx xs i + (u%3+1)
  have bnd := bd (idx xs i) (idx_mem pos i)
  have le : h ≤ D := by unfold h; omega
  have read : s.mem (b+(i%xs.length+1)) = idx xs i := by
    have hi' := Nat.mod_lt i pos
    rw [show b+(i%xs.length+1) = b+1+i%xs.length by omega,arr _ hi']
    simp only [idx,List.getElem?_eq_getElem hi',Option.getD_some]
  have dec : (1+i+radix P n-1)%radix P n=i := by
    rw [show 1+i+radix P n-1=i+radix P n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt fi]
  have dif : (D+radix P n-h)%radix P n=D-h := by
    rw [show D+radix P n-h=D-h+radix P n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  have fm := Nat.mod_lt i pos
  have f1 : 1 < radix P n := by omega
  have fu : u < radix P n := (Nat.div_le_self _ _).trans_lt fi
  have fj : j < radix P n := (Nat.div_le_self _ _).trans_lt fu
  have fw : 2^j < radix P n :=
    (Nat.pow_le_pow_right (by decide : 0<2) (show j ≤ height D from Nat.le_of_lt_succ hj)).trans_lt wide
  have fk : (D-h) / 2^j < radix P n := (Nat.div_le_self _ _).trans_lt (by omega)
  have fx : (D-h) / 2^j * 2^j < radix P n := (candidateAt_le D xs i).trans_lt (by omega)
  unfold j h at *
  unfold u at *
  refine ⟨_,straight_exec P X Y fetchOps tape s,?_,rfl,?_⟩
  · intro k hk
    simp only [fetchOps,calculate,Prim.eval,Data.write,if_false,show k ≠ 2 by omega,
      show k ≠ 3 by omega,show k ≠ 4 by omega,show k ≠ 5 by omega,show k ≠ 7 by omega,
      show k ≠ 8 by omega,show k ≠ 23 by omega]
  simp (config := {decide:=true}) only [fetchOps,calculate,Prim.eval,Data.write,Op.eval,
    if_false,if_true,one,r18,r19,r20,r24,r26,r30,dec,
    Nat.mod_eq_of_lt (show i%xs.length<radix P n by omega),
    Nat.mod_eq_of_lt (show i%xs.length+1<radix P n by omega),
    Nat.mod_eq_of_lt (show b+(i%xs.length+1)<radix P n by omega),read,
    Nat.mod_eq_of_lt (show idx xs i<radix P n by omega),
    Nat.mod_eq_of_lt fu,Nat.mod_eq_of_lt (show i/xs.length%3<radix P n by omega),
    Nat.mod_eq_of_lt (show i/xs.length%3+1<radix P n by omega),
    Nat.mod_eq_of_lt (show idx xs i+(i/xs.length%3+1)<radix P n by omega),dif,Nat.mod_eq_of_lt fj,
    Nat.shiftLeft_eq,one_mul,Nat.mod_eq_of_lt fw,Nat.mod_eq_of_lt fk,Nat.mod_eq_of_lt fx,
    Nat.mod_eq_of_lt f1,Nat.zero_mod,out.size,Nat.mod_eq_of_lt size,candidateAt,and_self]

end XYSort.RAM.WT.TG
end

-- Solutions.ChoicesLoop
section
namespace XYSort.RAM.WT.TG
open Finset Trie MS Freq
variable {n D b p m : ℕ} {xs : List ℕ}
  (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
private theorem initChoice_correct (lim : roundsFor D xs.length + 1 < radix P n)
    (levels : (height D+1)*3 < radix P n)
    (src : b+xs.length+1 < radix P n) (dest : p+m+2 < radix P n)
    (base : Base n s) (r25 : s.reg 25=height D) (r26 : s.reg 26=b)
    (r30 : s.reg 30=p) (len : s.mem b = xs.length) :
    ∃ z, Exec P X Y tape (straight choiceInit) s 8 z ∧ Stable s z 23 ∧
      Frame s z p (m+1) ∧ Packed z p ∅ ∧ z.reg 18=3 ∧ z.reg 19=xs.length ∧
      z.reg 20=1 ∧ z.reg 21=roundsFor D xs.length ∧ z.reg 22=p+1 := by
  let z := calculate P X Y tape s choiceInit
  have wr (j : ℕ) : z.mem j = if j=p then 0 else s.mem j := by
    simp (config := {decide:=true}) only [z,choiceInit,calculate,Prim.eval,Data.write,
      Data.store,if_false,r30,base.2.2]
  refine ⟨z,straight_exec P X Y choiceInit tape s,?_,?_,?_,?_⟩
  · intro j hj
    simp only [z,choiceInit,calculate,Prim.eval,Data.write,Data.store,if_false,
      show j≠18 by omega,show j≠19 by omega,show j≠20 by omega,show j≠21 by omega,
      show j≠22 by omega]
  · intro j hj
    rw [wr,if_neg (by omega)]
  · exact ⟨[],by simp,rfl,by simp [wr],fun i hi => False.elim (by simp at hi)⟩
  unfold roundsFor at lim ⊢
  simp (config := {decide:=true}) only [z,choiceInit,calculate,Prim.eval,Data.write,Data.store,
    Op.eval,if_true,if_false,r25,r26,r30,base.2.1,len,Nat.mod_eq_of_lt (show 3<radix P n by omega),
    Nat.mod_eq_of_lt (show 1<radix P n by omega),Nat.mod_eq_of_lt (show xs.length<radix P n by omega),
    Nat.mod_eq_of_lt (show height D+1<radix P n by omega),Nat.mod_eq_of_lt levels,
    Nat.mod_eq_of_lt (show (height D+1)*3*xs.length<radix P n by omega),
    Nat.mod_eq_of_lt (show p+1<radix P n by omega),and_self]

set_option maxHeartbeats 900000 in
theorem choices_raw (lim : roundsFor D xs.length + 1 < radix P n)
    (levels : (height D+1)*3 < radix P n)
    (wide : 2^(height D)<radix P n) (fit : D+3 < radix P n)
    (src : b+xs.length+1 < radix P n) (dest : p+m+2 < radix P n)
    (cap : (choicesTo D xs (roundsFor D xs.length)).card ≤ m)
    (sep : Apart b (xs.length+1) p (m+1)) (bd : ∀ x ∈ xs, x+3 ≤ D)
    (base : Base n s) (r24 : s.reg 24=D) (r25 : s.reg 25=height D)
    (r26 : s.reg 26=b) (r30 : s.reg 30=p)
    (len : s.mem b = xs.length) (arr : Count.At s (b+1) xs) :
    ∃ t ≤ (11*m+28)*roundsFor D xs.length+10, ∃ z,
      Exec P X Y tape choicesCmd s t z ∧ Stable s z 23 ∧ Frame s z p (m+1) ∧
        Packed z p (candidates D (depths D xs.toFinset)) := by
  obtain ⟨a,first,keep,frame,empty,a18,a19,a20,a21,a22⟩ :=
    initChoice_correct P X Y tape s lim levels src dest base r25 r26 r30 len
  let I (i : ℕ) (q : Data) := Stable s q 23 ∧ Frame s q p (m+1) ∧
    Packed q p (choicesTo D xs i) ∧ q.reg 18=3 ∧ q.reg 19=xs.length ∧ q.reg 22=p+1
  have init : I 0 a := by
    refine ⟨keep,frame,?_,a18,a19,a22⟩
    simpa [choicesTo] using empty
  have next (i : ℕ) (hi : i < roundsFor D xs.length) (q : Data) (u : ℕ → Fin (radix P n))
      (q20 : q.reg 20=1+i) (q21 : q.reg 21=1+roundsFor D xs.length-1) (one : q.reg 1=1)
      (inv : I i q) :
      ∃ t z, Exec P X Y u choiceBody q t z ∧ 0 ≤ t ∧ t ≤ 11*m+25 ∧
        z.reg 20=1+i ∧ z.reg 21=1+roundsFor D xs.length-1 ∧ z.reg 1=1 ∧
        I (i+1) (z.write (radix P n) 20 (1+i+1)) := by
    obtain ⟨sq,fq,out,q18,q19,q22⟩ := inv
    have qarr : Count.At q (b+1) xs := by
      intro j hj
      rw [fq _ (by unfold Apart at sep;omega),arr j hj]
    have old := (choicesTo_card D xs hi.le).trans cap
    have new := (choicesTo_card D xs hi).trans cap
    rw [choicesTo_step] at new
    have q30 := (sq 30 (by decide)).trans r30
    obtain ⟨v,read,sv,mv,v4,v5,v7,v8,v23⟩ :=
      fetchOps_correct P X Y u q hi lim wide fit src (by omega : (choicesTo D xs i).card < radix P n)
        bd one q18 q19 q20 ((sq 24 (by decide)).trans r24) ((sq 26 (by decide)).trans r26)
        q30 qarr out
    obtain ⟨t,ht,z,act,sz,fz,res⟩ :=
      pushKey_correct P X Y (dropTape u 18) v dest new (fun y h => (choicesTo_le h).trans_lt (by omega))
        ((sv 1 (by decide)).trans one) ((sv 9 (by decide)).trans ((sq 9 (by decide)).trans base.2.2))
        v4 v5 v7 v8 ((sv 22 (by decide)).trans q22) v23 ((sv 30 (by decide)).trans q30)
        (out.move (fun _ _ => congrFun mv _))
    have kz : keepChoice q z := fun j hj => (sz j (by omega)).trans (sv j hj)
    refine ⟨18+t,z,.seq read act,by omega,by omega,(kz 20 (by decide)).trans q20,
      (kz 21 (by decide)).trans q21,(kz 1 (by decide)).trans one,?_,?_,?_,
      (kz 18 (by decide)).trans q18,(kz 19 (by decide)).trans q19,(kz 22 (by decide)).trans q22⟩
    · intro j hj
      simp only [Data.write,if_neg (show j≠20 by omega)]
      exact (kz j (by omega)).trans (sq j hj)
    · intro j hj
      change z.mem j=s.mem j
      rw [fz j hj,mv,fq j hj]
    · rw [choicesTo_step]
      exact res.move (fun _ _ => rfl)
  obtain ⟨u,z,loop,_,hu,_,_,_,keep',frame',res,_⟩ :=
    exec_range_bounds (cur:=20) (last:=21) (one:=1) (base:=1) (m:=roundsFor D xs.length)
      P X Y (dropTape tape 8) a choiceBody I (fun _ => 0) (fun _ => 11*m+25)
      (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
      ((keep 1 (by decide)).trans base.2.1) init next
  rw [rangeCost_const,Nat.add_assoc (11*m) 25 3] at hu
  change u ≤ (11*m+28)*roundsFor D xs.length+2 at hu
  rw [choicesTo_full] at res
  exact ⟨8+u,by omega,z,.seq first loop,keep',frame',res⟩

end XYSort.RAM.WT.TG
end

-- Solutions.Choices
section
namespace XYSort.RAM.WT.TG
open Finset Trie MS Freq Filter
theorem choices_budget : ∀ᶠ n : ℕ in atTop, 100000000 * Lpar n ^ 45 ≤ n := by
  simp only [Lpar,←pow_mul]
  exact eventually_polylog _ _ (by decide)

theorem choices_rounds {n : ℕ} (hn : 2 ≤ n) {H : Finset ℕ}
    (small : H.card ≤ 72*Lpar n^22) :
    roundsFor (modelBits n+3) H.card ≤ 864*(ell n)^45 := by
  unfold roundsFor
  apply (Nat.mul_le_mul (Nat.mul_le_mul_right 3 (model_height hn)) small).trans
  exact le_of_eq (by unfold Lpar; ring)

theorem choices_time {n r m : ℕ} (hn : 2 ≤ n) (hm : m≤r)
    (hr : r ≤ 864*(ell n)^45) : (11*m+28)*r+10 ≤ 100000000 * Lpar n ^ 45 := by
  have he := (parameter_bounds hn).1
  have pos : 0 < (ell n)^45 := Nat.pow_pos (by omega)
  have pos' : 0 < (ell n)^45*(ell n)^45 := Nat.mul_pos pos pos
  have hb := Nat.mul_le_mul (show 11*m+28 ≤ 10000*((ell n)^45) by omega)
    (show r ≤ 1000*((ell n)^45) by omega)
  rw [show 10000*((ell n)^45)*(1000*((ell n)^45))=10000000*((ell n)^45*(ell n)^45) by ring] at hb
  rw [show Lpar n ^ 45 = (ell n)^45 * (ell n)^45 by unfold Lpar; ring]
  omega

theorem choices_correct :
    ∀ᶠ n : ℕ in atTop, ∀ (P : Program), 70≤P.factor →
      ∀ (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data) (b p : ℕ) (H : Finset ℕ),
      b≤n^69 → p≤n^69 → Apart b (H.card+1) p ((choiceSet n H).card+1) →
      H.card≤72*Lpar n^22 → (∀ h ∈ H, h+3 ≤ modelBits n+3) →
      Base n s → s.reg 24=modelBits n+3 → s.reg 25=height (modelBits n+3) →
      s.reg 26=b → s.reg 30=p → Packed s b H →
      ∃ t ≤ 100000000 * Lpar n ^ 45, ∃ z, Exec P X Y tape choicesCmd s t z ∧
        Stable s z 23 ∧ Frame s z p ((choiceSet n H).card+1) ∧ Packed z p (choiceSet n H) := by
  filter_upwards [eventually_polylog 864 45 (by decide),eventually_polylog 12 1 (by decide),
    modelBits_eventually,eventually_ge_atTop 10] with n big levels bits hn
  intro P hf X Y tape s b p H hb hp sep small scales base r24 r25 r26 r30 pack
  have hn' : 2≤n := by omega
  let D := modelBits n+3
  have hr : roundsFor D H.card ≤ 864*(ell n)^45 := choices_rounds hn' small
  have hm : (choiceSet n H).card ≤ roundsFor D H.card := by
    exact (scale_candidates_card D H).trans_eq (by unfold roundsFor;ring)
  have len : H.card ≤ roundsFor D H.card :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.succ_pos _) (by decide))
  have room := radix_power_lt P n (a := 70) (by omega)
  have big' : 10*n^69 ≤ n^70 := by
    rw [show 70=69+1 by decide,pow_succ' n 69]
    exact Nat.mul_le_mul_right _ hn
  have self : n ≤ n^69 := Nat.le_self_pow (by decide) _
  have square : n^2 ≤ n^69 := Nat.pow_le_pow_right (by omega) (by decide)
  have dlim : D ≤ n^2+3 := Nat.add_le_add_right bits.1 _
  have wide : 2^(height D)<radix P n := by
    have large : 1<D+1 := by unfold D;omega
    have pos := Nat.clog_pos (by decide : 1<2) large
    have prev := Nat.pow_pred_clog_lt_self (by decide : 1<2) large
    have eq : 2^(height D)=2^(Nat.clog 2 (D+1)).pred*2 := by
      rw [←pow_succ,show (Nat.clog 2 (D+1)).pred+1=Nat.clog 2 (D+1) from Nat.succ_pred_eq_of_pos pos]; rfl
    rw [eq]
    omega
  rw [pow_one] at levels
  have hl : height D + 1 ≤ 4*ell n := model_height hn'
  obtain ⟨xs,nd,e,sz,arr⟩ := pack
  have lx : xs.length = H.card := by rw [←e,List.toFinset_card_of_nodup nd]
  obtain ⟨t,ht,z,run,keep,frame,out⟩ :=
    choices_raw (m:=(choiceSet n H).card) (D:=D) (xs:=xs) (b:=b) (p:=p) P X Y tape s
      (by rw [lx];omega) (by omega) wide (by omega) (by omega) (by omega)
      (by rw [choicesTo_full,e];exact le_rfl) (by rw [lx];exact sep)
      (fun x hx => scales x (by rw [←e];exact List.mem_toFinset.mpr hx))
      base r24 r25 r26 r30 sz arr
  rw [lx] at ht
  rw [e] at out
  exact ⟨t,ht.trans (choices_time hn' hm hr),z,run,keep,frame,out⟩

end XYSort.RAM.WT.TG
end

-- Solutions.TreeGenDirectory
section
namespace XYSort.RAM.WT.TG
open MS Finset Filter Endpt
def KeepDir (s z : Data) :=
  ∀ j, j<2 ∨ j=9 ∨ j=24 ∨ j=25 ∨ 40≤j ∧ j≤51 ∨ 80≤j → z.reg j=s.reg j

theorem KeepDir.base {n : ℕ} {s z : Data} (h : KeepDir s z) (hs : Base n s) : Base n z :=
  ⟨(h 0 (by decide)).trans hs.1,(h 1 (by decide)).trans hs.2.1,(h 9 (by decide)).trans hs.2.2⟩

set_option maxHeartbeats 1200000 in
theorem directory_safe (col : Bool) : ClockSafe (directoryCmd col) := by
  cases col <;> unfold ClockSafe <;> decide +kernel

set_option maxHeartbeats 1200000 in
theorem directory_det (col : Bool) : ClockDeterministic (directoryCmd col) := by
  cases col <;> unfold ClockDeterministic <;> decide +kernel

theorem pass_eventually : ∀ᶠ n : ℕ in atTop, ChoicePass n choicesCmd := by
  filter_upwards [choices_correct,choices_budget] with n run budget
  intro P hf X Y tape s a b H ha hb apart size scale base r24 r25 r26 r30 pack
  obtain ⟨t,ht,out⟩ := run P hf X Y tape s a b H ha hb apart size scale base r24 r25 r26 r30 pack
  exact ⟨t,ht.trans budget,out⟩

theorem source_move {n a g i : ℕ} {s z : Data} {H : Finset ℕ}
    (lg : Large n) (lay : Layout n a g) (hi : i<n) (small : Inputs n H)
    (pack : Freq.Packed s (src n a i) H) (fr : Frame s z g (span n)) :
    Freq.Packed z (src n a i) H := by
  obtain ⟨xs,nd,rfl,len,mem⟩ := pack
  have cnt := small.size.trans lg.maxRows
  rw [List.toFinset_card_of_nodup nd] at cnt
  have bound := src_bound lay hi
  exact ⟨xs,nd,rfl,(fr _ (Or.inl (by omega))).trans len,fun j hj =>
    (fr _ (Or.inl (by omega))).trans (mem j hj)⟩

set_option maxHeartbeats 2000000 in
theorem directory_correct :
    ∀ᶠ n : ℕ in atTop, ∀ (P : Program), 70 ≤ P.factor →
      ∀ (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data) (col : Bool)
        (a g : ℕ) (H : Fin n → Finset ℕ),
      Layout n a g → Base n s →
      s.reg 24=modelBits n+3 → s.reg 25=Trie.height (modelBits n+3) →
      s.reg 51=a → s.reg (dir col)=g → (∀ i, Inputs n (H i)) →
      (∀ i, Freq.Packed s (a+i.val*(modelBits n+1)) (H i)) →
      ∃ t ≤ 3*n^2, ∃ z, Exec P X Y tape (directoryCmd col) s t z ∧ KeepDir s z ∧
        Frame s z g (2*n+n*n^5) ∧ (∀ i, Guide n z (g+2*i.val) (choiceSet n (H i)) ∧ z.mem (g+2*i.val+1)=slot n g i.val) := by
  filter_upwards [large_eventually,pass_eventually] with n lg pass
  intro P hf X Y tape s col a g H lay base r24 r25 r51 rd small pack
  have hn := lg.hn
  have nB : 1+n < radix P n := by
    have high := (end_space hn).trans (radix_power_lt P n (a:=70) (by omega))
    have := lay.hi
    omega
  let I (k : ℕ) (z : Data) :=
    KeepDir s z ∧ Frame s z g (span n) ∧ ∀ j : Fin n, j.val < k → Entry z n g j.val (H j)
  let start := s.write (radix P n) 52 1
  have stable : KeepDir s start := fun j hj => if_neg (by omega)
  have init : I 0 start := ⟨stable,fun _ _ => rfl,fun _ hj => by omega⟩
  have step (i : ℕ) (hi : i < n) (u : Data) (w : ℕ → Fin (radix P n))
      (h52 : u.reg 52=1+i) (h0 : u.reg 0=1+n-1) (ho : u.reg 1=1)
      (inv : I i u) :
      ∃ t v, Exec P X Y w (entryCmd col choicesCmd) u t v ∧ 0 ≤ t ∧ t ≤ 2*n+18 ∧
        v.reg 52=1+i ∧ v.reg 0=1+n-1 ∧ v.reg 1=1 ∧
        I (i+1) (v.write (radix P n) 52 (1+i+1)) := by
    obtain ⟨us,uf,done⟩ := inv
    let c : Fin n := ⟨i,hi⟩
    have dr : 80 ≤ dir col := by unfold dir;split <;> decide
    have packed := source_move lg lay hi (small c) (pack c) uf
    obtain ⟨t,ht,v,ev,vs,vf,ve⟩ := entry_correct P X Y w u col hf lg pass (small c)
      (us.base base) lay hi ((us 24 (by decide)).trans r24) ((us 25 (by decide)).trans r25)
      ((us 51 (by decide)).trans r51) (by omega) ((us _ (by omega)).trans rd) packed
    refine ⟨t,v,ev,by omega,ht,(vs 52 (by decide)).trans h52,(vs 0 (by decide)).trans h0,
      (vs 1 (by decide)).trans ho,?_,?_,?_⟩
    · intro j hj
      simp only [Data.write,show j≠52 by omega,if_false]
      exact (vs j (by omega)).trans (us j hj)
    · intro x hx
      have bound := slot_gap n g hi
      have lo := slot_lo n g i
      refine (vf x ?_ ?_).trans (uf x hx)
      · unfold span at hx;unfold Away;omega
      · unfold span at hx
        change slot n g i+n^5 ≤ g+2*n+n*n^5 at bound
        unfold Away;omega
    · intro j hj
      by_cases eq : j.val=i
      · have e : j=c := Fin.ext eq
        subst j
        exact ve
      have lt : j.val < i := by omega
      have low := slot_lo n g i
      have low' := slot_lo n g j.val
      have gap := slot_gap n g lt
      refine (done j lt).move lg (small j) ?_ ?_
      · intro x h1 h2
        exact vf x (by unfold Away;omega) (by unfold Away;omega)
      · intro x h1 h2
        exact vf x (by unfold Away;omega) (by unfold Away;omega)
  obtain ⟨t,z,ex,_,cost,_,_,_,zs,zf,done⟩ := exec_range_bounds (cur:=52) (last:=0)
    (one:=1) (base:=1) (m:=n) P X Y (dropTape tape 1) start (entryCmd col choicesCmd) I
    (fun _ => 0) (fun _ => 2*n+18) (by decide) (by decide) (by omega) nB
    (Nat.mod_eq_of_lt (by omega)) (by rw [stable 0 (by decide),base.1];omega)
    ((stable 1 (by decide)).trans base.2.1) init step
  rw [rangeCost_const] at cost
  have endCost : 1+t ≤ 3*n^2 := by
    have lim : (2*n+18+3)*n ≤ (3*n-1)*n := Nat.mul_le_mul_right n (by omega)
    rw [Nat.sub_mul,one_mul,Nat.mul_assoc,← pow_two] at lim
    have : n ≤ n^2 := Nat.le_self_pow (by decide) _
    omega
  exact ⟨1+t,endCost,z,.seq (.prim _) ex,zs,zf,fun j =>
    ⟨(done j j.isLt).guide lg (small j) lay j.isLt,(done j j.isLt).2.1⟩⟩

end XYSort.RAM.WT.TG
end

-- Solutions.TreeGenHeight
section
namespace XYSort.RAM.WT.TG
open MS Endpt Filter
theorem height_safe : ClockSafe heightCmd := by unfold ClockSafe;decide +kernel

theorem height_det : ClockDeterministic heightCmd := by unfold ClockDeterministic;decide +kernel

theorem height_correct {n : ℕ} (P : Program) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix P n)) (s : Data) (hf : 70 ≤ P.factor)
    (lg : Large n) (base : Base n s) (r24 : s.reg 24=modelBits n+1) :
    ∃ t ≤ 6*n^2, ∃ z, Exec P X Y tape heightCmd s t z ∧ Stable s z 25 ∧
      z.mem=s.mem ∧ z.reg 24=modelBits n+3 ∧ z.reg 25=Trie.height (modelBits n+3) := by
  have hn := lg.hn
  have hi := radix_power_lt P n (a:=3) (by omega)
  have e2 : n ≤ n^2 := Nat.le_self_pow (by decide) _
  have e3 : 12*n^2 ≤ n^3 := by
    rw [show 3=2+1 by decide,pow_succ,mul_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  have bits := lg.bits
  have space : 2^(Nat.clog 2 (modelBits n+3+1))+1 < radix P n := by
    have h := height_le (modelBits n+3)
    unfold Trie.height at h;omega
  have w : Trie.height (modelBits n+3) ≤ n := (lg.fast ∅ (by simp)).w
  have fw : Trie.height (modelBits n+3) < radix P n := by omega
  have f1 : 1 < radix P n := by omega
  have f2 : modelBits n+1+1 < radix P n := by omega
  have f3 : modelBits n+1+1+1 < radix P n := by omega
  have f4 : modelBits n+1+1+1+1 < radix P n := by omega
  let a := calculate P X Y tape s heightStart
  have same (j : ℕ) (h : j<1 ∨ j=9 ∨ 24<j) : a.reg j=s.reg j := by
    simp only [a,heightStart,calculate,Prim.eval,Data.write,show j≠1 by omega,
      show j≠3 by omega,show j≠24 by omega,if_false]
  have ae : a.reg 24=modelBits n+1+1+1 ∧ a.reg 1=modelBits n+1+1+1+1 := by
    simp (config := {decide:=true}) only [a,heightStart,calculate,Prim.eval,Data.write,
      Op.eval,if_true,if_false,r24,base.2.1,Nat.mod_eq_of_lt f2,Nat.mod_eq_of_lt f3,
      Nat.mod_eq_of_lt f4,and_self]
  obtain ⟨u,eu,u5,us,um⟩ := exec_logSetup P X Y (dropTape tape 4) a
    (x:=modelBits n+3+1) ae.2 (Nat.mod_eq_of_lt f1) space
  have u9 := (us 9 (by decide) (by decide)).trans ((same 9 (by decide)).trans base.2.2)
  have u24 : u.reg 24=modelBits n+3 := (us 24 (by decide) (by decide)).trans ae.1
  have time : 4+(logTime (modelBits n+3+1)+2) ≤ 6*n^2 := by
    unfold logTime;unfold Trie.height at w;omega
  refine ⟨_,time,_,.seq (straight_exec P X Y heightStart tape s)
    (.seq eu (straight_exec P X Y heightFinish _ u)),?_,um,u24,?_⟩
  · intro j hj
    by_cases h : j=1
    · subst j; exact (Nat.mod_eq_of_lt f1).trans base.2.1.symm
    simp only [heightFinish,calculate,Prim.eval,Data.write,h,show j≠25 by omega,if_false]
    exact (us j (by omega) (by omega)).trans (same j (by omega))
  · change (u.reg 5 + u.reg 9)%radix P n=_
    rw [u5,u9,Nat.add_zero]
    exact Nat.mod_eq_of_lt fw

theorem at_safe (col : Bool) {u v : ℕ} : ClockSafe (atCmd col u v) := by
  have p (d k : ℕ) (hd : 50 ≤ d) : ClockSafe (Freq.power d k) := by
    induction k with
    | zero => simp [ClockSafe,Freq.power,Cmd.const,Cmd.clockSafe,Prim.clockSafe,
        show d≠40 by omega,show d≠41 by omega,show d≠42 by omega]
    | succ k ih =>
      refine Bool.and_eq_true_iff.mpr ⟨ih,?_⟩
      simp [Cmd.clockSafe,Prim.clockSafe,show d≠40 by omega,
        show d≠41 by omega,show d≠42 by omega]
  exact Bool.and_eq_true_iff.mpr ⟨p 51 u (by decide),Bool.and_eq_true_iff.mpr
    ⟨p (dir col) v (by unfold dir;split <;> decide),directory_safe col⟩⟩

theorem at_det (col : Bool) {u v : ℕ} : ClockDeterministic (atCmd col u v) := by
  have p (d k : ℕ) (hd : clockOrdinary d=true) : ClockDeterministic (Freq.power d k) := by
    induction k with
    | zero => rfl
    | succ k ih => exact Bool.and_eq_true_iff.mpr ⟨ih,Bool.and_eq_true_iff.mpr ⟨hd,rfl⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨p 51 u rfl,Bool.and_eq_true_iff.mpr
    ⟨p (dir col) v (by cases col <;> rfl),directory_det col⟩⟩

end XYSort.RAM.WT.TG
end

-- Solutions.TreeGenAt
section
namespace XYSort.RAM.WT.TG
open MS Endpt Filter Finset
def Active (s z : Data) (col : Bool) :=
  ∀ j, j<2 ∨ j=9 ∨ j=24 ∨ j=25 ∨ 40≤j ∧ j≤50 ∨ 80≤j ∧ j≠dir col → z.reg j=s.reg j

theorem Active.base {n : ℕ} {s z : Data} {col : Bool} (h : Active s z col) (hs : Base n s) :
    Base n z :=
  ⟨(h 0 (by omega)).trans hs.1,(h 1 (by omega)).trans hs.2.1,(h 9 (by omega)).trans hs.2.2⟩

theorem slot_end {n v : ℕ} (hn : 120000000≤n) (hv : 11≤v) :
    n^v+2*n+n*n^5 ≤ n^(v+1) := by
  have le : n*n^5 ≤ n^v := by
    rw [←pow_succ']; exact Nat.pow_le_pow_right (by omega) (by omega)
  have small : n ≤ n^v := Nat.le_self_pow (by omega) _
  have room : 4*n^v ≤ n^(v+1) := by
    rw [pow_succ']; exact Nat.mul_le_mul_right _ (by omega)
  omega

theorem src_end {n u : ℕ} (lg : Large n) (_hu : 8≤u) (hu' : u≤10) :
    n^u+n*(modelBits n+1) ≤ n^11 := by
  have hn := lg.hn
  have bits := lg.bits
  have ep : n ≤ n^2 := Nat.le_self_pow (by decide) _
  have en : n^2+1 ≤ n^3 := by
    have h : 2*n^2 ≤ n^3 := by
      rw [show 3=2+1 by decide,pow_succ' n 2];exact Nat.mul_le_mul_right _ (by omega)
    omega
  have le := Nat.mul_le_mul_left n (show modelBits n+1 ≤ n^3 by omega)
  rw [←pow_succ'] at le
  have a : n^4 ≤ n^10 := Nat.pow_le_pow_right (by omega) (by decide)
  have b : n^u ≤ n^10 := Nat.pow_le_pow_right (by omega) hu'
  have c : 2*n^10 ≤ n^11 := by
    rw [show 11=10+1 by decide,pow_succ' n 10];exact Nat.mul_le_mul_right _ (by omega)
  change n*(modelBits n+1) ≤ n^4 at le
  omega

theorem layout_ok {n u v : ℕ} (lg : Large n) (hu : 8≤u) (hu' : u≤10) (hv : 11≤v) (hv' : v≤12) :
    Layout n (n^u) (n^v) := by
  have hn := lg.hn
  have lo := Freq.pow_room (u:=2) (v:=v) hn (by decide) (by omega)
  exact ⟨by omega,(src_end lg hu hu').trans (Nat.pow_le_pow_right (by omega) hv),
    (slot_end hn hv).trans (Nat.pow_le_pow_right (by omega) (by omega))⟩

theorem scale_input {n d : ℕ} [NeZero d] {x : Cell n → Fin d} {X Y : Fin n → ℝ}
    {A B : Fin n → ℤ} (model : Model X Y x A B) (hn : 120000000≤n)
    (col : Bool) (p : Cell n) : Inputs n (selectedScales x X Y A B col p) := by
  constructor
  · cases col
    · exact (model.guess.1 p.1).1
    · exact (model.guess.1 p.2).2
  · rw [← Freq.rowKeys_selected hn model col p]
    intro y hy
    have h := (Freq.mem_selected _ _ _ _ _ _).mp hy
    omega

theorem generic_at :
    ∀ᶠ n : ℕ in atTop, ∀ (P : Program), 70 ≤ P.factor →
      ∀ (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
        (col : Bool) (u v : ℕ), 8≤u → u≤10 → 11≤v → v≤12 →
      Base n s → s.reg 24=modelBits n+3 → s.reg 25=Trie.height (modelBits n+3) →
      ∀ H : Fin n → Finset ℕ, (∀ i, Inputs n (H i)) →
      (∀ i, Freq.Packed s (n^u+i.val*(modelBits n+1)) (H i)) →
      ∃ t ≤ 4*n^2, ∃ z, Exec P X Y tape (atCmd col u v) s t z ∧ Active s z col ∧
        Frame s z (n^v) (span n) ∧ z.reg (dir col)=n^v ∧
        ∀ i, Guide n z (n^v+2*i.val) (choiceSet n (H i)) ∧
          z.mem (n^v+2*i.val+1)=slot n (n^v) i.val := by
  filter_upwards [large_eventually,directory_correct] with n lg run
  intro P hf X Y tape s col u v hu hu' hv hv' base r24 r25 H sm input
  have hn := lg.hn
  have dr : 80 ≤ dir col := by unfold dir;split <;> decide
  obtain ⟨y,ey,ym,ys,y51⟩ := Freq.power_run P X Y tape s 51 u (by omega) hf
    (by decide) (by omega) base.1
  obtain ⟨r,er,rm,rs,rd⟩ := Freq.power_run P X Y (dropTape tape (u+1)) y (dir col) v
    (by omega) hf (by omega) (by omega) ((ys 0 (by decide)).trans base.1)
  have sr : Active s r col := fun j hj => (rs j (by omega)).trans (ys j (by omega))
  have li (i : Fin n) : Freq.Packed r (n^u+i.val*(modelBits n+1)) (H i) := by
    obtain ⟨xs,nd,eq,len,mem⟩ := input i
    exact ⟨xs,nd,eq,by rw [rm,ym,len],fun j hj => by rw [rm,ym,mem j hj]⟩
  obtain ⟨t,ht,z,ez,zs,zf,out⟩ := run P hf X Y (dropTape (dropTape tape (u+1)) (v+1))
    r col _ _ H (layout_ok lg hu hu' hv hv') (sr.base base) ((sr 24 (by omega)).trans r24)
    ((sr 25 (by omega)).trans r25) ((rs 51 (by omega)).trans y51) rd sm li
  have sz : Active s z col := fun j hj => (zs j (by omega)).trans (sr j hj)
  have nn : n ≤ n^2 := Nat.le_self_pow (by decide) _
  refine ⟨u+1+(v+1+t),by omega,z,.seq ey (.seq er ez),sz,?_,
    (zs (dir col) (by omega)).trans rd,out⟩
  · intro j hj
    rw [zf j hj,rm,ym]

set_option maxHeartbeats 1200000 in
theorem at_correct :
    ∀ᶠ n : ℕ in atTop, ∀ (P : Program), 70 ≤ P.factor →
      ∀ (X Y : Fin n → ℝ) {d : ℕ} [NeZero d] (x : Cell n → Fin d) (A B : Fin n → ℤ),
      Model X Y x A B → ∀ (tape : ℕ → Fin (radix P n)) (s : Data)
        (col : Bool) (u v : ℕ), 8≤u → u≤10 → 11≤v → v≤12 →
      Base n s → s.reg 24=modelBits n+3 → s.reg 25=Trie.height (modelBits n+3) →
      Freq.Lists X Y x A B (n^u) col s →
      ∃ t ≤ 4*n^2, ∃ z, Exec P X Y tape (atCmd col u v) s t z ∧ Active s z col ∧
        Frame s z (n^v) (span n) ∧ z.reg (dir col)=n^v ∧
        ∀ p, Guide n z (n^v+2*coord p col) (choiceSet n (selectedScales x X Y A B col p)) ∧
          z.mem (n^v+2*coord p col+1)=slot n (n^v) (coord p col) := by
  filter_upwards [large_eventually,generic_at] with n lg run
  intro P hf X Y d inst x A B model tape s col u v hu hu' hv hv' base r24 r25 lists
  have hn := lg.hn
  let H (i : Fin n) := Freq.selected (Freq.rowKeys x X Y (toListNat A) (toListNat B) col)
    (sampleSize x*recordLen n) i.val ((n-1)/(4*((Lpar n)^10)^2)+1) (modelBits n+1)
  have same (p : Cell n) (h : coord p col<n) :
      H ⟨coord p col,h⟩ = selectedScales x X Y A B col p := Freq.rowKeys_selected hn model col p
  have diag (i : Fin n) : H i = selectedScales x X Y A B col (i,i) := by
    have eq : coord (i,i) col = i.val := by unfold coord;split <;> rfl
    have j := Freq.rowKeys_selected hn model col (i,i)
    rw [eq] at j
    exact j
  have li (i : Fin n) : Freq.Packed s (n^u+i.val*(modelBits n+1)) (H i) := by
    have h := lists (i,i)
    rw [show coord (i,i) col=i.val by unfold coord;split <;> rfl] at h
    rw [diag]
    exact h
  have sm (i : Fin n) : Inputs n (H i) := by
    rw [diag]; exact scale_input model hn col (i,i)
  obtain ⟨t,ht,z,ez,zs,zf,rd,out⟩ := run P hf X Y tape s col u v hu hu' hv hv'
    base r24 r25 H sm li
  refine ⟨t,ht,z,ez,zs,zf,rd,?_⟩
  intro p
  have coordLt : coord p col<n := by unfold coord;split;exact p.2.isLt;exact p.1.isLt
  rw [← same p coordLt]
  exact out ⟨coord p col,coordLt⟩

end XYSort.RAM.WT.TG
end

-- Solutions.TreeGenBoth
section
namespace XYSort.RAM.WT.TG
open MS Endpt Filter Finset
theorem both_safe : ClockSafe bothCmd :=
  Bool.and_eq_true_iff.mpr ⟨height_safe,Bool.and_eq_true_iff.mpr ⟨at_safe _,at_safe _⟩⟩

theorem both_det : ClockDeterministic bothCmd :=
  Bool.and_eq_true_iff.mpr ⟨height_det,Bool.and_eq_true_iff.mpr ⟨at_det _,at_det _⟩⟩

theorem guide_transport {s z : Data} {n i v : ℕ} {H : Finset ℕ}
    (lg : Large n) (small : Inputs n H) (hi : i<n) (hv : 11≤v) (hv' : v≤12)
    (entry : Guide n s (n^v+2*i) (choiceSet n H) ∧ s.mem (n^v+2*i+1)=slot n (n^v) i)
    (mem : ∀ j<n^(v+1), z.mem j=s.mem j) :
    Guide n z (n^v+2*i) (choiceSet n H) := by
  have eq := entry.1.plan
  rw [entry.2] at eq
  have e : Entry s n (n^v) i H := ⟨entry.1.rounds,entry.2,eq⟩
  have bound : slot n (n^v) i + n^5 ≤ n^(v+1) := (slot_gap n (n^v) hi).trans (slot_end lg.hn hv)
  have lo := slot_lo n (n^v) i
  exact (e.move lg small (fun j _ hj => mem _ (by omega)) (fun j _ hj => mem _ (by omega))).guide
    lg small (layout_ok (u:=8) lg (by decide) (by decide) hv hv') hi

set_option maxHeartbeats 2000000 in
theorem both_correct :
    ∀ᶠ n : ℕ in atTop, ∀ (P : Program), 70 ≤ P.factor →
      ∀ (X Y : Fin n → ℝ) {d : ℕ} [NeZero d] (x : Cell n → Fin d) (A B : Fin n → ℤ),
      Model X Y x A B → ∀ (tape : ℕ → Fin (radix P n)) (s : Data),
      Base n s → s.reg 24=modelBits n+1 →
      Freq.Lists X Y x A B (n^8) false s → Freq.Lists X Y x A B (n^10) true s →
      ∃ t ≤ 14*n^2, ∃ z, Exec P X Y tape bothCmd s t z ∧
        (∀ j, j<2 ∨ j=9 ∨ 40≤j ∧ j≤50 ∨ j=80 ∨ 83≤j → z.reg j=s.reg j) ∧
        (∀ i, i<n^11 ∨ n^13 ≤ i → z.mem i=s.mem i) ∧
        ∀ w : Data, (∀ j<n^13, w.mem j=z.mem j) → w.reg 81=z.reg 81 → w.reg 82=z.reg 82 →
          ∀ p col, Guide n w (directory w p col) (choiceSet n (selectedScales x X Y A B col p)) := by
  filter_upwards [large_eventually,at_correct] with n lg run
  intro P hf X Y d inst x A B model tape s base r24 rows cols
  have hn := lg.hn
  obtain ⟨t,ht,u,eu,us,um,u24,u25⟩ := height_correct P X Y tape s hf lg base r24
  have ub := Base.stays base us
  have r := Freq.lists_move (z:=u) rows model hn (fun i _ => congrFun um i)
  obtain ⟨a,ha,y,ey,ys,yf,y81,gy⟩ := run P hf X Y x A B model (dropTape tape t) u
    false 8 11 (by decide) (by decide) (by decide) (by decide) ub u24 u25 r
  have c := Freq.lists_move (z:=y) cols model hn (fun i hi =>
    (yf i (Or.inl (hi.trans_le (src_end lg (by decide : 8≤10) (by decide))))).trans (congrFun um i))
  obtain ⟨b,hb,z,ez,zs,zf,z82,gz⟩ := run P hf X Y x A B model (dropTape (dropTape tape t) a) y
    true 10 12 (by decide) (by decide) (by decide) (by decide) (ys.base ub)
    ((ys 24 (by decide)).trans u24) ((ys 25 (by decide)).trans u25) c
  have p1 : n^11 ≤ n^12 := Nat.pow_le_pow_right (by omega) (by decide)
  have p2 : n^12 ≤ n^13 := Nat.pow_le_pow_right (by omega) (by decide)
  have yhi : n^11+span n ≤ n^12 := by
    unfold span;rw [←Nat.add_assoc];exact slot_end hn (by decide : 11≤11)
  have zhi : n^12+span n ≤ n^13 := by
    unfold span;rw [←Nat.add_assoc];exact slot_end hn (by decide : 11≤12)
  refine ⟨t+(a+b),by omega,z,.seq eu (.seq ey ez),?_,?_,?_⟩
  · intro j hj
    exact (zs j (by change _ ∨ _ ∨ _ ∨ _ ∨ _ ∨ 80≤j ∧ j≠82;omega)).trans
      ((ys j (by change _ ∨ _ ∨ _ ∨ _ ∨ _ ∨ 80≤j ∧ j≠81;omega)).trans (us j (by omega)))
  · intro i hi
    rw [zf i (by omega),yf i (by omega),um]
  · intro w mem w81 w82 p col
    have lt : coord p col<n := by unfold coord;split;exact p.2.isLt;exact p.1.isLt
    have valid := scale_input model hn col p
    unfold directory
    cases col
    · have reg : w.reg (dir false)=n^11 :=
        w81.trans ((zs 81 (by decide)).trans y81)
      rw [reg]
      apply guide_transport (s:=y) lg valid lt (by decide) (by decide) (gy p)
      intro i hi
      change i < n^12 at hi
      exact (mem i (hi.trans_le p2)).trans (zf i (Or.inl hi))
    · have reg : w.reg (dir true)=n^12 := w82.trans z82
      rw [reg]
      exact guide_transport lg valid lt (by decide) (by decide) (gz p) mem

end XYSort.RAM.WT.TG
end

-- Solutions.IndexScaleStart
section
namespace XYSort.RAM.WT.Freq
open Bucket Endpt Filter
variable {n : ℕ}
theorem start_safe : ClockSafe startCmd := by unfold ClockSafe; decide +kernel

theorem start_det : ClockDeterministic startCmd := by unfold ClockDeterministic; decide +kernel

private structure Bounds (n R : ℕ) : Prop where
  big : 120000000 ≤ n
  bits : modelBits n+3 ≤ n^2
  small : 4*((Lpar n)^10)^2 ≤ n
  fit : n^7 < R

private theorem Bounds.lp {R : ℕ} (h : Bounds n R) {k : ℕ} (hk : k≤20) :
    (Lpar n)^k ≤ n := by
  have hp := (width h.big).1
  have pos : 0<Lpar n := pow_pos hp _
  have h' := h.small
  rw [←pow_mul] at h'
  have le := Nat.pow_le_pow_right pos hk
  norm_num at h'
  omega

private theorem Bounds.space {R : ℕ} (h : Bounds n R) :
    1+53*n^2 ≤ n^6 ∧ n^6+42*n^2 ≤ n^7 ∧ n^7<R := by
  have hn := h.big
  have lb : 54*n^2 ≤ n^6 := by
    rw [show 6=4+2 by decide,pow_add]
    exact Nat.mul_le_mul_right _ ((by decide : 54≤3^4).trans
      (Nat.pow_le_pow_left (by omega : 3≤n) _))
  have le : 2*n^6 ≤ n^7 := by
    rw [pow_succ' n 6]
    exact Nat.mul_le_mul_right _ (by omega)
  have self : n≤n^2 := Nat.le_self_pow (by decide) _
  exact ⟨by omega,by omega,h.fit⟩

variable (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n))
private theorem sample_exec (s : Data) (h : Bounds n (radix P n))
    (h0 : s.reg 0=n) (h1 : s.reg 1=1) (h45 : s.reg 45=ell n) :
    ∃ z, Exec P X Y tape (straight sampleOps) s 11 z ∧ z.mem=s.mem ∧
      (∀ j, j<2 ∨ j=9 ∨ 40≤j ∧ j≤49 → z.reg j=s.reg j) ∧
      z.reg 68=sampleLength n ∧ z.reg 69=1+4*n^2 ∧ z.reg 70=n^6 := by
  obtain ⟨l,r,cap⟩ := h.space
  have hn := h.big
  have fit := input_fits (n:=n) P
  have l1 : Lpar n ≤ n := by simpa using h.lp (k:=1) (by decide)
  have l2 := h.lp (k:=2) (by decide)
  have l4 := h.lp (k:=4) (by decide)
  have n4 : n^4≤n^6 := Nat.pow_le_pow_right (by omega) (by decide)
  have m := Nat.div_le_self (n^2+1) ((Lpar n)^4)
  refine ⟨_,straight_exec P X Y sampleOps tape s,rfl,?_,?_⟩
  · intro j hj
    simp only [sampleOps,calculate,Prim.eval,Data.write,
      show j≠2 by omega,show j≠3 by omega,show j≠4 by omega,show j≠5 by omega,
      show j≠6 by omega,show j≠68 by omega,show j≠69 by omega,show j≠70 by omega,if_false]
  simp (config := {decide := true}) only [sampleOps,calculate,Prim.eval,Data.write,Op.eval,
    if_true,if_false,h0,h1,h45,show n*n=n^2 by ring,
    Nat.mod_eq_of_lt (show n^2<radix P n by omega),
    Nat.mod_eq_of_lt (show n^2+1<radix P n by omega),
    show ell n*ell n=Lpar n by exact (pow_two _).symm,Nat.mod_eq_of_lt (l1.trans_lt fit),
    show Lpar n*Lpar n=(Lpar n)^2 by ring,Nat.mod_eq_of_lt (l2.trans_lt fit),
    show (Lpar n)^2*(Lpar n)^2=(Lpar n)^4 by ring,Nat.mod_eq_of_lt (l4.trans_lt fit),
    Nat.mod_eq_of_lt (show (n^2+1)/(Lpar n)^4<radix P n by omega),
    Nat.mod_eq_of_lt (show 4<radix P n by omega),
    Nat.mod_eq_of_lt (show 4*n^2<radix P n by omega),
    Nat.mod_eq_of_lt (show 1+4*n^2<radix P n by omega),
    show n^2*n^2=n^4 by ring,Nat.mod_eq_of_lt (show n^4<radix P n by omega),
    show n^4*n^2=n^6 by ring,Nat.mod_eq_of_lt (show n^6<radix P n by omega),
    sampleLength,sampleDenom,and_self]

private theorem sub_mod {R x y : ℕ} (hle : y≤x) (hlt : x<R) : (x+R-y)%R=x-y := by
  rw [show x+R-y=x-y+R by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

private theorem threshold_exec (s : Data) (h : Bounds n (radix P n))
    (h0 : s.reg 0=n) (h1 : s.reg 1=1) (h45 : s.reg 45=ell n)
    (h47 : s.reg 47=modelBits n+3) :
    ∃ z, Exec P X Y tape (straight thresholdOps) s 13 z ∧ z.mem=s.mem ∧
      (∀ j, j<2 ∨ j=9 ∨ 40≤j → z.reg j=s.reg j) ∧
      z.reg 24=modelBits n+1 ∧ z.reg 25=(n-1)/(4*((Lpar n)^10)^2)+1 := by
  obtain ⟨l,r,cap⟩ := h.space
  have hn := h.big
  have hb := h.bits
  have fit := input_fits (n:=n) P
  have l1 : Lpar n ≤ n := by simpa using h.lp (k:=1) (by decide)
  have l20 : ((Lpar n)^10)^2 ≤ n := by rw [←pow_mul]; exact h.lp (by decide)
  have lt (k : ℕ) (hk : k≤20) := (h.lp hk).trans_lt fit
  have le := Nat.div_le_self (n-1) (4*((Lpar n)^10)^2)
  refine ⟨_,straight_exec P X Y thresholdOps tape s,rfl,?_,?_⟩
  · intro j hj
    simp only [thresholdOps,calculate,Prim.eval,Data.write,
      show j≠2 by omega,show j≠3 by omega,show j≠4 by omega,show j≠5 by omega,
      show j≠6 by omega,show j≠7 by omega,show j≠8 by omega,show j≠24 by omega,
      show j≠25 by omega,if_false]
  simp (config := {decide := true}) only [thresholdOps,calculate,Prim.eval,Data.write,Op.eval,
    if_true,if_false,h0,h1,h45,h47,show ell n*ell n=Lpar n by exact (pow_two _).symm,
    Nat.mod_eq_of_lt (l1.trans_lt fit),show Lpar n*Lpar n=(Lpar n)^2 by ring,
    Nat.mod_eq_of_lt (lt 2 (by decide)),show (Lpar n)^2*(Lpar n)^2=(Lpar n)^4 by ring,
    Nat.mod_eq_of_lt (lt 4 (by decide)),show (Lpar n)^4*(Lpar n)^4=(Lpar n)^8 by ring,
    Nat.mod_eq_of_lt (lt 8 (by decide)),show (Lpar n)^8*(Lpar n)^2=(Lpar n)^10 by ring,
    Nat.mod_eq_of_lt (lt 10 (by decide)),show (Lpar n)^10*(Lpar n)^10=((Lpar n)^10)^2 by ring,
    Nat.mod_eq_of_lt (l20.trans_lt fit),Nat.mod_eq_of_lt (show 4<radix P n by omega),
    Nat.mod_eq_of_lt (h.small.trans_lt fit),sub_mod (by omega : 1≤n) fit,
    Nat.mod_eq_of_lt (show (n-1)/(4*((Lpar n)^10)^2)<radix P n by omega),
    Nat.mod_eq_of_lt (show (n-1)/(4*((Lpar n)^10)^2)+1<radix P n by omega),
    Nat.mod_eq_of_lt (show 2<radix P n by omega),
    sub_mod (by omega : 2≤modelBits n+3) (by omega : modelBits n+3<radix P n),
    show modelBits n+3-2=modelBits n+1 by omega,and_self]

private theorem lengths_exec (s : Data) (h : Bounds n (radix P n))
    (h9 : s.reg 9=0) (h45 : s.reg 45=ell n) (h68 : s.reg 68=sampleLength n)
    (h69 : s.reg 69=1+4*n^2) (h70 : s.reg 70=n^6) :
    ∃ z, Exec P X Y tape (straight lengthOps) s 10 z ∧ z.mem=s.mem ∧
      (∀ j, j<2 ∨ j=9 ∨ j=24 ∨ j=25 ∨ 40≤j ∧ j≤49 → z.reg j=s.reg j) ∧
      z.reg 26=1+4*n^2 ∧ z.reg 27=n^6 ∧ z.reg 28=recordLen n ∧
      z.reg 29=sampleLength n*recordLen n ∧ z.reg 80=sampleLength n := by
  obtain ⟨l,r,cap⟩ := h.space
  have hn := h.big
  have fit := input_fits (n:=n) P
  have l1 : Lpar n ≤ n := by simpa using h.lp (k:=1) (by decide)
  have l2 := h.lp (k:=2) (by decide)
  have le : n≤n^2 := Nat.le_self_pow (by decide) _
  have le' : sampleLength n≤n^2+1 := Nat.div_le_self _ _
  have cap' := (records_bound hn).2.1
  have len : 18*(Lpar n)^2+3=recordLen n := by unfold recordLen slots reach; ring
  refine ⟨_,straight_exec P X Y lengthOps tape s,rfl,?_,?_⟩
  · intro j hj
    simp only [lengthOps,calculate,Prim.eval,Data.write,
      show j≠2 by omega,show j≠3 by omega,show j≠26 by omega,show j≠27 by omega,
      show j≠28 by omega,show j≠29 by omega,show j≠80 by omega,if_false]
  simp (config := {decide := true}) only [lengthOps,calculate,Prim.eval,Data.write,Op.eval,
    if_true,if_false,h9,h45,h68,h69,h70,Nat.add_zero,
    Nat.mod_eq_of_lt (show 1+4*n^2<radix P n by omega),
    Nat.mod_eq_of_lt (show n^6<radix P n by omega),
    Nat.mod_eq_of_lt (show sampleLength n<radix P n by omega),
    show ell n*ell n=Lpar n by exact (pow_two _).symm,Nat.mod_eq_of_lt (l1.trans_lt fit),
    show Lpar n*Lpar n=(Lpar n)^2 by ring,Nat.mod_eq_of_lt (l2.trans_lt fit),
    Nat.mod_eq_of_lt (show 18<radix P n by omega),
    Nat.mod_eq_of_lt (show 18*(Lpar n)^2<radix P n by omega),
    Nat.mod_eq_of_lt (show 3<radix P n by omega),len,
    Nat.mod_eq_of_lt (show recordLen n<radix P n by omega),
    Nat.mod_eq_of_lt (show sampleLength n*recordLen n<radix P n by omega),and_self]

theorem start_correct :
    ∀ᶠ n : ℕ in atTop, ∀ (P : Program), 70 ≤ P.factor →
      ∀ (X Y : Fin n → ℝ) {d : ℕ} [NeZero d] (x : Cell n → Fin d) (A B : Fin n → ℤ),
        Model X Y x A B → ∀ (tape : ℕ → Fin (radix P n)) (s : Data) (a q : ℕ), a ≤ n^5 →
        Blank n s → Locate.Sample X Y x s (1+4*n^2) →
        Ready s a q (toListNat A) (toListNat B) →
        ∃ t ≤ 30100*n^2, ∃ z, Exec P X Y tape startCmd s t z ∧
          Ready z a q (toListNat A) (toListNat B) ∧ Locate.Sample X Y x z (1+4*n^2) ∧
          (∀ i : Fin (sampleSize x), recordRow n z (n^6) i.val =
            rowCodes x (trueRank X Y) (trueRank_inj X Y) (toListNat A) (toListNat B) i) ∧
          z.reg 24=modelBits n+1 ∧ z.reg 25=(n-1)/(4*((Lpar n)^10)^2)+1 ∧
          z.reg 26=1+4*n^2 ∧ z.reg 27=n^6 ∧ z.reg 28=recordLen n ∧
          z.reg 29=sampleSize x*recordLen n ∧ z.reg 80=sampleSize x ∧
          ∀ i, n^7 ≤ i → z.mem i=0 := by
  filter_upwards [eventually_ge_atTop 120000000,modelBits_eventually,
    eventually_polylog 120000002 1 (by decide),eventually_polylog 4 40 (by decide)]
    with n hn bit log small
  intro P hf X Y d nd x A B model tape s a q ha blank sample ok
  have hd : modelBits n+3 ≤ n^2 := by
    apply bit.2.trans
    rw [mul_right_comm,pow_two]
    rw [pow_one] at log
    exact Nat.mul_le_mul_right _ log
  have h : Bounds n (radix P n) :=
    ⟨hn,hd,by rw [Lpar,←pow_mul,←pow_mul]; exact small,radix_power_lt P n (by omega)⟩
  obtain ⟨lo,hi,cap⟩ := h.space
  obtain ⟨v,ev,mv,sv,v68,v69,v70⟩ := sample_exec P X Y tape s h ok.base.1 ok.base.2.1 ok.r45
  have vok := ok.move (z:=v) (fun i _ => congrFun mv i) (fun j hj => sv _ (by omega))
  have vs : Locate.Sample X Y x v (1+4*n^2) := fun i => (congrFun mv _).trans (sample i)
  have m := model.size
  have len : sampleLength n≤n^2+1 := Nat.div_le_self _ _
  have nn : n≤n^2 := Nat.le_self_pow (by decide) _
  let w := dropTape tape 11
  obtain ⟨t,ht,y,ey,yok,ys,sy,fy,out⟩ := vok.records P X Y w hn hf ha hd model.length_nat
    x _ (n^6) vs m (by omega) (index_below hn ha) (by omega) (v68.trans m.symm) v69 v70
  let w' := dropTape w t
  obtain ⟨u,eu,mu,su,u24,u25⟩ := threshold_exec P X Y w' y h yok.base.1 yok.base.2.1 yok.r45 yok.r47
  have keep (j : ℕ) (hj : 68≤j) := (su j (by omega)).trans (sy j (by omega))
  obtain ⟨z,ez,mz,sz,z26,z27,z28,z29,z80⟩ := lengths_exec P X Y (dropTape w' 13) u h
    ((su 9 (by decide)).trans yok.base.2.2) ((su 45 (by decide)).trans yok.r45)
    ((keep _ (by decide)).trans v68) ((keep _ (by decide)).trans v69) ((keep _ (by decide)).trans v70)
  have mem := mz.trans mu
  refine ⟨11+(t+(13+10)),by omega,z,.seq ev (.seq ey (.seq eu ez)),
    yok.move (fun i _ => congrFun mem i)
      (fun j hj => (sz _ (by omega)).trans (su _ (by omega))),
    fun i => (congrFun mem _).trans (ys i),?_,
    (sz _ (by decide)).trans u24,(sz _ (by decide)).trans u25,z26,z27,z28,
    by rw [m]; exact z29,z80.trans m.symm,?_⟩
  · intro i
    rw [recordRow,mem]
    exact out i
  intro i hi'
  have le := (records_bound hn).2.1
  rw [←m] at le
  rw [mem,fy i (by omega),mv,blank i (by omega)]

end XYSort.RAM.WT.Freq
end

-- Solutions.LinePass
section
namespace XYSort.RAM.WT.Freq
open MS Endpt Filter
theorem lines_safe : ClockSafe linesCmd :=
  Bool.and_eq_true_iff.mpr ⟨start_safe,rfl⟩

theorem lines_det : ClockDeterministic linesCmd :=
  Bool.and_eq_true_iff.mpr ⟨start_det,rfl⟩

set_option maxHeartbeats 900000 in
theorem lines_correct :
    ∀ᶠ n : ℕ in atTop, ∀ (P : Program), 70 ≤ P.factor →
      ∀ (X Y : Fin n → ℝ) {d : ℕ} [NeZero d] (x : Cell n → Fin d) (A B : Fin n → ℤ),
        Model X Y x A B → ∀ (tape : ℕ → Fin (radix P n)) (s : Data) (a q : ℕ), a ≤ n^5 →
        Blank n s → Locate.Sample X Y x s (1+4*n^2) →
        WT.Ready s a q (toListNat A) (toListNat B) →
        ∃ t ≤ 33300*n^2, ∃ z, Exec P X Y tape linesCmd s t z ∧
          SourceRows X Y x A B a q 11 z ∧ Lists X Y x A B (n^8) false z ∧
          Lists X Y x A B (n^10) true z := by
  filter_upwards [start_correct,modelBits_eventually,eventually_ge_atTop 120000000,eventually_polylog 120000002 1 (by decide)]
    with n start bits hn log
  have hd : modelBits n+3 ≤ n^2 := by
    apply bits.2.trans
    rw [mul_right_comm,pow_two]
    rw [pow_one] at log
    exact Nat.mul_le_mul_right _ log
  intro P hf X Y d inst x A B model tape s a q ha blank sample ok
  obtain ⟨t,ht,r,er,ready,sm,rows,r24,r25,r26,r27,r28,r29,r80,empty⟩ :=
    start P hf X Y x A B model tape s a q ha blank sample ok
  have src : SourceRows X Y x A B a q 7 r := by
    refine ⟨ready,sm,?_,r24,r25,r26,r27,r28,r29,r80,empty⟩
    intro col i hi
    obtain ⟨u,v,w,c⟩ := rowKeys_read sm rows col i hi
    refine ⟨u,v,w,?_,c⟩
    let j : Fin (sampleSize x) := ⟨i/recordLen n,(Nat.div_lt_iff_lt_mul (recordLen_pos n)).mpr hi⟩
    change r.mem (1+4*n^2+j.val) < n^2
    rw [sm j]; exact Fin.isLt _
  obtain ⟨u,hu,y,ey,ys,ls,_⟩ := scanAt_correct P X Y (dropTape tape t)
    hn hf ha hd 7 (by decide) (by decide) false model src
  obtain ⟨v,hv,z,ez,zs,cs,mz⟩ := scanAt_correct P X Y (dropTape (dropTape tape t) u)
    hn hf ha hd 9 (by decide) (by decide) true model ys
  refine ⟨t+(u+v),by omega,z,.seq er (.seq ey ez),zs,lists_move ls model hn ?_,cs⟩
  have ww : n*(modelBits n+1) ≤ n^3 := by
    rw [pow_succ' n 2]; exact Nat.mul_le_mul_left _ (by omega)
  have le := Nat.pow_le_pow_right (by omega : 0<n) (by decide : 3≤8)
  have lt : 2*n^8 ≤ n^9 := by rw [pow_succ' n 8]; exact Nat.mul_le_mul_right _ (by omega)
  exact fun i hi => mz i (by omega)

end XYSort.RAM.WT.Freq
end

-- Solutions.TreeGenLines
section
namespace XYSort.RAM.WT.TG
open MS Endpt Filter
theorem guides_safe : ClockSafe guidesCmd :=
  Bool.and_eq_true_iff.mpr ⟨Freq.lines_safe,both_safe⟩

theorem guides_det : ClockDeterministic guidesCmd :=
  Bool.and_eq_true_iff.mpr ⟨Freq.lines_det,both_det⟩

theorem guides_correct :
    ∀ᶠ n : ℕ in atTop, ∀ (P : Program), 70 ≤ P.factor →
      ∀ (X Y : Fin n → ℝ) {d : ℕ} [NeZero d] (x : Cell n → Fin d) (A B : Fin n → ℤ),
        Model X Y x A B → ∀ (tape : ℕ → Fin (radix P n)) (s : Data) (a q : ℕ), a ≤ n^5 →
        Blank n s → Locate.Sample X Y x s (1+4*n^2) →
        WT.Ready s a q (toListNat A) (toListNat B) →
        ∃ t ≤ 33400*n^2, ∃ z, Exec P X Y tape guidesCmd s t z ∧
          WT.Ready z a q (toListNat A) (toListNat B) ∧ Locate.Sample X Y x z (1+4*n^2) ∧
          z.reg 80=sampleSize x ∧
          (∀ w : Data, (∀ j < n^13, w.mem j=z.mem j) → w.reg 81=z.reg 81 → w.reg 82=z.reg 82 →
            ∀ p col, Guide n w (directory w p col) (choiceSet n (selectedScales x X Y A B col p))) ∧
          ∀ i, n^13 ≤ i → z.mem i=0 := by
  filter_upwards [eventually_ge_atTop 120000000,Freq.lines_correct,both_correct]
    with n hn lines both
  intro P hf X Y d inst x A B model tape s a q ha blank sample ready
  obtain ⟨t,ht,u,eu,rows,ls,cs⟩ := lines P hf X Y x A B model tape s a q ha blank sample ready
  obtain ⟨v,hv,z,ez,zs,zf,out⟩ := both P hf X Y x A B model (dropTape tape t) u
    rows.ready.base rows.r24 ls cs
  have lo := Nat.pow_le_pow_right (by omega : 0<n) (by decide : 6≤11)
  have hi := Nat.pow_le_pow_right (by omega : 0<n) (by decide : 11≤13)
  have le := index_below hn ha
  refine ⟨t+v,by omega,z,.seq eu ez,rows.ready.move
    (fun j hj => zf j (Or.inl (by omega))) (fun j hj => zs j (by omega)),?_,
    (zs 80 (by decide)).trans rows.r80,out,?_⟩
  · intro i
    have h := i.isLt
    have k := Label.sample_size_bound x
    have e := Freq.pow_room (u:=2) (v:=11) hn (by decide) (by decide)
    rw [zf _ (Or.inl (by omega)),rows.sample]
  · intro i h
    rw [zf i (Or.inr h),rows.empty i (by omega)]

end XYSort.RAM.WT.TG
end

-- Solutions.TablePass
section
namespace XYSort.RAM.Endpt.Build
open MS WT Filter
variable {n d : ℕ} [NeZero d]
theorem large_parameters :
    ∀ᶠ n : ℕ in atTop, modelBits n+3 ≤ n^2 ∧ 0<sampleLength n := by
  filter_upwards [modelBits_eventually,eventually_polylog 120000002 1 (by decide),
    eventually_polylog 1 8 (by decide),eventually_ge_atTop 120000000] with n bits log sm hn
  constructor
  · apply bits.2.trans
    rw [mul_right_comm,pow_two]
    rw [pow_one] at log
    exact Nat.mul_le_mul_right _ log
  · have pos := (parameter_bounds (n:=n) (by omega)).2.1
    have le : sampleDenom n ≤ n := by
      simpa only [one_mul,sampleDenom,Lpar,←pow_mul] using sm
    have := (Nat.le_self_pow (by decide : 2≠0) n)
    exact Nat.div_pos (by omega) (by omega)



end XYSort.RAM.Endpt.Build
end

section
open XYSort XYSort.RAM XYSort.RAM.Endpt XYSort.RAM.Endpt.Build
open MS WT Filter
variable {n d : ℕ} [NeZero d]
set_option maxHeartbeats 1600000 in
theorem solution {order : Cmd} (sort : SortSpec order) :
    TableBuilder (construct order) 393400 := by
  obtain ⟨safe,det,sort⟩ := sort
  refine ⟨Bool.and_eq_true_iff.mpr ⟨TG.guides_safe,Bool.and_eq_true_iff.mpr ⟨safe,grids_safe⟩⟩,
    Bool.and_eq_true_iff.mpr ⟨TG.guides_det,Bool.and_eq_true_iff.mpr ⟨det,grids_det⟩⟩,?_⟩
  filter_upwards [TG.guides_correct,large_parameters,eventually_ge_atTop 120000000] with n init par hn
  intro P hf X Y d inst x A B model _ tape s a q ha lo blank sample ready
  obtain ⟨t,ht,v,ev,ok,sm,v80,guides,empty⟩ :=
    init P hf X Y x A B model tape s a q ha blank sample ready
  obtain ⟨u,hu,w,ew,rw,mw,e,R,src⟩ := sort P X Y x A B (dropTape tape t) v a q
    hn hf par.1 model ha ok sm v80
  have pos : 0<sampleSize x := model.size.symm ▸ par.2
  have addr : n^13≤n^16 := Nat.pow_le_pow_right (by omega) (by decide)
  obtain ⟨l,hl,z,ez,rz,mz,fin,grids'⟩ := grids_correct P X Y (dropTape (dropTape tape t) u)
    hn hf ha par.1 model.length_nat model.size pos src
    (fun j hj => (mw j (Or.inr hj)).trans (empty j (addr.trans hj)))
  have low (j : ℕ) (hj : j<n^13) := (mz j hj).trans (mw j (Or.inl hj))
  have high := Freq.pow_room (u:=2) (v:=13) hn (by decide) (by decide)
  have sq : n^2 ≤ budget n := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  refine ⟨t+(u+l),by omega,z,.seq ev (.seq ew ez),lo,ha,fin,?_,(rz 80 (by decide)).trans src.r80,
    Finset.card_pos.mp pos,guides z low ((rz 81 (by decide)).trans (rw 81 (by decide)))
      ((rz 82 (by decide)).trans (rw 82 (by decide))),?_⟩
  · intro j
    have := Label.sample_size_bound x
    have := j.isLt
    rw [low _ (by omega),sm]
  · intro b
    have g := grids' b
    unfold reprF at g
    rw [model.sums] at g
    exact g
end
