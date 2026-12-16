-- Prove2me | solution 1 for XYSort.RAM.Request.Sampled.both_run
-- status  : ACCEPTED   (prove)
-- author  : @orz
-- created : 2026-12-16T10:02:39.62752+00:00
-- url     : https://prove2.me/submissions/8b6cbf8a-7f99-4503-a456-050d75fe9624

import Definitions.hex_5f.hex_c9.Def_XYSortInterfaces
import Theorems.hex_34.hex_89.Thm_XYSort_RAM_Request_Sampled_pcol

-- Solutions.Forest
section
namespace XYSort.Forest
open Finset
variable {V I : Type}
variable [DecidableEq V]
variable {s : State V I} {u v x y : V} {c : I → ℤ}
theorem preserve (h : s.name x = s.name y) :
    (join s u v c).name x = (join s u v c).name y ∧
    ∀ i, (join s u v c).pot x i - (join s u v c).pot y i = s.pot x i - s.pot y i := by
  by_cases eq : s.name u = s.name v
  · simp [join,eq,h]
  by_cases hx : s.name x = s.name u
  · have hy := h.symm.trans hx
    simp [join,eq,hx,hy]
  · have hy : s.name y ≠ s.name u := fun he => hx (h.trans he)
    simp [join,eq,hy,h]

theorem joined (s : State V I) (u v : V) (c : I → ℤ) :
    (join s u v c).name u = (join s u v c).name v := by
  by_cases eq : s.name u = s.name v
  · simp [join,eq]
  · simp [join,eq,Ne.symm eq]

theorem cases_join (h : (join s u v c).name x = (join s u v c).name y) :
    s.name x = s.name y ∨
    (s.name u ≠ s.name v ∧ s.name x = s.name u ∧ s.name y = s.name v) ∨
    (s.name u ≠ s.name v ∧ s.name y = s.name u ∧ s.name x = s.name v) := by
  by_cases eq : s.name u = s.name v
  · left; simpa [join,eq] using h
  simp only [join, if_neg eq] at h
  by_cases hx : s.name x = s.name u <;> by_cases hy : s.name y = s.name u
  · exact Or.inl (hx.trans hy.symm)
  · exact Or.inr (Or.inl ⟨eq,hx,by simpa [hx,hy] using h.symm⟩)
  · exact Or.inr (Or.inr ⟨eq,hy,by simpa [hx,hy] using h⟩)
  · exact Or.inl (by simpa [hx,hy] using h)

variable (l r : ℕ → V) (e : ℕ → I → ℤ)
theorem persist {t T : ℕ} (h : t ≤ T)
    (eq : (scan l r e t).name x = (scan l r e t).name y) :
    (scan l r e T).name x = (scan l r e T).name y ∧
    ∀ i, (scan l r e T).pot x i - (scan l r e T).pot y i =
      (scan l r e t).pot x i - (scan l r e t).pot y i := by
  induction T, h using Nat.le_induction with
  | base => exact ⟨eq,fun _ => rfl⟩
  | succ T h ih =>
    obtain ⟨hn,hp⟩ := preserve (u := l T) (v := r T) (c := e T) ih.1
    exact ⟨hn,fun i => (hp i).trans (ih.2 i)⟩

theorem connected_iff (t : ℕ) : Connected l r t x y ↔
    (scan l r e t).name x = (scan l r e t).name y := by
  constructor
  · intro conn
    apply conn
    exact fun k hk => (persist l r e (t := k+1) hk
      (joined (scan l r e k) (l k) (r k) (e k))).1
  · induction t generalizing x y with
    | zero =>
      intro h f _
      exact congrArg f h
    | succ t ih =>
      intro h f hf
      have prev : ∀ k < t, f (l k) = f (r k) := fun k hk => hf k (by omega)
      have edge := hf t (by omega)
      rw [scan] at h
      rcases cases_join h with h|⟨_,h1,h2⟩|⟨_,h1,h2⟩
      · exact ih h f prev
      · exact (ih h1 f prev).trans (edge.trans (ih h2 f prev).symm)
      · exact ((ih h1 f prev).trans (edge.trans (ih h2 f prev).symm)).symm

theorem bridge (ne : s.name u ≠ s.name v) (hu : s.name x = s.name u)
    (hv : s.name y = s.name v) (i : I) :
    (join s u v c).pot x i - (join s u v c).pot y i =
      (s.pot x i - s.pot u i) + c i + (s.pot v i - s.pot y i) := by
  simp only [join, if_neg ne, if_pos hu, if_neg (show s.name y ≠ s.name u from
    fun h => ne (h.symm.trans hv))]
  ring

end XYSort.Forest
end

-- Solutions.ForestSize
section
namespace XYSort.Forest
open Finset
variable {V I : Type} [DecidableEq V] [Fintype V]
variable (l r : ℕ → V) (e : ℕ → I → ℤ)
omit [Fintype V] in
theorem mem_kept {k t : ℕ} : k ∈ kept l r e t ↔ k < t ∧ taken l r e k := by
  simp only [kept,mem_filter,mem_range,taken]

theorem kept_count (t : ℕ) :
    (kept l r e t).card + (univ.image (scan l r e t).name).card ≤ Fintype.card V := by
  induction t with
  | zero => simp [kept,scan]
  | succ t ih =>
    let S := scan l r e t
    let u := l t
    let v := r t
    let C := univ.image S.name
    let C' := univ.image (join S u v (e t)).name
    by_cases eq : S.name u = S.name v
    · have k : kept l r e (t+1) = kept l r e t := by
        unfold kept
        rw [range_add_one,filter_insert,if_neg (not_not.mpr eq)]
      rw [k,scan]
      have sn : join S u v (e t) = S := if_pos eq
      exact sn.symm ▸ ih
    · have k : (kept l r e (t+1)).card = (kept l r e t).card+1 := by
        have hn : t ∉ kept l r e t := fun h => lt_irrefl t ((mem_kept l r e).mp h).1
        unfold kept at hn ⊢
        rw [range_add_one,filter_insert,if_pos eq,card_insert_of_notMem hn]
      have hu : S.name u ∈ C := mem_image_of_mem _ (mem_univ u)
      have sub : C' ⊆ C.erase (S.name u) := by
        intro z hz
        obtain ⟨w,_,rfl⟩ := mem_image.mp hz
        rw [mem_erase]
        simp only [join,if_neg eq]
        split
        · exact ⟨Ne.symm eq,mem_image_of_mem _ (mem_univ v)⟩
        · exact ⟨by assumption,mem_image_of_mem _ (mem_univ w)⟩
      have lt := card_le_card sub
      rw [card_erase_of_mem hu] at lt
      rw [k]
      change (kept l r e t).card + 1 + C'.card ≤ Fintype.card V
      change (kept l r e t).card + C.card ≤ Fintype.card V at ih
      have pos : 0 < C.card := card_pos.mpr ⟨_,hu⟩
      omega

end XYSort.Forest
end

-- Solutions.BinCuts
section
namespace XYSort
open Finset
theorem binReverse_step {i N : ℕ} (W : ℕ → ℕ) (hi : i < N) :
    binReverse N W i = binReverse N W (i+1) + 4 * W i - 1 := by
  unfold binReverse
  rw [show N-i = N-(i+1)+1 by omega, binScan, show N-1-(N-(i+1)) = i by omega]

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

/-- At most eight cuts are forbidden per unit of pivot weight. -/
theorem forbiddenCuts_card (N : ℕ) (W : ℕ → ℕ) :
    (forbiddenCuts N W).card ≤ 8 * ∑ i ∈ range N, W i := by
  cases N with
  | zero => simp [forbiddenCuts]
  | succ n =>
    obtain ⟨_,_,h₁,h₂⟩ := scan_interval (N := n+1) W
      (show 0 ≤ n+1 by omega) le_rfl
    have hz : binReverse (n+1) W (n+1) = 0 := by simp [binReverse, binScan]
    simp only [Nat.Ico_zero_eq_range, hz, show binScan W 0 = 0 by rfl] at h₁ h₂
    rw [sum_range_succ] at h₁
    rw [sum_range_succ'] at h₂
    unfold forbiddenCuts
    rw [Nat.add_sub_cancel, card_filter]
    calc
      _ ≤ ∑ i ∈ range n, ((if 0 < binScan W (i+1) then 1 else 0) +
          (if 0 < binReverse (n+1) W (i+1) then 1 else 0)) := by
        apply sum_le_sum
        intro i _
        split_ifs <;> omega
      _ ≤ _ := by rw [sum_add_distrib]; omega

/-- The two sets partition the interior cuts. -/
theorem cuts_cover {N c : ℕ} (W : ℕ → ℕ) (hc : c+1 < N) :
    c ∈ allowedCuts N W ∨ c ∈ forbiddenCuts N W := by
  by_cases h : c ∈ forbiddenCuts N W
  · exact Or.inr h
  exact Or.inl (mem_sdiff.mpr ⟨mem_range.mpr (by omega), h⟩)

end XYSort
end

-- Solutions.Residues
section
namespace XYSort
open Finset
variable {ι : Type} {H J : ℕ}
/-- Every full stretch of H internal positions in a block has a position at
the selected residue. Its cut must have been forbidden. -/
theorem block_length_bound {a b H r : ℕ} {allowed forbidden : Finset ℕ}
    (hr : r < H) (all : ∀ c ∈ Ico a (b-1), c ∈ allowed ∨ c ∈ forbidden)
    (nocut : ∀ c ∈ Ico a (b-1), c ∉ cutResidue allowed H r) :
    b - a ≤ ((forbidden ∩ Ico a (b-1)).card + 1) * H := by
  have hH : 0 < H := by omega
  let δ := (H - a % H + r) % H
  have hδ : δ < H := Nat.mod_lt _ hH
  have hmod : (a + δ) % H = r := by
    unfold δ
    rw [Nat.add_mod_mod,← Nat.mod_add_mod,← Nat.add_assoc,
      Nat.add_sub_of_le (Nat.mod_lt a hH).le,Nat.add_mod_left,Nat.mod_eq_of_lt hr]
  let m := (b-1-a)/H
  have count : m ≤ (forbidden ∩ Ico a (b-1)).card := by
    rw [← card_range m]
    apply card_le_card_of_injOn (fun i => a + δ + i * H)
    · intro i hi
      have hmul := (Nat.mul_le_mul_right H (Nat.succ_le_of_lt (mem_range.mp hi))).trans
        (Nat.div_mul_le_self (b-1-a) H)
      rw [Nat.succ_mul] at hmul
      have hpos : a + δ + i * H ∈ Ico a (b-1) := mem_Ico.mpr (by omega)
      refine mem_inter.mpr ⟨(all _ hpos).resolve_left ?_,hpos⟩
      intro hallow
      exact nocut _ hpos (mem_filter.mpr ⟨hallow,by rw [Nat.add_mul_mod_self_right,hmod]⟩)
    · intro i _ j _ he
      exact Nat.mul_right_cancel hH (Nat.add_left_cancel he)
  have h := (Nat.div_lt_iff_lt_mul hH).mp (Nat.lt_succ_of_le count)
  rw [Nat.succ_eq_add_one] at h
  omega

end XYSort
end

-- Solutions.BlockSize
section
namespace XYSort
open Finset
variable {N a b H r : ℕ} {W : ℕ → ℕ}
/-- The block [a,b) contains at most H bins per segment between forbidden cuts. -/
theorem block_length (hr : r < H) (hb : b ≤ N)
    (nocut : ∀ c ∈ Ico a (b-1), c ∉ cutResidue (allowedCuts N W) H r) :
    b - a ≤ ((forbiddenCuts N W ∩ Ico a (b-1)).card + 1) * H := by
  apply block_length_bound hr _ nocut
  intro c hc
  obtain ⟨_,h⟩ := mem_Ico.mp hc
  exact cuts_cover W (by omega)

end XYSort
end

-- Solutions.Blocks
section
namespace XYSort
open Finset
/-- Inclusive left endpoint, zero for the initial block. -/
def blockStart (N : ℕ) (C : Finset ℕ) (b : ℕ) : ℕ :=
  ((blockEnds N C).filter (· < b)).sup id

variable {N i a b H r : ℕ} {C : Finset ℕ} {W : ℕ → ℕ}
theorem mem_blockEnds : b ∈ blockEnds N C ↔ b ≤ N ∧ 0 < b ∧ (b = N ∨ b-1 ∈ C) := by
  simp [blockEnds]

theorem end_le_start (ha : a ∈ blockEnds N C) (hab : a < b) : a ≤ blockStart N C b :=
  le_sup (f := id) (mem_filter.mpr ⟨ha,hab⟩)

theorem block_membership (hb : b ∈ blockEnds N C) :
    b ≤ N ∧ blockStart N C b < b ∧
    (blockStart N C b = 0 ∨ blockStart N C b - 1 ∈ C) ∧
    (b = N ∨ b - 1 ∈ C) ∧
    ∀ c ∈ Ico (blockStart N C b) (b-1), c ∉ C := by
  obtain ⟨hN,hb',hcut⟩ := mem_blockEnds.mp hb
  have prev : blockStart N C b < b ∧ (blockStart N C b = 0 ∨ blockStart N C b - 1 ∈ C) := by
    unfold blockStart
    by_cases h : ((blockEnds N C).filter (· < b)).Nonempty
    · obtain ⟨a,ha,hmax⟩ := exists_mem_eq_sup _ h id
      obtain ⟨ha,hlt⟩ := mem_filter.mp ha
      rw [hmax]
      exact ⟨hlt,Or.inr ((mem_blockEnds.mp ha).2.2.resolve_left (by omega))⟩
    · rw [not_nonempty_iff_eq_empty.mp h,sup_empty]
      exact ⟨hb',Or.inl rfl⟩
  refine ⟨hN,prev.1,prev.2,hcut,?_⟩
  intro c hc h
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hc
  have hc' : c+1 ∈ blockEnds N C :=
    mem_blockEnds.mpr ⟨by omega,by omega,Or.inr (by simpa using h)⟩
  have := end_le_start hc' (show c+1 < b by omega)
  omega

theorem blockOf_mem (C : Finset ℕ) (hi : i < N) :
    blockOf N C i ∈ blockEnds N C ∧ i ∈ Ico (blockStart N C (blockOf N C i)) (blockOf N C i) := by
  let S := (blockEnds N C).filter (i < ·)
  have h : S.Nonempty :=
    ⟨N,mem_filter.mpr ⟨mem_blockEnds.mpr ⟨le_rfl,by omega,Or.inl rfl⟩,hi⟩⟩
  have he : blockOf N C i = S.min' h := dif_pos h
  rw [he]
  obtain ⟨hm,hi'⟩ := mem_filter.mp (min'_mem S h)
  refine ⟨hm,mem_Ico.mpr ⟨Finset.sup_le ?_,hi'⟩⟩
  intro a ha
  obtain ⟨ha,hlt⟩ := mem_filter.mp ha
  exact le_of_not_gt (fun hia => hlt.not_ge (min'_le S a (mem_filter.mpr ⟨ha,hia⟩)))

theorem block_disjoint (N : ℕ) (C : Finset ℕ) :
    (blockEnds N C : Set ℕ).PairwiseDisjoint fun b => Ico (blockStart N C b) b := by
  intro a ha b hb hne
  refine disjoint_left.mpr ?_
  intro i hi hj
  obtain ⟨hi₁,hi₂⟩ := mem_Ico.mp hi
  obtain ⟨hj₁,hj₂⟩ := mem_Ico.mp hj
  rcases lt_or_gt_of_ne hne with h | h
  · exact hi₂.not_ge ((end_le_start ha h).trans hj₁)
  · exact hj₂.not_ge ((end_le_start hb h).trans hi₁)

theorem blockOf_eq (hb : b ∈ blockEnds N C) (hi : i ∈ Ico (blockStart N C b) b) :
    blockOf N C i = b := by
  have ⟨he,hm⟩ := blockOf_mem C ((mem_Ico.mp hi).2.trans_le (mem_blockEnds.mp hb).1)
  by_contra h
  exact disjoint_left.mp (block_disjoint N C he hb h) hm hi

/-- Any term from a different, no later bin is separated by a selected cut. -/
theorem earlier_cut (hab : a ≤ b) (hb : b < N) (hne : blockOf N C a ≠ blockOf N C b) :
    ∃ c ∈ C, a ≤ c ∧ c < b := by
  obtain ⟨he,hm⟩ := blockOf_mem C hb
  obtain ⟨hl,hr⟩ := mem_Ico.mp hm
  have ha : a < blockStart N C (blockOf N C b) :=
    lt_of_not_ge (fun h => hne (blockOf_eq he (mem_Ico.mpr ⟨h,hab.trans_lt hr⟩)))
  have hcut := (block_membership he).2.2.1.resolve_left (by omega)
  exact ⟨_,hcut,by omega,by omega⟩

theorem same_block_iff (hab : a ≤ b) (hb : b < N) :
    blockOf N C a = blockOf N C b ↔ ¬ ∃ c ∈ C, a ≤ c ∧ c < b := by
  constructor
  · rintro he ⟨c,hc,ha,hb'⟩
    have hm := (blockOf_mem C (hab.trans_lt hb)).2
    rw [he] at hm
    obtain ⟨hend,hmb⟩ := blockOf_mem C hb
    have := (mem_Ico.mp hm).1
    have := (mem_Ico.mp hmb).2
    exact (block_membership hend).2.2.2.2 c (mem_Ico.mpr (by omega)) hc
  · exact fun h => by_contra fun hn => h (earlier_cut hab hb hn)

end XYSort
end

-- Solutions.Shifts
section
namespace XYSort.Blocks
open Finset
open scoped Classical
variable {n ℓ N i j b : ℕ} {r V W : ℕ → ℕ} {C : Finset ℕ}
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

theorem blockNo_iff_blockOf {a : ℕ} (hab : a ≤ b) (hb : b < N) :
    blockNo C a = blockNo C b ↔ blockOf N C a = blockOf N C b := by
  rw [blockNo_eq hab, same_block_iff hab hb]
  exact and_iff_right hab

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

theorem cols_card (H a b : ℕ) (hrep : ∀ i, ∀ r < a,
    (univ.image (A.rep i r)).card ≤ min (A.m i) (2^k)) :
    (A.cols H a b).card ≤ (A.pivots H b).card +
      ∑ i ∈ A.bins H b, a * min (A.m i) (2^k) := by
  apply (card_union_le _ _).trans
  refine Nat.add_le_add card_image_le (card_biUnion_le.trans (sum_le_sum ?_))
  intro i _
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _r ∈ range a, min (A.m i) (2^k) :=
      sum_le_sum (fun r hr => card_image_le.trans (hrep i r (mem_range.mp hr)))
    _ = _ := by simp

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

-- Solutions.BlockDrawLaw
section
namespace XYSort.RAM.BlockDraw
open Finset Filter
variable {n M : ℕ} {F : Family M}
theorem off_next (n : ℕ) (F : Family M) (i : Fin F.ℓ) :
    off n F (i.val+1)=off n F i.val+count n F i := by
  have eq : (univ.filter fun j : Fin F.ℓ => j.val < i.val+1) =
      insert i (univ.filter fun j : Fin F.ℓ => j.val < i.val) := by
    ext j; simp only [mem_insert,mem_filter,mem_univ,true_and,Fin.ext_iff];omega
  unfold off; rw [eq,sum_insert (by simp),add_comm]

theorem off_mono (n : ℕ) (F : Family M) : Monotone (off n F) := by
  intro i j h
  apply sum_le_sum_of_subset
  intro x hx; exact mem_filter.mpr ⟨mem_univ _,((mem_filter.mp hx).2).trans_le h⟩

theorem off_le (n : ℕ) (F : Family M) (i : ℕ) : off n F i ≤ ∑ j, count n F j :=
  sum_le_sum_of_subset (filter_subset _ _)

theorem cap_bound (n : ℕ) : cut n + capacity n = n^2 := by unfold cut capacity cut; omega

theorem Bounds.endpos (b : Bounds n F) (i : Fin F.ℓ) :
    off n F i.val + count n F i ≤ capacity n := by
  rw [← off_next]; exact (off_le _ _ _).trans b.fits

end XYSort.RAM.BlockDraw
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

-- Solutions.Auxiliary
section
namespace XYSort.Auxiliary
open Finset
variable {V I : Type} {r T : ℕ}
variable (E : ℕ → Fin r → V × V)
theorem extends_old (t : ℕ) : relation E t ≤ relation E (t+1) := by
  intro x y h
  rw [relation]
  exact Relation.EqvGen.rel x y (.inl h)

theorem joins_new (t : ℕ) (fresh : FreshBatch (relation E t) (E t)) (i : Fin r) :
    (relation E (t+1)).r (E t i).1 (E t i).2 := by
  rw [relation]
  exact Relation.EqvGen.rel _ _ (.inr ⟨fresh,i,rfl⟩)

variable [NeZero r]
private theorem edge_at {t : ℕ} (fresh : FreshBatch (relation E t) (E t))
    (i : Fin r) : edge E (i.val+r*t) = E t i := by
  have hd : (i.val+r*t) / r = t := by
    rw [Nat.add_mul_div_left _ _ (NeZero.pos r), Nat.div_eq_of_lt i.isLt, zero_add]
  have hi : index r (i.val+r*t) = i := Fin.ext (by simp [index, Nat.mod_eq_of_lt i.isLt])
  simp [edge,hd,hi,fresh]

theorem recorded (t : ℕ) (x y : V) (conn : (relation E t).r x y) :
    Forest.Connected (lhs E) (rhs E) (r*t) x y := by
  intro f H
  induction t generalizing x y with
  | zero =>
    rw [relation] at conn
    exact congrArg f conn
  | succ t ih =>
    have prev : ∀ k < r*t, f (lhs E k) = f (rhs E k) := by
      intro k hk
      apply H
      rw [Nat.mul_succ]
      omega
    rw [relation] at conn
    induction conn with
    | rel a b h =>
      rcases h with h | ⟨fresh,i,eq⟩
      · exact ih a b h prev
      · have hi := H (i.val+r*t) (by rw [Nat.mul_succ]; omega)
        simpa [lhs,rhs,edge_at E fresh i,eq] using hi
    | refl => rfl
    | symm _ _ _ h => exact h.symm
    | trans _ _ _ _ _ h g => exact h.trans g

variable [DecidableEq V]
variable (gap : ℕ → Fin r → I → ℤ) (var : ℕ → I → ℤ)
omit [DecidableEq V] [NeZero r] in
theorem first_spec {t : ℕ} (h : ¬ FreshBatch (relation E t) (E t)) :
    (relation E t).r (E t (first E h)).1 (E t (first E h)).2 :=
  (mem_linked E _ _).mp ((linked E t).min'_mem _)

end XYSort.Auxiliary
end

-- Solutions.HeavyExpressions
section
namespace XYSort.Cross
open Finset Signed
open scoped Classical
variable {M n q r K : ℕ} [NeZero r] {tag : Fin M → Fin q}
    {P Q : Fin M → IndexPair n}
namespace Batches
variable (B : Batches tag P Q r K)
section nonempty
variable [NeZero K]
theorem batch_val (k : Fin K) : batch k.val = k :=
  Fin.ext (Nat.mod_eq_of_lt k.isLt)

end nonempty
end Batches
end XYSort.Cross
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

end XYSort.Family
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

-- Solutions.BlockDrawData
section
namespace XYSort.RAM.BlockDraw
open Finset MS
variable {n M t : ℕ} {F : Family M} {U : Program} {s z y : Data}
theorem stable_base (base : Base n s) (h : Stable s z t) : Base n z :=
  ⟨(h _ (by omega)).trans base.1,(h _ (by omega)).trans base.2.1,
    (h _ (by omega)).trans base.2.2⟩

theorem bounds_q (hn : 32 ≤ n) (b : Bounds n F) (i : Fin F.ℓ) :
    F.q i ≤ n^2 ∧ F.q i * Hpar n ≤ n^2 ∧ count n F i ≤ n^2 := by
  have h : count n F i ≤ n^2 := by have := b.endpos i; have := cap_bound n;omega
  have hp : 0 < Hpar n := (rootCeil_bounds (by omega) (by decide : 8≤1000)).1
  have he : 0 < ell n := Nat.clog_pos (by decide) (by omega)
  have le : F.q i * Hpar n ≤ n^2 := (Nat.le_mul_of_pos_right _ (pow_pos he 2)).trans h
  exact ⟨(Nat.le_mul_of_pos_right _ hp).trans le,le,h⟩

end XYSort.RAM.BlockDraw
end

-- Solutions.BatchRank
section
namespace XYSort.RAM.Gap.Batch
open Finset
variable {M n q r : ℕ}
theorem side_lt (b c : Bool) : side b c < 4 := by cases b <;> cases c <;> decide

variable (tag : Fin M → Fin q) (P Q : Fin M → IndexPair n)
theorem pack_lt {a u x : ℕ} (ha : a<u) (hx : x<n) : a*n+x < u*n := by
  have h := Nat.mul_le_mul_right n ha
  rw [Nat.succ_mul] at h
  omega

theorem key_lt (hq : q ≤ n) (e : Event M) : key tag P Q e < 4*n^3 := by
  rw [show 4*n^3=4*n*n*n by ring]
  exact pack_lt (pack_lt (pack_lt (side_lt _ _) ((tag e.1).isLt.trans_le hq))
    (pairCoord _ _).isLt) (pairCoord _ _).isLt

end XYSort.RAM.Gap.Batch
end

-- Solutions.UnionForest
section
namespace XYSort.RAM.UF
open MS Forest Finset
variable {N a x y i j k h r : ℕ} {s z : Data}
theorem Walk.root (w : Walk s a N x r h) : r<N ∧ parent s a r=r := by
  induction w with
  | stop hr hp => exact ⟨hr,hp⟩
  | more _ _ _ _ ih => exact ih

theorem Walk.move (w : Walk s a N x r h) (eq : ∀ i < N, parent z a i=parent s a i) :
    Walk z a N x r h := by
  induction w with
  | stop hr hp => exact .stop hr ((eq _ hr).trans hp)
  | more hx hp ne _ ih => exact .more hx ((eq _ hx).trans hp) ne ih

variable {V I : Type} [DecidableEq V] [Fintype V] {enc : V ≃ Fin N}
    {f : V → ℕ} {S T : Forest.State V I} {u v : V} {c : I → ℤ}
theorem Represents.root (ok : Represents s a enc S f) (x : V) :
    f x<N ∧ parent s a (f x)=f x := by
  obtain ⟨_,w,_⟩ := ok.paths x
  exact w.root

theorem Represents.move (ok : Represents s a enc S f)
    (mem : ∀ t, a≤t → t<a+4*N → z.mem t=s.mem t) : Represents z a enc S f := by
  have eq (x : V) : weight z a (f x)=weight s a (f x) := by
    have := (ok.root x).1
    unfold weight addr
    exact mem _ (by omega) (by omega)
  refine ⟨fun x => ?_,ok.same,fun x => (eq x).trans_le (ok.bound x)⟩
  obtain ⟨h,w,b⟩ := ok.paths x
  exact ⟨h,w.move (by intro i hi; unfold parent addr; exact mem _ (by omega) (by omega)),b.trans_eq (eq x).symm⟩

end XYSort.RAM.UF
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

-- Solutions.UnionInsert
section
namespace XYSort.RAM.UF
open MS Forest
variable {N a x y n t b : ℕ} {s z : Data} {V I : Type} [DecidableEq V] [Fintype V]
  {enc : V ≃ Fin N} {S : Forest.State V I} {f : V → ℕ}
theorem Realizes.move (ok : Realizes s a enc S)
    (mem : ∀ i, a≤ i → i<a+4*N → z.mem i=s.mem i) : Realizes z a enc S := by
  obtain ⟨f,h⟩ := ok
  exact ⟨f,h.move mem⟩

end XYSort.RAM.UF
end

-- Solutions.UnionScan
section
namespace XYSort.RAM.UF
open MS Forest
variable {N a n t b m : ℕ} {s z : Data} {V I : Type} [DecidableEq V] [Fintype V]
  {enc : V ≃ Fin N} {l r : ℕ → V} {e : ℕ → I → ℤ}
theorem AtTime.move (ok : AtTime s a enc l r e t)
    (mem : ∀ i, a≤ i → i<a+4*N → z.mem i=s.mem i) : AtTime z a enc l r e t := by
  refine ⟨ok.1.move mem,fun i => ?_⟩
  rw [←ok.2 i]
  unfold Recorded parent addr
  constructor <;> rintro ⟨j,hj,d,w⟩
  · rw [mem _ (by omega) (by omega)] at d w
    exact ⟨j,hj,d,w⟩
  · exact ⟨j,hj,by rw [mem _ (by omega) (by omega)]; exact d,
      by rw [mem _ (by omega) (by omega)]; exact w⟩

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

-- Solutions.BatchCode
section
namespace XYSort.RAM.Gap.Batch
open MS
variable {M n m q j : ℕ} {s y z : Data} {tag : Fin M → Fin q} {P Q : Fin M → IndexPair n}
def Keep (s z : Data) (m : ℕ) := ∀ j, (j < 2 ∨ j=9 ∨ m<j) → j ≠ 35 → z.reg j=s.reg j

theorem Keep.base (u : Keep s z m) (b : Base n s) : Base n z :=
  ⟨(u _ (Or.inl (by decide)) (by decide)).trans b.1,
   (u _ (Or.inl (by decide)) (by decide)).trans b.2.1,
   (u _ (Or.inr (.inl rfl)) (by decide)).trans b.2.2⟩

structure Ptr (n : ℕ) (s : Data) : Prop where
  cnt : s.reg 25=2*n^4
  key : s.reg 26=3*n^4
  endT : s.reg 27=3*n^4+4*n^2
  occ : s.reg 28=4*n^4
  sq : s.reg 29=n^2
  rev : s.reg 30=2*n^4+4*n^3
  mark : s.reg 31=3*n^4+8*n^2

structure Row (s : Data) (tag : Fin M → Fin q) (P Q : Fin M → IndexPair n) (i : Fin M) : Prop where
  p : s.reg 16=(indexCell n (P i)).val
  qid : s.reg 17=(indexCell n (Q i)).val
  tagId : s.reg 18=(tag i).val
  idx : s.reg 19=i.val

theorem Row.stays {i : Fin M} (p : Row s tag P Q i) (u : Keep s z 15) : Row z tag P Q i := by
  obtain ⟨a,b,c,d⟩ := p
  constructor <;> rw [u _ (by decide) (by decide)] <;> assumption

theorem coord {B : ℕ} (fn : n<B) (x : IndexPair n) (b : Bool) :
    ((if b then Op.div else Op.rem).eval B (indexCell n x).val n)%B =
      (pairCoord b x).val := by
  cases b
  · simp only [Bool.false_eq_true,if_false,Op.eval,indexCell_rem,pairCoord,
      Nat.mod_eq_of_lt (x.2.isLt.trans fn)]
  · simp only [if_true,Op.eval,indexCell_div,pairCoord,Nat.mod_eq_of_lt (x.1.isLt.trans fn)]

variable (A : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix A n))
theorem make_key (hn : 30 ≤ n) (space : n^6 < radix A n) (hq : q ≤ n)
    (base : Base n s) (e : Event M) (row : Row s tag P Q e.1) :
    ∃ z, Exec A X Y tape (straight (keyOps e.2.1 e.2.2)) s 10 z ∧ Stable s z 15 ∧ z.mem=s.mem ∧
      z.reg 2 = key tag P Q e ∧ z.reg 3 = 1+side e.2.1 e.2.2 := by
  obtain ⟨a,b,c,d,f⟩ := spaces hn
  have h := side_lt e.2.1 e.2.2
  have p := (pairCoord e.2.1 (P e.1)).isLt
  have u := (pairCoord e.2.2 (Q e.1)).isLt
  have t := (tag e.1).isLt.trans_le hq
  have h1 := pack_lt h t
  have h2 := pack_lt h1 p
  have h3 := pack_lt h2 u
  rw [show 4*n*n*n=4*n^3 by ring] at h3
  rw [show 4*n*n=4*n^2 by ring] at h2
  have w : n < radix A n := by omega
  have w0 : side e.2.1 e.2.2 < radix A n := by omega
  have w1 : 1+side e.2.1 e.2.2 < radix A n := by omega
  have w2 : side e.2.1 e.2.2*n < radix A n := by omega
  have w3 : side e.2.1 e.2.2*n+(tag e.1).val < radix A n := by omega
  have w4 : (side e.2.1 e.2.2*n+(tag e.1).val)*n < radix A n := by omega
  have w5 : (side e.2.1 e.2.2*n+(tag e.1).val)*n+(pairCoord e.2.1 (P e.1)).val < radix A n := by omega
  have w6 : ((side e.2.1 e.2.2*n+(tag e.1).val)*n+(pairCoord e.2.1 (P e.1)).val)*n < radix A n := by omega
  have w7 := h3.trans (show 4*n^3 < radix A n by omega)
  refine ⟨_,straight_exec A X Y _ tape s,?_,rfl,?_⟩
  · intro j hj
    simp only [keyOps,calculate,Prim.eval,Data.write,show j≠2 by omega,show j≠3 by omega,
      show j≠4 by omega,show j≠5 by omega,if_false]
  simp (config:={decide:=true}) only [keyOps,calculate,Prim.eval,Data.write,
    show ∀ x y, Op.add.eval (radix A n) x y = x+y from fun _ _ => rfl,
    show ∀ x y, Op.mul.eval (radix A n) x y = x*y from fun _ _ => rfl,
    if_true,if_false,row.p,row.qid,row.tagId,base.1,base.2.1,coord w,key,code,
    Nat.mod_eq_of_lt w0,Nat.mod_eq_of_lt w1,Nat.mod_eq_of_lt w2,Nat.mod_eq_of_lt w3,
    Nat.mod_eq_of_lt w4,Nat.mod_eq_of_lt w5,Nat.mod_eq_of_lt w6,Nat.mod_eq_of_lt w7,and_self]

end XYSort.RAM.Gap.Batch
end

-- Solutions.BatchFeed
section
namespace XYSort.RAM.Gap.Batch
open MS
variable {M n : ℕ} {s z : Data} {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
structure Addr (n : ℕ) (s : Data) : Prop where
  xs : s.reg 21=n^3
  tags : s.reg 22=1+21*n^2
  dest : s.reg 23=1+2*n^2
  cells : s.reg 24=1+4*n^2

variable (A : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix A n))
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 3000 in
theorem setup_correct (hn : 30 ≤ n) (space : n^6 < radix A n) (base : Base n s) :
    ∃ z, Exec A X Y tape (straight setupOps) s 25 z ∧ Keep s z 31 ∧
      z.mem=s.mem ∧ z.reg 20=1 ∧ z.reg 35=0 ∧ Ptr n z ∧ Addr n z := by
  obtain ⟨a,b,c,d,f⟩ := spaces hn
  have h0 : 1 < radix A n := by omega
  have h1 : 2 < radix A n := by omega
  have h2 : 3 < radix A n := by omega
  have h3 : 4 < radix A n := by omega
  have h4 : 8 < radix A n := by omega
  have h5 : 21 < radix A n := by omega
  have h6 : n^2 < radix A n := by omega
  have h7 : n^3 < radix A n := by omega
  have h8 : n^4 < radix A n := by omega
  have h9 : 21*n^2 < radix A n := by omega
  have h10 : 1+21*n^2 < radix A n := by omega
  have h11 : 2*n^2 < radix A n := by omega
  have h12 : 1+2*n^2 < radix A n := by omega
  have h13 : 4*n^2 < radix A n := by omega
  have h14 : 1+4*n^2 < radix A n := by omega
  have h15 : 2*n^4 < radix A n := by omega
  have h16 : 3*n^4 < radix A n := by omega
  have h17 : 4*n^4 < radix A n := by omega
  have h18 : 3*n^4+4*n^2 < radix A n := by omega
  have h19 : 4*n^3 < radix A n := by omega
  have h20 : 2*n^4+4*n^3 < radix A n := by omega
  have h21 : 8*n^2 < radix A n := by omega
  have h22 : 3*n^4+8*n^2 < radix A n := by omega
  have res : ∃ z, Exec A X Y tape (straight setupOps) s 25 z ∧ Keep s z 31 ∧
      z.mem=s.mem ∧ z.reg 20=1 ∧ z.reg 35=0 ∧ z.reg 25=2*n^4 ∧ z.reg 26=3*n^4 ∧
      z.reg 27=3*n^4+4*n^2 ∧ z.reg 28=4*n^4 ∧ z.reg 29=n^2 ∧ z.reg 30=2*n^4+4*n^3 ∧
      z.reg 31=3*n^4+8*n^2 ∧ z.reg 21=n^3 ∧ z.reg 22=1+21*n^2 ∧ z.reg 23=1+2*n^2 ∧
      z.reg 24=1+4*n^2 := by
    refine ⟨_,straight_exec A X Y setupOps tape s,?_,rfl,?_⟩
    · intro j hj dj
      simp only [setupOps,calculate,Prim.eval,Data.write,dj,if_false,
        show j≠2 by omega,show j≠3 by omega,show j≠4 by omega,show j≠5 by omega,
        show j≠6 by omega,show j≠7 by omega,show j≠20 by omega,show j≠21 by omega,
        show j≠22 by omega,show j≠23 by omega,show j≠24 by omega,show j≠25 by omega,
        show j≠26 by omega,show j≠27 by omega,show j≠28 by omega,show j≠29 by omega,
        show j≠30 by omega,show j≠31 by omega]
    simp (config:={decide:=true}) only [setupOps,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,base.1,base.2.1,Nat.zero_mod,show n*n=n^2 by ring,show n^2*n=n^3 by ring,show n^3*n=n^4 by ring,
      Nat.mod_eq_of_lt h0,Nat.mod_eq_of_lt h1,Nat.mod_eq_of_lt h2,Nat.mod_eq_of_lt h3,
      Nat.mod_eq_of_lt h4,Nat.mod_eq_of_lt h5,Nat.mod_eq_of_lt h6,Nat.mod_eq_of_lt h7,
      Nat.mod_eq_of_lt h8,Nat.mod_eq_of_lt h9,Nat.mod_eq_of_lt h10,Nat.mod_eq_of_lt h11,
      Nat.mod_eq_of_lt h12,Nat.mod_eq_of_lt h13,Nat.mod_eq_of_lt h14,Nat.mod_eq_of_lt h15,
      Nat.mod_eq_of_lt h16,Nat.mod_eq_of_lt h17,Nat.mod_eq_of_lt h18,Nat.mod_eq_of_lt h19,
      Nat.mod_eq_of_lt h20,Nat.mod_eq_of_lt h21,Nat.mod_eq_of_lt h22,
      and_self]
  obtain ⟨z,exec,keep,mem,r20,r35,p1,p2,p3,p4,p5,p6,p7,a1,a2,a3,a4⟩ := res
  exact ⟨z,exec,keep,mem,r20,r35,⟨p1,p2,p3,p4,p5,p6,p7⟩,⟨a1,a2,a3,a4⟩⟩

set_option maxHeartbeats 700000 in
theorem load_correct (hn : 30 ≤ n) (space : n^6 < radix A n) (hm : M ≤ n^2)
    (hq : matchingCount n ≤ n) (base : Base n s) (addr : Addr n s) (src : Links s tag P Q)
    (i : Fin M) (r20 : s.reg 20=1+i.val) :
    ∃ z, Exec A X Y tape (straight loadOps) s 12 z ∧ Stable s z 19 ∧
      z.mem=s.mem ∧ Row z tag P Q i := by
  obtain ⟨a,b,c,d,f⟩ := spaces hn
  have len := sampleLength_le (show 2 ≤ n by omega)
  let x := s.mem (n^3+i.val)
  let u := s.mem (1+2*n^2+x)
  obtain ⟨hx,hu,ht,hp,hq'⟩ := src i
  change x < sampleLength n at hx
  change u < sampleLength n at hu
  have tagb := (tag i).isLt.trans_le hq
  have h0 : n^2 < radix A n := by omega
  have h1 : n^3+i.val < radix A n := by omega
  have h2 : x < radix A n := by omega
  have h3 : 1+2*n^2+x < radix A n := by omega
  have h4 : u < radix A n := by omega
  have h5 : 1+21*n^2+x < radix A n := by omega
  have h6 : (tag i).val+1 < radix A n := by omega
  have h7 : 1+4*n^2+u < radix A n := by omega
  have h8 : 1+4*n^2+x < radix A n := by omega
  have h9 := (indexCell n (P i)).isLt.trans h0
  have h10 := (indexCell n (Q i)).isLt.trans h0
  have sub1 : (1+i.val+radix A n-1)%radix A n = i.val := by
    rw [show 1+i.val+radix A n-1=i.val+radix A n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  have sub2 : ((tag i).val+1+radix A n-1)%radix A n = (tag i).val := by
    rw [show (tag i).val+1+radix A n-1=(tag i).val+radix A n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  unfold u x at h4 h7
  unfold x at h2 h3 h5 h8
  refine ⟨_,straight_exec A X Y loadOps tape s,?_,rfl,?_⟩
  · intro j hj
    simp only [loadOps,calculate,Prim.eval,Data.write,if_false,show j≠2 by omega,show j≠3 by omega,
      show j≠16 by omega,show j≠17 by omega,show j≠18 by omega,show j≠19 by omega]
  have row : ∀ z : Data, z.reg 16=(indexCell n (P i)).val → z.reg 17=(indexCell n (Q i)).val →
      z.reg 18=(tag i).val → z.reg 19=i.val → Row z tag P Q i := fun _ => Row.mk
  apply row
  all_goals
    simp (config:={decide:=true}) only [loadOps,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,r20,base.2.1,addr.xs,addr.dest,addr.tags,addr.cells,ht,hp,hq',sub1,sub2,
      Nat.mod_eq_of_lt h1,Nat.mod_eq_of_lt h2,Nat.mod_eq_of_lt h3,Nat.mod_eq_of_lt h4,
      Nat.mod_eq_of_lt h5,Nat.mod_eq_of_lt h6,Nat.mod_eq_of_lt h7,Nat.mod_eq_of_lt h8,
      Nat.mod_eq_of_lt h9,Nat.mod_eq_of_lt h10]

end XYSort.RAM.Gap.Batch
end

-- Solutions.AuxData
section
namespace XYSort.RAM.Gap.Aux
open Cross MS Signed Auxiliary Finset
open scoped Classical
variable {n r M K : ℕ} {s z : Data} {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
def Room (n R : ℕ) :=
  30 ≤ n ∧ 30*n ≤ n^2 ∧ 30*n^2 ≤ n^3 ∧ 30*n^3 ≤ n^4 ∧ 30*n^4 ≤ n^5 ∧ 30*n^5 < R

theorem light_le (hn : 30 ≤ n) : lightR n ≤ n := by
  unfold lightR; have := Nat.sqrt_le_self (n-1);omega

theorem side_lt (hq : matchingCount n ≤ n)
    (B : Batches tag P Q (lightR n) K) (i : Fin K) : Batch.label B i < 4*n^3 := by
  exact Batch.key_lt _ _ _ hq _

variable [NeZero r]
omit [NeZero r] in
theorem witness_zero (E : Edges n r) (t : ℕ) :
    witness E t = 0 ↔ FreshBatch (relation E t) (E t) := by
  unfold witness; split <;> simp_all

theorem raw_at (E : Edges n r) (t : ℕ) (i : Fin r) :
    rawL E (r*t+i.val)=(E t i).1 ∧ rawR E (r*t+i.val)=(E t i).2 := by
  have d : (r*t+i.val)/r=t := by
    rw [add_comm,Nat.add_mul_div_left _ _ (NeZero.pos r),Nat.div_eq_of_lt i.isLt,zero_add]
  have m : Auxiliary.index r (r*t+i.val)=i := Fin.ext (by simp [Auxiliary.index,Nat.mod_eq_of_lt i.isLt])
  simp only [rawL,rawR,d,m,and_self]

theorem conn_iff (E : Edges n r) (t : ℕ) (u v : Vertex n) :
    Forest.Connected (Auxiliary.lhs E) (Auxiliary.rhs E) (r*t) u v ↔ (relation E t).r u v := by
  refine ⟨?_,recorded E t u v⟩
  intro conn
  let a := relation E t
  let f := fun x => if a.r u x then u else v
  have valid (k) (hk : k<r*t) : a.r (Auxiliary.lhs E k) (Auxiliary.rhs E k) := by
    have lt : k/r<t := (Nat.div_lt_iff_lt_mul (NeZero.pos r)).mpr (by rwa [mul_comm])
    have mono : Monotone (relation E) := monotone_nat_of_le_succ (extends_old E)
    by_cases h : FreshBatch (relation E (k/r)) (E (k/r))
    · have le := mono (show k/r+1 ≤ t from lt)
      simp only [Auxiliary.lhs,Auxiliary.rhs,edge,if_pos h]
      exact le (joins_new E _ h (Auxiliary.index r k))
    · simp only [Auxiliary.lhs,Auxiliary.rhs,edge,if_neg h];exact a.refl _
  have same (k) (hk : k<r*t) : f (Auxiliary.lhs E k) = f (Auxiliary.rhs E k) := by
    have h := valid k hk
    unfold f
    by_cases g : a.r u (Auxiliary.lhs E k)
    · rw [if_pos g,if_pos (a.trans g h)]
    · rw [if_neg g,if_neg (show ¬ a.r u (Auxiliary.rhs E k) from fun d => g (a.trans d (a.symm h)))]
  have eq := conn f same
  by_contra bad
  simp only [f,if_pos (a.refl u),if_neg (show ¬a.r u v from bad)] at eq
  exact bad (eq ▸ a.refl u)

end XYSort.RAM.Gap.Aux
end

-- Solutions.UnionPaths
section
namespace XYSort.RAM.UF
open MS Forest Finset
variable {N h k m : ℕ} {s z : Data} {V I : Type} [DecidableEq V] [Fintype V]
  {enc : V ≃ Fin N} {l r : ℕ → V} {e : ℕ → I → ℤ} {S : Forest.State V I}
  {U : Finset V}
omit [Fintype V] in
theorem root_zero (l r : ℕ → V) (e : ℕ → I → ℤ) (m : ℕ) (x : V) :
    let S := Forest.scan l r e m
    S.name (S.name x) = S.name x ∧ ∀ i, S.pot (S.name x) i = 0 := by
  induction m generalizing x with
  | zero => exact ⟨rfl,fun _ => rfl⟩
  | succ m ih =>
    by_cases eq : (Forest.scan l r e m).name (l m) = (Forest.scan l r e m).name (r m)
    · simpa [Forest.scan,join,eq] using ih x
    by_cases hx : (Forest.scan l r e m).name x = (Forest.scan l r e m).name (l m)
    · simp [Forest.scan,join,eq,hx,(ih (r m)).1,Ne.symm eq,(ih (r m)).2]
    · simp [Forest.scan,join,eq,hx,(ih x).1,(ih x).2]

omit [Fintype V] in
theorem kept_value (ht : k<m) (hk : taken l r e k) (i : I) :
    (Forest.scan l r e m).pot (l k) i - (Forest.scan l r e m).pot (r k) i = e k i := by
  rw [(persist l r e (t:=k+1) ht (joined _ _ _ _)).2 i,Forest.scan]
  simpa using bridge (s:=Forest.scan l r e k) (u:=l k) (v:=r k)
    (x:=l k) (y:=r k) (c:=e k) hk rfl rfl i

theorem reach_roots (h₀ : roots (Forest.scan l r e m) ⊆ U)
    (cl : ∀ j<m, taken l r e j → (l j ∈ U ↔ r j ∈ U)) : U = univ := by
  have aux (t : ℕ) (ht : t≤m) (x : V) : x ∈ U ↔ (Forest.scan l r e t).name x ∈ U := by
    induction t generalizing x with
    | zero => rfl
    | succ t ih =>
      by_cases eq : (Forest.scan l r e t).name (l t) = (Forest.scan l r e t).name (r t)
      · simpa [Forest.scan,join,eq] using ih (by omega) x
      have old := ih (by omega) x
      simp only [Forest.scan,join,if_neg eq]
      split
      next hx =>
        rw [hx] at old
        exact old.trans ((ih (by omega) (l t)).symm.trans ((cl t ht eq).trans
          (ih (by omega) (r t))))
      next => exact old
  exact eq_univ_of_forall (fun x => (aux m le_rfl x).mpr
    (h₀ (mem_filter.mpr ⟨mem_univ _,(root_zero l r e m x).1⟩)))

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

theorem Built.ticket (w : Built s h enc S e m k U) (i : ℕ) (hi : i<k) :
    UF.ticket s h i<m := by
  induction w with
  | start => omega
  | @add k U x y b _ _ _ op ih =>
    by_cases eq : i=k
    · subst i; exact op.bound
    · exact ih (by omega)

end XYSort.RAM.UF
end

-- Solutions.UnionTransform
section
namespace XYSort.RAM.UF
open MS Forest Finset
variable {N d i n : ℕ} {s z : Data} {f : ℕ → ℕ → ℕ} {cmd : Cmd}
def Fixed (s z : Data) := ∀ j, j<2 ∨ j=9 ∨ 4<j ∧ j≠18 → z.reg j=s.reg j

theorem Fixed.base (h : Fixed s z) (base : Base n s) : Base n z :=
  base_eq (k:=18) base (fun j hj => h j (by omega))

variable (P : Program) (X Y : Fin n → ℝ)
def Acts (s : Data) (N : ℕ) (cmd : Cmd) (f : ℕ → ℕ → ℕ) :=
  ∀ (w : ℕ → Fin (radix P n)) (u : Data), Fixed s u → u.reg 2 < N →
    ∃ t ≤ 4, Exec P X Y w cmd u t (u.write (radix P n) 4 (f (u.reg 2) (u.reg 4)))

theorem ones_acts (s : Data) (N : ℕ) (base : Base n s) :
    Acts P X Y s N ones (fun i _ => i) := by
  intro w u su _
  have eq : u.reg 2+u.reg 9 = u.reg 2 := by rw [su 9 (by decide),base.2.2,add_zero]
  refine ⟨1,by decide,?_⟩
  conv_rhs => rw [← eq]
  exact .prim _

theorem rename_acts (N : ℕ) (base : Base n s) :
    Acts P X Y s N renameMark (fun _ v => if v=s.reg 5 then s.reg 6 else v) := by
  intro w u su _
  have eq : u.reg 6+u.reg 9=s.reg 6 := by
    rw [su 6 (by decide),su 9 (by decide),base.2.2,add_zero]
  have e5 := su 5 (by decide)
  dsimp only
  by_cases h : u.reg 4=s.reg 5
  · rw [if_pos h,←eq]
    exact ⟨3,by decide,.ifTrue (by omega) (.ifTrue (by omega) (.prim _))⟩
  rw [if_neg h]
  have back : u.reg 4 + u.reg 9 = u.reg 4 := by rw [su 9 (by decide),base.2.2,add_zero]
  conv_rhs => rw [←back]
  by_cases lt : u.reg 4 ≤ u.reg 5
  · exact ⟨4,by decide,.ifTrue lt (.ifFalse (by omega) (.prim _))⟩
  · exact ⟨3,by decide,.ifFalse lt (.prim _)⟩

theorem roots_acts (s : Data) (N : ℕ) :
    Acts P X Y s N keepRoot (fun i v => if v=i then 1 else 0) := by
  intro w u _ _
  dsimp only
  by_cases h : u.reg 4=u.reg 2
  · rw [if_pos h]
    exact ⟨3,by decide,.ifTrue (by omega) (.ifTrue (by omega) (.prim _))⟩
  rw [if_neg h]
  by_cases lt : u.reg 4 ≤ u.reg 2
  · exact ⟨4,by decide,.ifTrue lt (.ifFalse (by omega) (.prim _))⟩
  · exact ⟨3,by decide,.ifFalse lt (.prim _)⟩

variable (w : ℕ → Fin (radix P n))
private theorem prepMark_run (hi : i<N) (room : d+N<radix P n) (base : Base n s)
    (r18 : s.reg 18=1+i) (r21 : s.reg 21=d) :
    ∃ z, Exec P X Y w (straight prepMark) s 3 z ∧ z.mem=s.mem ∧ Stable s z 4 ∧
      z.reg 2=i ∧ z.reg 3=d+i ∧ z.reg 4=s.mem (d+i)%radix P n := by
  have sub : (1+i+radix P n-1)%radix P n=i := by
    rw [show 1+i+radix P n-1=i+radix P n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  have addr : d+i < radix P n := by omega
  refine ⟨_,straight_exec P X Y prepMark w s,rfl,?_,?_⟩
  · intro j hj
    simp only [prepMark,calculate,Prim.eval,Data.write,show j≠2 by omega,show j≠3 by omega,
      show j≠4 by omega,if_false]
  simp (config := {decide := true}) only [prepMark,calculate,Prim.eval,Data.write,Op.eval,
    if_true,if_false,r18,base.2.1,r21,sub,Nat.mod_eq_of_lt addr,and_self]

theorem transform_run (act : Acts P X Y s N cmd f)
    (room : d+N+1<radix P n) (base : Base n s) (r21 : s.reg 21=d) (r26 : s.reg 26=N) :
    ∃ t ≤ 11*N+3, ∃ z, Exec P X Y w (transform cmd) s t z ∧
      Fixed s z ∧ Frame s z d N ∧
      ∀ i<N, z.mem (d+i)=f i (s.mem (d+i)%radix P n)%radix P n := by
  let inv (i : ℕ) (u : Data) := Fixed s u ∧ Frame s u d i ∧
    ∀ j < i, u.mem (d+j)=f j (s.mem (d+j)%radix P n)%radix P n
  let v := s.write (radix P n) 18 1
  have init : inv 0 v := by
    refine ⟨?_,fun _ _ => rfl,fun j hj => by omega⟩
    intro j hj; simp only [v,Data.write,if_neg (show j≠18 by omega)]
  have body (i : ℕ) (hi : i<N) (u : Data) (tape : ℕ → Fin (radix P n))
      (cur : u.reg 18=1+i) (last : u.reg 26=1+N-1) (unit : u.reg 1=1) (h : inv i u) :
      ∃ t z, Exec P X Y tape (.seq (straight prepMark) (.seq cmd (.store 3 4))) u t z ∧
        0 ≤ t ∧ t ≤ 8 ∧ z.reg 18=1+i ∧ z.reg 26=1+N-1 ∧ z.reg 1=1 ∧
        inv (i+1) (z.write (radix P n) 18 (1+i+1)) := by
    obtain ⟨su,mu,fu⟩ := h
    obtain ⟨q,eq,mq,sq,q2,q3,q4⟩ := prepMark_run P X Y tape hi (by omega) (su.base base) cur
      ((su 21 (by decide)).trans r21)
    have fixq : Fixed s q := fun j hj => (sq j (by omega)).trans (su j hj)
    obtain ⟨t,ht,et⟩ := act (dropTape tape 3) q fixq (by omega)
    let z := (q.write (radix P n) 4 (f (q.reg 2) (q.reg 4))).store 3 4
    have sz : Stable u z 4 := by
      intro j hj
      simp only [z,Data.store,Data.write,if_neg (show j≠4 by omega)]
      exact sq j hj
    have mem (j : ℕ) : z.mem j =
        if j=d+i then f i (s.mem (d+i)%radix P n)%radix P n else u.mem j := by
      simp [z,Data.store,Data.write,q2,q3,q4,mq,mu _ (Or.inr le_rfl)]
    refine ⟨3+(t+1),z,.seq eq (.seq et (.prim _)),by omega,by omega,
      (sz 18 (by decide)).trans cur,(sz 26 (by decide)).trans last,(sz 1 (by decide)).trans unit,
      ?_,?_,?_⟩
    · intro j hj
      simp only [Data.write,if_neg (show j≠18 by omega)]
      exact (sz j (by omega)).trans (su j hj)
    · intro j hj
      change z.mem j=_
      rw [mem,if_neg (by omega),mu _ (by omega)]
    · intro j hj
      change z.mem (d+j)=_
      by_cases hji : j=i
      · subst j; rw [mem,if_pos rfl]
      · rw [mem,if_neg (by omega),fu j (by omega)]
  obtain ⟨t,z,ez,_,cost,_,_,_,post⟩ :=
    exec_range_bounds (cur:=18) (last:=26) (one:=1) (base:=1) (m:=N) P X Y
      (dropTape w 1) v (.seq (straight prepMark) (.seq cmd (.store 3 4))) inv
      (fun _ => 0) (fun _ => 8) (by decide) (by decide) (by omega) (by omega)
      (Nat.mod_eq_of_lt (by omega)) (by rw [init.1 26 (by decide),r26];omega)
      (init.1 1 (by decide) |>.trans base.2.1) init body
  rw [rangeCost_const] at cost
  exact ⟨1+t,by omega,z,.seq (.prim (.const 18 1)) ez,post⟩

end XYSort.RAM.UF
end

-- Solutions.UnionNames
section
namespace XYSort.RAM.UF
open MS Forest Finset
variable {N d i n b q k m : ℕ} {s z : Data} {V I : Type} [DecidableEq V] [Fintype V]
  {enc : V ≃ Fin N} {e : ℕ → I → ℤ} {S : Forest.State V I}
  {l r : ℕ → V}
def Names (s : Data) (d : ℕ) (enc : V ≃ Fin N) (S : Forest.State V I) :=
  ∀ x : V, s.mem (d+(enc x).val)=(enc (S.name x)).val

def ListOf (s : Data) (q : ℕ) (A : Finset ℕ) :=
  ∀ j, (∃ a < A.card, s.mem (q+a)=j) ↔ j ∈ A

theorem ListOf.move {A : Finset ℕ} (old : ListOf s q A)
    (mem : ∀ i < A.card, z.mem (q+i)=s.mem (q+i)) : ListOf z q A := by
  intro j; rw [←old j]
  exact ⟨fun ⟨a,ha,h⟩ => ⟨a,ha,(mem a ha).symm.trans h⟩,
    fun ⟨a,ha,h⟩ => ⟨a,ha,(mem a ha).trans h⟩⟩

theorem ListOf.extend {A : Finset ℕ} (old : ListOf s q A) (fresh : i ∉ A)
    (mem : ∀ j < A.card, z.mem (q+j)=s.mem (q+j)) (cell : z.mem (q+A.card)=i) :
    ListOf z q (insert i A) := by
  have old' := old.move mem
  intro j
  rw [mem_insert,←old' j,card_insert_of_notMem fresh]
  constructor
  · rintro ⟨a,ha,h⟩
    by_cases he : a=A.card
    · subst a; exact Or.inl (h.symm.trans cell)
    · exact Or.inr ⟨a,by omega,h⟩
  · rintro (rfl | ⟨a,ha,h⟩)
    · exact ⟨A.card,by omega,cell⟩
    · exact ⟨a,by omega,h⟩

omit [Fintype V] in
theorem kept_next (l r : ℕ → V) (e : ℕ → I → ℤ) (i : ℕ) :
    Forest.kept l r e (i+1) = if i ∈ Forest.kept l r e (i+1) then insert i (Forest.kept l r e i) else Forest.kept l r e i := by
  by_cases hi : taken l r e i
  · simp [mem_kept,hi]
    unfold Forest.kept
    unfold taken at hi
    rw [range_add_one,filter_insert,if_pos hi]
  · simp [mem_kept,hi]
    unfold Forest.kept
    unfold taken at hi
    rw [range_add_one,filter_insert,if_neg hi]

def MarksFixed (s z : Data) := ∀ j, j<2 ∨ j=9 ∨ 18<j ∧ j≠28 → z.reg j=s.reg j

variable (P : Program) (X Y : Fin n → ℝ) (w : ℕ → Fin (radix P n))
omit [DecidableEq V] [Fintype V] in
theorem readName_run (names : Names s d enc S) (pairs : Pairs s b enc l r m) (hi : i<m)
    (room : d+N+1<radix P n) (fm : b+2*m<radix P n) (base : Base n s)
    (r21 : s.reg 21=d) (r24 : s.reg 24=b) (r27 : s.reg 27=1+i) :
    ∃ z, Exec P X Y w (straight readName) s 10 z ∧ z.mem=s.mem ∧ Stable s z 7 ∧
      z.reg 5=(enc (S.name (l i))).val ∧ z.reg 6=(enc (S.name (r i))).val ∧ z.reg 7=i := by
  have sub : (1+i+radix P n-1)%radix P n=i := by
    rw [show 1+i+radix P n-1=i+radix P n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  have dbl : i+i<radix P n := by omega
  have left : b+(i+i)<radix P n := by omega
  have right : b+(i+i)+1<radix P n := by omega
  have pair := pairs i hi
  rw [two_mul] at pair
  have lt (x : V) : (enc x).val < radix P n := (enc x).isLt.trans (by omega)
  have ptr (x : V) : d+(enc x).val < radix P n := by have := (enc x).isLt;omega
  refine ⟨_,straight_exec P X Y readName w s,rfl,?_,?_⟩
  · intro j hj
    simp only [readName,calculate,Prim.eval,Data.write,show j≠2 by omega,show j≠3 by omega,
      show j≠4 by omega,show j≠5 by omega,show j≠6 by omega,show j≠7 by omega,if_false]
  simp (config := {decide := true}) only [readName,calculate,Prim.eval,Data.write,Op.eval,
    if_true,if_false,r21,r24,base.2.1,r27,sub,Nat.mod_eq_of_lt dbl,Nat.mod_eq_of_lt left,
    Nat.mod_eq_of_lt right,pair.1,pair.2,Nat.mod_eq_of_lt (lt _),Nat.mod_eq_of_lt (ptr _),
    names (l i),names (r i),and_self]

theorem recordName_run (room : q+N<radix P n) (hk : k<N)
    (base : Base n s) (r7 : s.reg 7=i) (r23 : s.reg 23=q) (r28 : s.reg 28=k) :
    ∃ z, Exec P X Y w (straight recordName) s 3 z ∧ MarksFixed s z ∧
      z.reg 28=k+1 ∧ z.mem (q+k)=i ∧ Frame s z (q+k) 1 := by
  have ptr : q+k < radix P n := by omega
  have plus : k+1 < radix P n := by omega
  refine ⟨_,straight_exec P X Y recordName w s,?_,?_,?_,?_⟩
  · intro j hj
    simp only [recordName,calculate,Prim.eval,Data.write,Data.store,
      show j≠8 by omega,show j≠28 by omega,if_false]
  · simp [recordName,calculate,Prim.eval,Data.write,Data.store,Op.eval,r28,base.2.1,Nat.mod_eq_of_lt plus]
  · simp [recordName,calculate,Prim.eval,Data.write,Data.store,Op.eval,r23,r28,r7,Nat.mod_eq_of_lt ptr]
  · intro j hj
    simp [recordName,calculate,Prim.eval,Data.write,Data.store,Op.eval,r23,r28,Nat.mod_eq_of_lt ptr,
      show j≠q+k by omega]

omit [Fintype V] in
theorem acceptName_run (names : Names s d enc S) {x y : V} (c : I → ℤ)
    (diff : S.name x ≠ S.name y) {A : Finset ℕ} (listed : ListOf s (d+N) A)
    (fresh : i ∉ A) (space : A.card<N) (room : d+2*N+1<radix P n)
    (base : Base n s) (r5 : s.reg 5=(enc (S.name x)).val) (r6 : s.reg 6=(enc (S.name y)).val)
    (r7 : s.reg 7=i) (r21 : s.reg 21=d) (r23 : s.reg 23=d+N)
    (r26 : s.reg 26=N) (r28 : s.reg 28=A.card) :
    ∃ t ≤ 11*N+6, ∃ z, Exec P X Y w acceptName s t z ∧ MarksFixed s z ∧
      z.reg 28=(insert i A).card ∧ Frame s z d (2*N) ∧
      Names z d enc (join S x y c) ∧ ListOf z (d+N) (insert i A) := by
  obtain ⟨t,ht,u,eu,su,mu,apply⟩ := transform_run P X Y w (rename_acts P X Y N base)
    (by omega) base r21 r26
  obtain ⟨z,ez,sz,z28,cell,mz⟩ := recordName_run P X Y (dropTape w t) (by omega)
    space (su.base base) ((su 7 (by decide)).trans r7) ((su 23 (by decide)).trans r23)
    ((su 28 (by decide)).trans r28)
  have lt (x : V) : (enc x).val < radix P n := (enc x).isLt.trans (by omega)
  refine ⟨t+3,by omega,z,.seq eu ez,fun j hj => (sz j hj).trans (su j (by omega)),
    by rw [card_insert_of_notMem fresh,z28],?_,?_,listed.extend fresh ?_ cell⟩
  · intro j hj; exact (mz j (by omega)).trans (mu j (by omega))
  · intro v
    have hv := (enc v).isLt
    rw [mz _ (by omega),apply _ hv,names v,Nat.mod_eq_of_lt (lt _),r5,r6]
    by_cases he : S.name v=S.name x
    · simp [join,diff,he,Nat.mod_eq_of_lt (lt _)]
    · have ne : (enc (S.name v)).val≠(enc (S.name x)).val :=
        fun e => he (enc.injective (Fin.ext e))
      simp [join,diff,he,ne,Nat.mod_eq_of_lt (lt _)]
  · intro j hj; exact (mz _ (by omega)).trans (mu _ (by omega))

end XYSort.RAM.UF
end

-- Solutions.UnionReplay
section
namespace XYSort.RAM.UF
open MS Forest Finset
variable {N d i n b q k m h : ℕ} {s z : Data} {V I : Type} [DecidableEq V] [Fintype V]
  {enc : V ≃ Fin N} {e : ℕ → I → ℤ} {S : Forest.State V I}
  {l r : ℕ → V}
def Replay (s : Data) (d : ℕ) (enc : V ≃ Fin N) (l r : ℕ → V) (e : ℕ → I → ℤ) (i : ℕ) :=
  Names s d enc (Forest.scan l r e i) ∧ ListOf s (d+N) (Forest.kept l r e i) ∧
  s.reg 28=(Forest.kept l r e i).card

omit [Fintype V] in
theorem Replay.move (ok : Replay s d enc l r e i)
    (mem : z.mem=s.mem) (r28 : z.reg 28=s.reg 28) : Replay z d enc l r e i :=
  ⟨fun x => (congrFun mem _).trans (ok.1 x),ok.2.1.move (fun _ _ => congrFun mem _),
    r28.trans ok.2.2⟩

def matchCost (l r : ℕ → V) (e : ℕ → I → ℤ) (m N i : ℕ) :=
  13+(if i ∈ Forest.kept l r e m then 11*N+6 else 0)

theorem count_fit (enc : V ≃ Fin N) (l r : ℕ → V) (e : ℕ → I → ℤ) (i : ℕ) :
    (Forest.kept l r e i).card ≤ N := by
  have h := kept_count l r e i
  rw [Fintype.card_congr enc,Fintype.card_fin] at h
  omega

theorem charge_fit (enc : V ≃ Fin N) (l r : ℕ → V) (e : ℕ → I → ℤ) (m : ℕ) :
    rangeCost (matchCost l r e m N) m ≤ 16*m+(11*N+6)*N := by
  have sub : Forest.kept l r e m ⊆ range m :=
    fun _ h => mem_range.mpr ((mem_kept l r e).mp h).1
  have eq : (range m).filter (· ∈ Forest.kept l r e m)=Forest.kept l r e m := by
    ext j; rw [mem_filter]; exact and_iff_right_of_imp (fun hj => sub hj)
  have lim := Nat.mul_le_mul_left (11*N+6) (count_fit enc l r e m)
  unfold rangeCost matchCost
  rw [sum_add_distrib,←sum_filter,eq,sum_const,sum_const,card_range,smul_eq_mul,smul_eq_mul,
    mul_comm _ (11*N+6)]
  omega

variable (P : Program) (X Y : Fin n → ℝ) (w : ℕ → Fin (radix P n))
theorem tryName_run (ok : Replay s d enc l r e i) (pairs : Pairs s b enc l r m)
    (hi : i<m) (room : d+2*N+1<radix P n) (fm : b+2*m<radix P n) (base : Base n s)
    (r21 : s.reg 21=d) (r23 : s.reg 23=d+N) (r24 : s.reg 24=b)
    (r26 : s.reg 26=N) (r27 : s.reg 27=1+i) :
    ∃ t ≤ matchCost l r e m N i, ∃ z, Exec P X Y w tryName s t z ∧
      MarksFixed s z ∧ Frame s z d (2*N) ∧ Replay z d enc l r e (i+1) := by
  obtain ⟨u,eu,mu,su,u5,u6,u7⟩ := readName_run P X Y w ok.1 pairs hi (by omega) fm base r21 r24 r27
  have ou := ok.move mu (su 28 (by decide))
  have iff : u.reg 5=u.reg 6 ↔
      (Forest.scan l r e i).name (l i)=(Forest.scan l r e i).name (r i) := by
    rw [u5,u6,Fin.val_inj,enc.injective.eq_iff]
  by_cases eq : u.reg 5=u.reg 6
  · refine ⟨12,by unfold matchCost;omega,u,.seq eu (.ifTrue (le_of_eq eq)
      (.ifTrue (le_of_eq eq.symm) .skip)),fun j hj => su j (by omega),fun _ _ => congrFun mu _,?_⟩
    have he := iff.mp eq
    have no : i ∉ Forest.kept l r e (i+1) := fun h => ((mem_kept l r e).mp h).2 he
    unfold Replay
    rw [kept_next,if_neg no,Forest.scan,show join (Forest.scan l r e i) (l i) (r i) (e i)
      =Forest.scan l r e i from if_pos he]
    exact ou
  have ne := mt iff.mpr eq
  have yes : i ∈ Forest.kept l r e (i+1) := (mem_kept l r e).mpr ⟨by omega,ne⟩
  have y' : i ∈ Forest.kept l r e m := (mem_kept l r e).mpr ⟨hi,ne⟩
  have fresh : i ∉ Forest.kept l r e i := fun h => lt_irrefl i ((mem_kept l r e).mp h).1
  have bound := count_fit enc l r e (i+1)
  rw [kept_next,if_pos yes,card_insert_of_notMem fresh] at bound
  let v := dropTape (dropTape w 10) 1
  let v' := if u.reg 5≤u.reg 6 then dropTape v 1 else v
  obtain ⟨t,ht,z,ez,sz,z28,mz,nz,lz⟩ := acceptName_run P X Y v' ou.1 (e i) ne ou.2.1
    fresh bound room (base_eq base su) u5 u6 u7 ((su 21 (by decide)).trans r21)
    ((su 23 (by decide)).trans r23) ((su 26 (by decide)).trans r26) ou.2.2
  have post : MarksFixed s z ∧ Frame s z d (2*N) ∧ Replay z d enc l r e (i+1) := by
    refine ⟨fun j hj => (sz j hj).trans (su j (by omega)),
      fun j hj => (mz j hj).trans (congrFun mu _),?_⟩
    unfold Replay
    rw [kept_next,if_pos yes,Forest.scan]
    exact ⟨nz,lz,z28⟩
  unfold matchCost; rw [if_pos y']
  by_cases he : u.reg 5≤u.reg 6
  · simp only [v',if_pos he] at ez
    exact ⟨10+(1+(1+t+1)),by omega,z,.seq eu (.ifTrue he (.ifFalse (by omega) ez)),post⟩
  · simp only [v',if_neg he] at ez
    exact ⟨10+(1+t+1),by omega,z,.seq eu (.ifFalse he ez),post⟩

def Regs (s z : Data) := ∀ j, j<2 ∨ j=9 ∨ 18<j ∧ j≠28 ∧ j≠27 → z.reg j=s.reg j

theorem Regs.base (h : Regs s z) (base : Base n s) : Base n z :=
  base_eq (k:=28) base (fun j hj => h j (by omega))

set_option maxHeartbeats 750000 in
theorem replay_run (e : ℕ → I → ℤ) (pairs : Pairs s b enc l r m)
    (room : d+2*N+1<radix P n) (fm : b+2*m+1<radix P n)
    (sep : Apart b (2*m) d (2*N)) (base : Base n s)
    (r21 : s.reg 21=d) (r23 : s.reg 23=d+N) (r24 : s.reg 24=b)
    (r25 : s.reg 25=m) (r26 : s.reg 26=N) :
    ∃ t ≤ 16*m+(11*N+17)*N+7, ∃ z, Exec P X Y w replay s t z ∧
      Regs s z ∧ Frame s z d (2*N) ∧ Replay z d enc l r e m := by
  obtain ⟨k,hk,u,eu,su,mu,nu⟩ := transform_run P X Y w (ones_acts P X Y s N base)
    (by omega) base r21 r26
  let inv (i : ℕ) (v : Data) := Regs s v ∧ Frame s v d (2*N) ∧ Replay v d enc l r e i
  let v := (u.write (radix P n) 28 0).write (radix P n) 27 1
  have init : inv 0 v := by
    refine ⟨?_,fun j hj => mu j (by omega),?_,?_,?_⟩
    · intro j hj
      simp only [v,Data.write,show j≠27 by omega,show j≠28 by omega,if_false]
      exact su j (by omega)
    · intro x
      have hx := (enc x).isLt
      exact (nu _ hx).trans (Nat.mod_eq_of_lt (by omega))
    · simp [ListOf,Forest.kept]
    · simp [v,Data.write,Forest.kept]
  have body (i : ℕ) (hi : i<m) (y : Data) (tape : ℕ → Fin (radix P n))
      (idx : y.reg 27=1+i) (last : y.reg 25=1+m-1) (one : y.reg 1=1) (iy : inv i y) :
      ∃ t z, Exec P X Y tape tryName y t z ∧
        0 ≤ t ∧ t ≤ matchCost l r e m N i ∧ z.reg 27=1+i ∧ z.reg 25=1+m-1 ∧ z.reg 1=1 ∧
        inv (i+1) (z.write (radix P n) 27 (1+i+1)) := by
    obtain ⟨sy,my,state⟩ := iy
    have arr : Pairs y b enc l r m := by
      intro j hj
      unfold Apart at sep
      rw [my _ (by omega),my _ (by omega)]; exact pairs j hj
    obtain ⟨t,ht,z,ez,sz,mz,post⟩ := tryName_run P X Y tape state arr hi room (by omega)
      (sy.base base) ((sy 21 (by decide)).trans r21) ((sy 23 (by decide)).trans r23)
      ((sy 24 (by decide)).trans r24) ((sy 26 (by decide)).trans r26) idx
    refine ⟨t,z,ez,by omega,ht,(sz 27 (by decide)).trans idx,(sz 25 (by decide)).trans last,
      (sz 1 (by decide)).trans one,?_,fun j hj => (mz j hj).trans (my j hj),post.move rfl rfl⟩
    intro j hj
    simp only [Data.write,if_neg (show j≠27 by omega)]
    exact (sz j (by omega)).trans (sy j hj)
  obtain ⟨t,z,ez,_,cost,_,_,_,post⟩ :=
    exec_range_bounds (cur:=27) (last:=25) (one:=1) (base:=1) (m:=m) P X Y
      (dropTape (dropTape (dropTape w k) 1) 1) v tryName inv
      (fun _ => 0) (matchCost l r e m N) (by decide) (by decide) (by omega) (by omega)
      (Nat.mod_eq_of_lt (by omega)) (by rw [init.1 25 (by decide),r25];omega)
      (init.1 1 (by decide) |>.trans base.2.1) init body
  have bound := charge_fit enc l r e m
  rw [add_mul] at bound
  exact ⟨k+(1+(1+t)),by rw [add_mul];omega,z,
    .seq eu (.seq (.prim (.const 28 0)) (.seq (.prim (.const 27 1)) ez)),post⟩

end XYSort.RAM.UF
end

-- Solutions.UnionOrder
section
namespace XYSort.RAM.UF
open MS Forest Finset
variable {N i n b k m h t : ℕ} {s z : Data} {V I : Type} [DecidableEq V] [Fintype V]
  {enc : V ≃ Fin N} {e : ℕ → I → ℤ} {l r : ℕ → V} {U : Finset V}
def seen (U : Finset V) (x : V) := if x ∈ U then 1 else (0:ℕ)

structure Ordered (s : Data) (h : ℕ) (enc : V ≃ Fin N) (l r : ℕ → V)
    (e : ℕ → I → ℤ) (m : ℕ) (U : Finset V) : Prop where
  built : Built s h enc (Forest.scan l r e m) e m (s.reg 22) U
  use : ∀ j < s.reg 22, ticket s h j ∈ Forest.kept l r e m
  marks : ∀ x : V, s.mem (h+4*N+(enc x).val)=seen U x

theorem Ordered.move (ok : Ordered s h enc l r e m U) (mem : z.mem=s.mem)
    (reg : z.reg 22=s.reg 22) : Ordered z h enc l r e m U := by
  refine ⟨by rw [reg]; exact ok.built.move (fun _ _ _ => congrFun mem _),?_,
    fun x => (congrFun mem _).trans (ok.marks x)⟩
  intro j hj; unfold ticket; rw [mem]
  exact ok.use j (by omega)

structure Source (s : Data) (h b : ℕ) (enc : V ≃ Fin N) (l r : ℕ → V)
    (e : ℕ → I → ℤ) (m : ℕ) : Prop where
  pairs : Pairs s b enc l r m
  list : ListOf s (h+4*N+N) (Forest.kept l r e m)
  count : s.reg 28=(Forest.kept l r e m).card
  ptr : s.reg 20=h
  mark : s.reg 21=h+4*N
  ids : s.reg 23=h+4*N+N
  src : s.reg 24=b
  size : s.reg 26=N

omit [Fintype V] in
theorem Source.copy (src : Source s h b enc l r e m)
    (sep : Apart b (2*m) h (5*N)) (mem : Frame s z h (5*N))
    (reg : ∀ j, 20≤j → j≠22 → j≠27 → z.reg j=s.reg j) :
    Source z h b enc l r e m := by
  refine ⟨?_,src.list.move (fun j _ => mem _ (by omega)),
    (reg 28 (by decide) (by decide) (by decide)).trans src.count,
    (reg 20 (by decide) (by decide) (by decide)).trans src.ptr,
    (reg 21 (by decide) (by decide) (by decide)).trans src.mark,
    (reg 23 (by decide) (by decide) (by decide)).trans src.ids,
    (reg 24 (by decide) (by decide) (by decide)).trans src.src,
    (reg 26 (by decide) (by decide) (by decide)).trans src.size⟩
  intro j hj
  unfold Apart at sep
  rw [mem _ (by omega),mem _ (by omega)]
  exact src.pairs j hj

def FixOp (s z : Data) := ∀ j, j<2 ∨ j=9 ∨ 8<j ∧ j≠22 → z.reg j=s.reg j

variable (P : Program) (X Y : Fin n → ℝ) (w : ℕ → Fin (radix P n))
theorem readKept_run (src : Source s h b enc l r e m) (ok : Ordered s h enc l r e m U)
    (hi : i<(Forest.kept l r e m).card) (room : h+6*N+1<radix P n) (fm : b+2*m<radix P n)
    (base : Base n s) (r18 : s.reg 18=1+i) :
    let t := s.mem (h+4*N+N+i)
    ∃ z, Exec P X Y w (straight readKept) s 12 z ∧ z.mem=s.mem ∧ Stable s z 7 ∧
      z.reg 3=(enc (l t)).val ∧ z.reg 4=(enc (r t)).val ∧ z.reg 5=seen U (l t) ∧
      z.reg 6=seen U (r t) ∧ z.reg 7=t := by
  let t := s.mem (h+4*N+N+i)
  have ht := (mem_kept l r e).mp ((src.list t).mp ⟨i,hi,rfl⟩)
  have ii := hi.trans_le (count_fit enc l r e m)
  have sub : (1+i+radix P n-1)%radix P n=i := by
    rw [show 1+i+radix P n-1=i+radix P n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  have loc : h+4*N+N+i<radix P n := by omega
  have tv : t<radix P n := by omega
  have dbl : t+t<radix P n := by omega
  have left : b+(t+t)<radix P n := by omega
  have right : b+(t+t)+1<radix P n := by omega
  have pair := src.pairs t ht.1
  rw [two_mul] at pair
  have lt (x : V) : (enc x).val < radix P n := (enc x).isLt.trans (by omega)
  have ptr (x : V) : h+4*N+(enc x).val < radix P n := by have := (enc x).isLt;omega
  have bit (x : V) : seen U x < radix P n := by unfold seen; split <;> omega
  refine ⟨_,straight_exec P X Y readKept w s,rfl,?_,?_⟩
  · intro j hj
    simp only [readKept,calculate,Prim.eval,Data.write,show j≠2 by omega,show j≠3 by omega,
      show j≠4 by omega,show j≠5 by omega,show j≠6 by omega,show j≠7 by omega,if_false]
  unfold t at tv dbl left right pair
  simp (config := {decide := true}) only [readKept,calculate,Prim.eval,Data.write,Op.eval,
    if_true,if_false,src.ids,src.mark,src.src,base.2.1,r18,sub,Nat.mod_eq_of_lt loc,
    Nat.mod_eq_of_lt tv,Nat.mod_eq_of_lt dbl,Nat.mod_eq_of_lt left,Nat.mod_eq_of_lt right,
    pair.1,pair.2,Nat.mod_eq_of_lt (lt _),Nat.mod_eq_of_lt (ptr _),
    ok.marks,Nat.mod_eq_of_lt (bit _),and_self]

def Updated (s z : Data) (h N k x y t b : ℕ) := ∀ j, z.mem j =
  if j=h+4*N+x then 1 else
  if j=addr h k+3 then b else
  if j=addr h k+2 then t else
  if j=addr h k+1 then y else
  if j=addr h k then x else s.mem j

theorem writeOp_run {cx cy cb x y : ℕ} (cc : cx≠8) (cp : cy≠8) (cd : cb≠8)
    (hk : k<N) (hx : x<N) (room : h+6*N+1<radix P n) (base : Base n s)
    (r20 : s.reg 20=h) (r21 : s.reg 21=h+4*N) (r22 : s.reg 22=k)
    (rc : s.reg cx=x) (rp : s.reg cy=y) (rd : s.reg cb=b) (r7 : s.reg 7=t) :
    ∃ z, Exec P X Y w (straight (writeOp cx cy cb)) s 13 z ∧ FixOp s z ∧
      z.reg 22=k+1 ∧ Updated s z h N k x y t b := by
  have c : 4<radix P n := by omega
  have p : 4*k<radix P n := by omega
  have p₀ : h+4*k<radix P n := by omega
  have p₁ : h+4*k+1<radix P n := by omega
  have p₂ : h+4*k+1+1<radix P n := by omega
  have p₃ : h+4*k+1+1+1<radix P n := by omega
  have q : h+4*N+x<radix P n := by omega
  have count : k+1<radix P n := by omega
  refine ⟨_,straight_exec P X Y (writeOp cx cy cb) w s,?_,?_,?_⟩
  · intro j hj
    simp only [writeOp,calculate,Prim.eval,Data.write,Data.store,show j≠8 by omega,
      show j≠22 by omega,if_false]
  · simp [writeOp,calculate,Prim.eval,Data.write,Data.store,Op.eval,r22,base.2.1,Nat.mod_eq_of_lt count]
  intro j
  simp (config := {decide := true}) only [writeOp,calculate,Prim.eval,Data.write,Data.store,Op.eval,
    if_true,if_false,if_neg cc,if_neg cp,if_neg cd,rc,rp,rd,r7,r20,r21,r22,base.2.1,addr,
    Nat.mod_eq_of_lt c,Nat.mod_eq_of_lt p,Nat.mod_eq_of_lt p₀,Nat.mod_eq_of_lt p₁,
    Nat.mod_eq_of_lt p₂,Nat.mod_eq_of_lt p₃,Nat.mod_eq_of_lt q]
  rfl

end XYSort.RAM.UF
end

-- Solutions.UnionDiscover
section
namespace XYSort.RAM.UF
open MS Forest Finset
variable {N i n b k m h t : ℕ} {s z : Data} {V I : Type} [DecidableEq V] [Fintype V]
  {enc : V ≃ Fin N} {e : ℕ → I → ℤ} {l r : ℕ → V} {U : Finset V} {x y : V}
theorem Ordered.space (ok : Ordered s h enc l r e m U) (hx : x ∉ U) : s.reg 22<N := by
  have h := card_le_univ (insert x U)
  rw [Fintype.card_congr enc,Fintype.card_fin,card_insert_of_notMem hx,ok.built.size.1] at h
  omega

theorem Ordered.add (ok : Ordered s h enc l r e m U) (hx : x ∉ U) (hy : y ∈ U)
    (ht : t ∈ Forest.kept l r e m) (bit : b≤1)
    (eq : ∀ i, (Forest.scan l r e m).pot x i-(Forest.scan l r e m).pot y i=signed b (e t i))
    (reg : z.reg 22=s.reg 22+1)
    (up : Updated s z h N (s.reg 22) (enc x).val (enc y).val t b) :
    Frame s z h (5*N) ∧ Ordered z h enc l r e m (insert x U) := by
  have lim := ok.space hx
  have bound := (enc x).isLt
  have mem (j : ℕ) (hj : h ≤ j) (hj' : j<h+4*s.reg 22) : z.mem j=s.mem j := by
    rw [up]; unfold addr; split_ifs <;> omega
  have tk : ticket z h (s.reg 22)=t := by
    unfold ticket;rw [up];unfold addr;split_ifs <;> omega
  have edge : Instruction z h enc (Forest.scan l r e m) e m (s.reg 22) x y b := by
    refine ⟨?_,?_,?_,bit,by rw [tk]; exact ((mem_kept l r e).mp ht).1,by rw [tk];exact eq⟩
    all_goals rw [up]; unfold addr; split_ifs <;> omega
  refine ⟨?_,by rw [reg];exact .add (ok.built.move mem) hx hy edge,?_,?_⟩
  · intro j hj;rw [up];unfold addr;split_ifs <;> omega
  · intro j hj
    by_cases he : j=s.reg 22
    · rw [he,tk]; exact ht
    · have mv : ticket z h j=ticket s h j :=
        mem _ (by unfold addr; omega) (by unfold addr; omega)
      rw [mv]; exact ok.use j (by omega)
  · intro v
    rw [up]
    have hv := (enc v).isLt
    by_cases he : v=x
    · simp [he,seen]
    · have ne : (enc v).val≠(enc x).val := fun eq => he (enc.injective (Fin.ext eq))
      unfold addr
      rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
        if_neg (by omega),ok.marks]
      simp [seen,he]

def Extended (s z : Data) (h : ℕ) (enc : V ≃ Fin N) (l r : ℕ → V)
    (e : ℕ → I → ℤ) (m t : ℕ) (U : Finset V) :=
  FixOp s z ∧ Frame s z h (5*N) ∧ ∃ T, Ordered z h enc l r e m T ∧ U ⊆ T ∧
    (T=U → (l t ∈ U ↔ r t ∈ U))

theorem Ordered.skip (ok : Ordered s h enc l r e m U)
    (iff : l t ∈ U ↔ r t ∈ U) : Extended s s h enc l r e m t U :=
  ⟨fun _ _ => rfl,fun _ _ => rfl,U,ok,Subset.rfl,fun _ => iff⟩

variable (P : Program) (X Y : Fin n → ℝ) (w : ℕ → Fin (radix P n))
set_option maxHeartbeats 550000 in
theorem discover_run (ok : Ordered s h enc l r e m U) (ht : t ∈ Forest.kept l r e m)
    (room : h+6*N+1<radix P n) (base : Base n s)
    (r20 : s.reg 20=h) (r21 : s.reg 21=h+4*N) (r7 : s.reg 7=t)
    (r3 : s.reg 3=(enc (l t)).val) (r4 : s.reg 4=(enc (r t)).val)
    (r5 : s.reg 5=seen U (l t)) (r6 : s.reg 6=seen U (r t)) :
    ∃ c ≤ 16, ∃ z, Exec P X Y w discover s c z ∧ Extended s z h enc l r e m t U := by
  have taken' := (mem_kept l r e).mp ht
  have val := kept_value taken'.1 taken'.2
  unfold seen at r5 r6
  have one := base.2.1
  by_cases hl : l t ∈ U <;> by_cases hr : r t ∈ U
  · rw [if_pos hl] at r5; rw [if_pos hr] at r6
    exact ⟨2,by decide,s,.ifTrue (by omega) (.ifTrue (by omega) .skip),ok.skip (by simp [hl,hr])⟩
  · rw [if_pos hl] at r5; rw [if_neg hr] at r6
    obtain ⟨z,ez,sz,z22,up⟩ := writeOp_run P X Y (dropTape (dropTape w 1) 1)
      (by decide) (by decide) (by decide) (ok.space hr) (enc (r t)).isLt room base
      r20 r21 rfl r4 r3 base.2.2 r7
    have neg (i : I) : (Forest.scan l r e m).pot (r t) i-(Forest.scan l r e m).pot (l t) i =
        signed 0 (e t i) := by rw [signed,if_neg (by decide),←val i,neg_sub]
    obtain ⟨mz,oz⟩ := ok.add hr hl ht (by decide) neg z22 up
    refine ⟨16,by decide,z,.ifTrue (by omega) (.ifFalse (by omega) ez),sz,mz,_,oz,subset_insert _ _,?_⟩
    intro e'; exact (hr (e' ▸ mem_insert_self _ _)).elim
  · rw [if_neg hl] at r5; rw [if_pos hr] at r6
    obtain ⟨z,ez,sz,z22,up⟩ := writeOp_run P X Y (dropTape (dropTape w 1) 1)
      (by decide) (by decide) (by decide) (ok.space hl) (enc (l t)).isLt room base
      r20 r21 rfl r3 r4 base.2.1 r7
    obtain ⟨mz,oz⟩ := ok.add (b:=1) hl hr ht (by decide) val z22 up
    refine ⟨16,by decide,z,.ifFalse (by omega) (.ifTrue (by omega) ez),sz,mz,_,oz,subset_insert _ _,?_⟩
    intro e'; exact (hl (e' ▸ mem_insert_self _ _)).elim
  · rw [if_neg hl] at r5; rw [if_neg hr] at r6
    exact ⟨4,by decide,s,.ifFalse (by omega) (.ifFalse (by omega) .skip),ok.skip (by simp [hl,hr])⟩

theorem advance_run (src : Source s h b enc l r e m) (ok : Ordered s h enc l r e m U)
    (hi : i<(Forest.kept l r e m).card) (room : h+6*N+1<radix P n) (fm : b+2*m<radix P n)
    (base : Base n s) (r18 : s.reg 18=1+i) :
    ∃ c ≤ 28, ∃ z, Exec P X Y w advance s c z ∧
      Extended s z h enc l r e m (s.mem (h+4*N+N+i)) U := by
  obtain ⟨u,eu,mu,su,u3,u4,u5,u6,u7⟩ := readKept_run P X Y w src ok hi room fm base r18
  obtain ⟨t,ht,z,ez,sz,mz,post⟩ := discover_run P X Y (dropTape w 12)
    (ok.move mu (su 22 (by decide))) ((src.list _).mp ⟨i,hi,rfl⟩) room (base_eq base su)
    ((su 20 (by decide)).trans src.ptr) ((su 21 (by decide)).trans src.mark) u7 u3 u4 u5 u6
  exact ⟨12+t,by omega,z,.seq eu ez,fun j hj => (sz j hj).trans (su j (by omega)),
    fun j hj => (mz j hj).trans (congrFun mu _),post⟩

end XYSort.RAM.UF
end

-- Solutions.UnionSweep
section
namespace XYSort.RAM.UF
open MS Forest Finset
variable {N i n b k m h t : ℕ} {s z : Data} {V I : Type} [DecidableEq V] [Fintype V]
  {enc : V ≃ Fin N} {e : ℕ → I → ℤ} {l r : ℕ → V} {U : Finset V}
def SweepFixed (s z : Data) := ∀ j, j<2 ∨ j=9 ∨ 18<j ∧ j≠22 → z.reg j=s.reg j

def PathFixed (s z : Data) := ∀ j, j<2 ∨ j=9 ∨ 18<j ∧ j≠22 ∧ j≠27 → z.reg j=s.reg j

variable (P : Program) (X Y : Fin n → ℝ) (w : ℕ → Fin (radix P n))
set_option maxHeartbeats 700000 in
theorem sweep_run (src : Source s h b enc l r e m) (ok : Ordered s h enc l r e m U)
    (room : h+6*N+1<radix P n) (fm : b+2*m<radix P n)
    (sep : Apart b (2*m) h (5*N)) (base : Base n s) :
    ∃ t ≤ 31*N+3, ∃ z, Exec P X Y w sweep s t z ∧ SweepFixed s z ∧ Frame s z h (5*N) ∧
      ∃ T, Ordered z h enc l r e m T ∧ U ⊆ T ∧ (T=U → U=univ) := by
  let K := (Forest.kept l r e m).card
  let lab (j : ℕ) := s.mem (h+4*N+N+j)
  let inv (i : ℕ) (v : Data) := SweepFixed s v ∧ Frame s v h (5*N) ∧
    ∃ T, Ordered v h enc l r e m T ∧ U ⊆ T ∧
      (T=U → ∀ j < i, (l (lab j) ∈ U ↔ r (lab j) ∈ U))
  let v := s.write (radix P n) 18 1
  have init : inv 0 v := by
    refine ⟨?_,fun _ _ => rfl,U,ok.move rfl rfl,Subset.rfl,fun _ j hj => by omega⟩
    intro j hj; simp only [v,Data.write,if_neg (show j≠18 by omega)]
  have body (i : ℕ) (hi : i<K) (u : Data) (tape : ℕ → Fin (radix P n))
      (idx : u.reg 18=1+i) (last : u.reg 28=1+K-1) (one : u.reg 1=1) (iu : inv i u) :
      ∃ t z, Exec P X Y tape advance u t z ∧
        0 ≤ t ∧ t ≤ 28 ∧ z.reg 18=1+i ∧ z.reg 28=1+K-1 ∧ z.reg 1=1 ∧
        inv (i+1) (z.write (radix P n) 18 (1+i+1)) := by
    obtain ⟨su,mu,T,ou,sub,prev⟩ := iu
    have sou := src.copy sep mu (fun j hj hj' _ => su j (by omega))
    have bu := base_eq (k:=22) base (fun j hj => su j (by omega))
    obtain ⟨t,ht,z,ez,sz,mz,R,oz,more,closed⟩ := advance_run P X Y tape sou ou hi room fm bu idx
    refine ⟨t,z,ez,by omega,ht,(sz 18 (by decide)).trans idx,(sz 28 (by decide)).trans last,
      (sz 1 (by decide)).trans one,?_,fun j hj => (mz j hj).trans (mu j hj),
      R,oz.move rfl rfl,Subset.trans sub more,?_⟩
    · intro j hj
      simp only [Data.write,if_neg (show j≠18 by omega)]
      exact (sz j (by omega)).trans (su j hj)
    · intro eq j hj
      have same : T=U := Subset.antisymm (eq ▸ more) sub
      by_cases he : j=i
      · subst j
        rw [mu _ (by omega),same] at closed
        exact closed eq
      · exact prev same j (by omega)
  have count : K≤N := count_fit enc l r e m
  obtain ⟨t,z,ez,_,cost,_,_,_,sz,mz,T,oz,sub,cl⟩ :=
    exec_range_bounds (cur:=18) (last:=28) (one:=1) (base:=1) (m:=K) P X Y
      (dropTape w 1) v advance inv (fun _ => 0) (fun _ => 28)
      (by decide) (by decide) (by omega) (by omega) (Nat.mod_eq_of_lt (by omega))
      (by rw [init.1 28 (by decide),src.count];unfold K;omega)
      (init.1 1 (by decide) |>.trans base.2.1) init body
  rw [rangeCost_const] at cost
  refine ⟨1+t,by omega,z,.seq (.prim (.const 18 1)) ez,sz,mz,T,oz,sub,?_⟩
  intro eq
  apply reach_roots ok.built.size.2
  intro j hj hj'
  obtain ⟨a,ha,hj⟩ := (src.list j).mpr ((mem_kept l r e).mpr ⟨hj,hj'⟩)
  rw [←hj]
  exact cl eq a ha

set_option maxHeartbeats 750000 in
theorem traverse_run (src : Source s h b enc l r e m) (ok : Ordered s h enc l r e m U)
    (room : h+6*N+1<radix P n) (fm : b+2*m<radix P n)
    (sep : Apart b (2*m) h (5*N)) (base : Base n s) :
    ∃ t ≤ (31*N+6)*N+3, ∃ z, Exec P X Y w traverse s t z ∧
      PathFixed s z ∧ Frame s z h (5*N) ∧ Ordered z h enc l r e m univ := by
  let inv (i : ℕ) (v : Data) := PathFixed s v ∧ Frame s v h (5*N) ∧
    ∃ T, Ordered v h enc l r e m T ∧ i≤T.card
  let v := s.write (radix P n) 27 1
  have init : inv 0 v := by
    refine ⟨?_,fun _ _ => rfl,U,ok.move rfl rfl,Nat.zero_le _⟩
    intro j hj; simp only [v,Data.write,if_neg (show j≠27 by omega)]
  have card : (univ : Finset V).card = N := by rw [card_univ,Fintype.card_congr enc,Fintype.card_fin]
  have body (i : ℕ) (hi : i<N) (u : Data) (tape : ℕ → Fin (radix P n))
      (idx : u.reg 27=1+i) (last : u.reg 26=1+N-1) (one : u.reg 1=1) (iu : inv i u) :
      ∃ t z, Exec P X Y tape sweep u t z ∧
        0 ≤ t ∧ t ≤ 31*N+3 ∧ z.reg 27=1+i ∧ z.reg 26=1+N-1 ∧ z.reg 1=1 ∧
        inv (i+1) (z.write (radix P n) 27 (1+i+1)) := by
    obtain ⟨su,mu,T,ou,size⟩ := iu
    have sou := src.copy sep mu (fun j hj hj' hj'' => su j (by omega))
    have bu := base_eq (k:=27) base (fun j hj => su j (by omega))
    obtain ⟨t,ht,z,ez,sz,mz,R,oz,sub,cl⟩ := sweep_run P X Y tape sou ou room fm sep bu
    refine ⟨t,z,ez,by omega,ht,(sz 27 (by decide)).trans idx,(sz 26 (by decide)).trans last,
      (sz 1 (by decide)).trans one,?_,fun j hj => (mz j hj).trans (mu j hj),
      R,oz.move rfl rfl,?_⟩
    · intro j hj
      simp only [Data.write,if_neg (show j≠27 by omega)]
      exact (sz j (by omega)).trans (su j hj)
    · by_cases eq : R=T
      · rw [eq,cl eq,card]; omega
      · have lt := card_lt_card (show T ⊂ R from ⟨sub,fun g => eq (Subset.antisymm g sub)⟩)
        omega
  obtain ⟨t,z,ez,_,cost,_,_,_,sz,mz,T,oz,lim⟩ :=
    exec_range_bounds (cur:=27) (last:=26) (one:=1) (base:=1) (m:=N) P X Y
      (dropTape w 1) v sweep inv (fun _ => 0) (fun _ => 31*N+3)
      (by decide) (by decide) (by omega) (by omega) (Nat.mod_eq_of_lt (by omega))
      (by rw [init.1 26 (by decide),src.size];omega)
      (init.1 1 (by decide) |>.trans base.2.1) init body
  rw [rangeCost_const,show 31*N+3+3=31*N+6 by omega] at cost
  have full : T=univ := eq_of_subset_of_card_le (subset_univ _) (by rw [card]; exact lim)
  exact ⟨1+t,by omega,z,.seq (.prim (.const 27 1)) ez,sz,mz,full ▸ oz⟩

end XYSort.RAM.UF
end

-- Solutions.UnionBuild
section
namespace XYSort.RAM.UF
open MS Forest Finset
variable {N n b m h : ℕ} {s z : Data} {V I : Type} [DecidableEq V] [Fintype V]
  {enc : V ≃ Fin N} {e : ℕ → I → ℤ} {l r : ℕ → V}
def BuildRegs (s z : Data) := ∀ j, j<2 ∨ j=9 ∨ j=20 ∨ 24≤j ∧ j≤26 ∨ 28<j → z.reg j=s.reg j

variable (P : Program) (X Y : Fin n → ℝ) (w : ℕ → Fin (radix P n))
theorem buildSetup_run (room : h+6*N+1<radix P n) (r20 : s.reg 20=h) (r26 : s.reg 26=N) :
    ∃ z, Exec P X Y w (straight buildSetup) s 4 z ∧ z.mem=s.mem ∧ BuildRegs s z ∧
      z.reg 21=h+4*N ∧ z.reg 23=h+4*N+N := by
  have a : N+N<radix P n := by omega
  have c : N+N+(N+N)<radix P n := by omega
  have d : h+(N+N+(N+N))<radix P n := by omega
  have f : h+(N+N+(N+N))+N<radix P n := by omega
  refine ⟨_,straight_exec P X Y buildSetup w s,rfl,?_,?_⟩
  · intro j hj
    simp only [buildSetup,calculate,Prim.eval,Data.write,show j≠21 by omega,show j≠23 by omega,if_false]
  simp (config := {decide := true}) only [buildSetup,calculate,Prim.eval,Data.write,Op.eval,
    if_true,if_false,r20,r26,Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt c,Nat.mod_eq_of_lt d,Nat.mod_eq_of_lt f]
  omega

theorem roots_run (ok : Replay s (h+4*N) enc l r e m)
    (room : h+6*N+1<radix P n) (base : Base n s) (r21 : s.reg 21=h+4*N)
    (r26 : s.reg 26=N) :
    ∃ t ≤ 11*N+3, ∃ z, Exec P X Y w (transform keepRoot) s t z ∧
      Fixed s z ∧ Frame s z (h+4*N) N ∧
      Ordered (z.write (radix P n) 22 0) h enc l r e m (roots (Forest.scan l r e m)) := by
  obtain ⟨t,ht,z,ez,sz,mz,apply⟩ := transform_run P X Y w (roots_acts P X Y s N)
    (by omega) base r21 r26
  have zero : (z.write (radix P n) 22 0).reg 22=0 := by simp [Data.write]
  refine ⟨t,ht,z,ez,sz,mz,by rw [zero];exact .start,fun i hi => by omega,?_⟩
  intro x
  have lim := (enc ((Forest.scan l r e m).name x)).isLt.trans (by omega : N<radix P n)
  change z.mem _=_
  rw [apply _ (enc x).isLt,ok.1 x,Nat.mod_eq_of_lt lim]
  simp [seen,roots,Fin.val_inj,enc.injective.eq_iff]
  split <;> simp [Nat.mod_eq_of_lt (by omega : 1<radix P n)]

set_option maxHeartbeats 1100000 in
theorem compilePaths_run (e : ℕ → I → ℤ) (pairs : Pairs s b enc l r m)
    (room : h+6*N+1<radix P n) (fm : b+2*m+1<radix P n)
    (sep : Apart b (2*m) h (6*N)) (base : Base n s)
    (r20 : s.reg 20=h) (r24 : s.reg 24=b) (r25 : s.reg 25=m) (r26 : s.reg 26=N) :
    ∃ t ≤ 16*m+42*N*N+34*N+18, ∃ z, Exec P X Y w compilePaths s t z ∧
      BuildRegs s z ∧ Frame s z h (6*N) ∧ z.reg 21=h+4*N ∧ z.reg 23=h+4*N+N ∧
      Ordered z h enc l r e m univ := by
  obtain ⟨u,eu,mu,su,u21,u23⟩ := buildSetup_run P X Y w room r20 r26
  have bu := base_eq (k:=28) base (fun j hj => su j (by omega))
  have pu : Pairs u b enc l r m := by intro i hi; rw [mu];exact pairs i hi
  unfold Apart at sep
  obtain ⟨j,hj,v,ev,sv,mv,rv⟩ := replay_run P X Y (dropTape w 4) e pu (by omega) fm
    (by unfold Apart;omega) bu u21 u23 ((su 24 (by decide)).trans r24)
    ((su 25 (by decide)).trans r25) ((su 26 (by decide)).trans r26)
  let a := dropTape (dropTape w 4) j
  obtain ⟨k,hk,x,ex,sx,mx,ox⟩ := roots_run P X Y a rv room (sv.base bu)
    ((sv 21 (by decide)).trans u21) ((sv 26 (by decide)).trans ((su 26 (by decide)).trans r26))
  let y := x.write (radix P n) 22 0
  have sy (j : ℕ) (hj : j<2 ∨ j=9 ∨ 18<j ∧ j≠22) : y.reg j=v.reg j := by
    simp only [y,Data.write,if_neg (show j≠22 by omega)]
    exact sx j (by omega)
  have yu (j : ℕ) (hj : j<2 ∨ j=9 ∨ 18<j ∧ j≠22 ∧ j≠27 ∧ j≠28) : y.reg j=u.reg j :=
    (sy j (by omega)).trans (sv j (by omega))
  have ys : BuildRegs s y := fun j hj => (yu j (by omega)).trans (su j hj)
  have my : Frame s y h (6*N) := fun i hi =>
    (mx i (by omega)).trans ((mv i (by omega)).trans (congrFun mu _))
  have src : Source y h b enc l r e m := by
    refine ⟨?_,rv.2.1.move (fun i _ => mx _ (by omega)),(sy 28 (by decide)).trans rv.2.2,
      (ys 20 (by decide)).trans r20,(yu 21 (by decide)).trans u21,(yu 23 (by decide)).trans u23,
      (ys 24 (by decide)).trans r24,(ys 26 (by decide)).trans r26⟩
    intro i hi
    rw [my _ (by omega),my _ (by omega)]; exact pairs i hi
  obtain ⟨t,ht,z,ez,sz,mz,oz⟩ := traverse_run P X Y (dropTape (dropTape a k) 1)
    src ox room (by omega) (by unfold Apart;omega) (base_eq (k:=28) base (fun j hj => ys j (by omega)))
  refine ⟨4+(j+(k+(1+t))),?_,z,.seq eu (.seq ev (.seq ex (.seq (.prim (.const 22 0)) ez))),
    fun j hj => (sz j (by omega)).trans (ys j hj),fun i hi => (mz i (by omega)).trans (my i hi),
    (sz 21 (by decide)).trans src.mark,(sz 23 (by decide)).trans src.ids,oz⟩
  nlinarith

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

-- Solutions.MixedFetch
section
namespace XYSort.RAM.Gap.Propose
open Cross MS
variable {n M K : ℕ} {s z : Data} {P Q : Fin M → IndexPair n}
  {tag : Fin M → Fin (matchingCount n)} {D : HeavyData n M K} {T : RoundTape n}
def Room (n R : ℕ) := 30≤n ∧ n≤n^2 ∧ 30*n^2≤n^3 ∧ 30*n^3≤n^4 ∧ 30*n^4≤n^5 ∧ 30*n^5<R

end XYSort.RAM.Gap.Propose
end

-- Solutions.MixedPair
section
namespace XYSort.RAM.Gap.Propose
open Signed Cross MS
variable {n M K : ℕ} {s z : Data} {P Q : Fin M → IndexPair n}
  {tag : Fin M → Fin (matchingCount n)} {D : HeavyData n M K} {T : RoundTape n}
theorem Ready.move {R : ℕ} (h : Ready s tag P Q D T)
    (hr : Room n R) (hm : M≤n^2) (eq : ∀ j < 10*n^5, z.mem j=s.mem j) :
    Ready z tag P Q D T := by
  obtain ⟨a,b,c,d,e,f⟩ := hr
  have hl := sampleLength_le (by omega : 2≤n)
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    have hi := i.isLt
    have p := h.1 i
    dsimp only at p ⊢
    rw [eq _ (by omega),eq (1+2*n^2+s.mem (n^3+i.val)) (by omega),
      eq (1+21*n^2+_) (by omega),eq (1+4*n^2+s.mem (1+2*n^2+_)) (by omega),
      eq (1+4*n^2+_) (by omega)]
    exact p
  · intro i; have := i.isLt; rw [eq _ (by omega)];exact h.2.1 i
  · intro i; have := i.isLt; rw [eq _ (by omega)];exact h.2.2.1 i
  · intro i; have := i.isLt; rw [eq _ (by omega)];exact h.2.2.2 i

end XYSort.RAM.Gap.Propose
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

def lookup (s : Data) (x : Cross.Source n K) := s.mem (Aux.sourcesBase n+Aux.srcIdx x)

def Delivered (n : ℕ) (z : Data) (R : ℕ → Fin q → ℤ) (row : Fin q → ℤ) :=
  Packet n R row (z.reg 11) (z.reg 12) (z.reg 13) (z.reg 14)

def Fetched (s : Data) (n : ℕ) (R : ℕ → Fin q → ℤ) (key : ℕ) (row : Fin q → ℤ) :=
  ∃ k : ℕ, k<4*n^2 ∧ s.mem (2*n^4+4*n^3+key)=k+1 ∧
    ((s.mem (Aux.marks n+k)=0 ∧ s.mem (Aux.sourcesBase n+(2*n+k)) ≤ q ∧
      ∀ j, row j=R (s.mem (Aux.sourcesBase n+(2*n+k))) j) ∨
    (∃ i x y : ℕ, lightR n*k+i<4*n^2 ∧ i<lightR n ∧ x<4*n ∧ y<4*n ∧
      s.mem (Aux.marks n+k)=i+1 ∧ s.mem (Aux.raw n+2*(lightR n*k+i))=x ∧
      s.mem (Aux.raw n+2*(lightR n*k+i)+1)=y ∧
      ∀ j, row j=R (q+1+y) j-R (q+1+x) j))

variable [NeZero (lightR n)] {B : Batches tag P Q (lightR n) K}
section Aux
variable [NeZero K]
noncomputable def auxFinal (B : Batches tag P Q (lightR n) K) :=
  Forest.scan (Auxiliary.lhs B.auxEdges) (Auxiliary.rhs B.auxEdges)
    (Auxiliary.label B.gapUnit Batches.freshVar) (lightR n*K)

end Aux
end XYSort.RAM.Gap.OpMap
end

-- Solutions.UnionLightMap
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
open scoped Classical
variable {n M K q : ℕ} {s z : Data} {tag : Fin M → Fin (matchingCount n)}
  {P Q : Fin M → IndexPair n} {D : HeavyData n M K} {T : RoundTape n}
  {σ : Fin q ≃ ↥(sources D T)} {R : ℕ → Fin q → ℤ}
def WeightRoom (n q B : ℕ) := 30≤n ∧ n^6<B ∧ q≤6*n^2

theorem WeightRoom.limits {B : ℕ} (h : WeightRoom n q B) :
    30≤n ∧ 30*n≤n^2 ∧ 30*n^2≤n^3 ∧ 30*n^3≤n^4 ∧ 30*n^4≤n^5 ∧ 30*n^5<B ∧ q≤6*n^2 := by
  obtain ⟨a,b,c,d,e⟩ := Batch.spaces h.1
  exact ⟨h.1,a,b,c,d,e.trans_lt h.2.1,h.2.2⟩

def flipBit (b : Bool) := if b then 1 else (0:ℕ)

theorem flip_lt (b : Bool) : flipBit b ≤ 1 := by cases b <;> decide

variable (A : Program) (X Y : Fin n → ℝ) (w : ℕ → Fin (radix A n))
theorem active (hn : 0<n) (t : ℕ) (i : Fin M) (he : t/4=i.val)
    (b : Bool) (hb : decide (2≤t%4)=b)
    (light : LightAt tag P Q (lightR n) i)
    (used : Forest.taken (left hn (proposals tag P Q D T)) (right hn (proposals tag P Q D T))
      (fun j => (Cross.step hn (proposals tag P Q D T) j).z) t) :
    (Cross.step hn (proposals tag P Q D T) t).z =
      embedLabel (Signed.label (!b) (if b then Q else P) i) := by
  have ht : Cross.step hn (proposals tag P Q D T) t=proposals tag P Q D T i b := by
    simp [Cross.step,he,i.isLt,hb]
  have diff : left hn (proposals tag P Q D T) t≠right hn (proposals tag P Q D T) t :=
    fun eq => used (congrArg _ eq)
  unfold left right at diff
  rw [ht] at diff ⊢
  cases b
  · by_cases fire : ∃ t, fires P T t i
    · simp [proposals,light,request,fire]
    · by_cases rem : t%2=0 <;> simp [proposals,light,request,fire,loop,opp,rem] at diff
  · by_cases fire : ∃ t, fires Q T t i
    · simp [proposals,light,request,fire]
    · by_cases rem : t%2=0 <;> simp [proposals,light,request,fire,loop,opp,rem] at diff

end XYSort.RAM.Gap.OpMap
end

-- Solutions.UnionHeavyMap
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
open scoped Classical
variable {n M K q : ℕ} {s z : Data} {tag : Fin M → Fin (matchingCount n)}
  {P Q : Fin M → IndexPair n} {D : HeavyData n M K} {T : RoundTape n}
  {σ : Fin q ≃ ↥(sources D T)} {R : ℕ → Fin q → ℤ}
structure Config (n q : ℕ) (s : Data) : Prop where
  tab : s.reg 30=2*n^4+4*n^3
  hint : s.reg 31=3*n^4+8*n^2
  vars : s.reg 32=Aux.sourcesBase n
  marks : s.reg 33=Aux.marks n
  raw : s.reg 34=Aux.raw n
  len : s.reg 36=lightR n
  off : s.reg 37=q+1
  dbl : s.reg 38=2*n
  two : s.reg 39=2
  three : s.reg 46=3

theorem Config.move (cfg : Config n q s) (fixed : Stable s z 20) : Config n q z := by
  obtain ⟨a,b,c,d,e,f,g,h,i,j⟩ := cfg
  constructor <;> rw [fixed _ (by decide)] <;> assumption

variable (A : Program) (X Y : Fin n → ℝ) (w : ℕ → Fin (radix A n))
theorem keyChoice_run (cfg : Config n q s) (room : WeightRoom n q (radix A n))
    (base : Base n s) (hq : matchingCount n ≤ n)
    (i : Fin M) (row : Batch.Row s tag P Q i) (b c : Bool)
    (r8 : s.reg 8=1+Batch.side b c) :
    ∃ t ≤ 14, ∃ z, Exec A X Y w keyChoice s t z ∧ z.mem=s.mem ∧ Stable s z 15 ∧
      z.reg 2=Batch.key tag P Q (i,b,c) := by
  obtain ⟨z,ez,sz,mz,z2,_⟩ := Batch.make_key A X Y (dropTape (dropTape w 1) 1)
    room.1 room.2.1 hq base (i,b,c) row
  cases b <;> cases c
  · exact ⟨12,by decide,z,.ifTrue (by rw [r8,cfg.two];decide)
      (.ifTrue (by rw [r8,base.2.1];decide) ez),mz,sz,z2⟩
  · exact ⟨13,by decide,z,.ifTrue (by rw [r8,cfg.two];decide)
      (.ifFalse (by rw [r8,base.2.1];decide) ez),mz,sz,z2⟩
  · exact ⟨13,by decide,z,.ifFalse (by rw [r8,cfg.two];decide)
      (.ifTrue (by rw [r8,cfg.three];decide) ez),mz,sz,z2⟩
  · exact ⟨14,by decide,z,.ifFalse (by rw [r8,cfg.two];decide)
      (.ifFalse (by rw [r8,cfg.three];decide) ez),mz,sz,z2⟩

variable {k key i x y : ℕ} {b : Bool}
theorem loadKey_run (cfg : Config n q s) (room : WeightRoom n q (radix A n))
    (base : Base n s) (hk : k<4*n^2) (ht : key<4*n^3) (hi : i≤lightR n)
    (r2 : s.reg 2=key) (lookup : s.mem (2*n^4+4*n^3+key)=k+1)
    (mark : s.mem (Aux.marks n+k)=i) :
    ∃ z, Exec A X Y w (straight loadKey) s 5 z ∧ z.mem=s.mem ∧ Stable s z 15 ∧
      z.reg 2=k ∧ z.reg 3=i := by
  obtain ⟨a,c,d,e,f,g,h⟩ := room.limits
  have lim := Aux.light_le a
  have f₁ : 2*n^4+4*n^3+key<radix A n := by omega
  have f₂ : k+1<radix A n := by omega
  have f₃ : Aux.marks n+k<radix A n := by unfold Aux.marks;omega
  have f₄ : i<radix A n := by omega
  have sub : (k+1+radix A n-1)%radix A n=k := by
    rw [show k+1+radix A n-1=k+radix A n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  refine ⟨_,straight_exec A X Y _ w s,rfl,?_,?_⟩
  · intro j hj; simp only [loadKey,calculate,Prim.eval,Data.write,
      show j≠2 by omega,show j≠3 by omega,if_false]
  simp (config:={decide:=true}) only [loadKey,calculate,Prim.eval,Data.write,Op.eval,
    if_true,if_false,r2,cfg.tab,cfg.marks,base.2.1,Nat.mod_eq_of_lt f₁,lookup,
    Nat.mod_eq_of_lt f₂,sub,Nat.mod_eq_of_lt f₃,mark,Nat.mod_eq_of_lt f₄,and_self]

theorem flip_sub (B : ℕ) (big : 1<B) (b : Bool) :
    (1+B-flipBit b)%B=flipBit (!b) := by
  cases b
  · change (1+B-0)%B=1
    rw [Nat.sub_zero,Nat.add_mod_right,Nat.mod_eq_of_lt big]
  · change (1+B-1)%B=0
    rw [show 1+B-1=B by omega,Nat.mod_self]

theorem newKey_run (cfg : Config n q s) (room : WeightRoom n q (radix A n))
    (base : Base n s) (hk : k<4*n^2) (r2 : s.reg 2=k) (r41 : s.reg 47=flipBit b)
    (hk' : s.mem (Aux.sourcesBase n+(2*n+k)) ≤ q) :
    ∃ z, Exec A X Y w (straight newKey) s 6 z ∧ z.mem=s.mem ∧ Stable s z 15 ∧
      z.reg 11=s.mem (Aux.sourcesBase n+(2*n+k)) ∧ z.reg 12=0 ∧
      z.reg 13=flipBit (!b) ∧ z.reg 14=0 := by
  obtain ⟨a,c,d,e,f,g,h⟩ := room.limits
  have f₁ : 2*n+k<radix A n := by omega
  have f₂ : Aux.sourcesBase n+(2*n+k)<radix A n := by unfold Aux.sourcesBase;omega
  have f₃ : s.mem (Aux.sourcesBase n+(2*n+k)) < radix A n := by omega
  refine ⟨_,straight_exec A X Y _ w s,rfl,?_,?_⟩
  · intro j hj; simp only [newKey,calculate,Prim.eval,Data.write,show j≠2 by omega,show j≠11 by omega,
      show j≠12 by omega,show j≠13 by omega,show j≠14 by omega,if_false]
  simp (config:={decide:=true}) only [newKey,calculate,Prim.eval,Data.write,Op.eval,
    if_true,if_false,r2,r41,cfg.vars,cfg.dbl,base.2.1,Nat.mod_eq_of_lt f₁,Nat.mod_eq_of_lt f₂,
    Nat.mod_eq_of_lt f₃,Nat.zero_mod,flip_sub _ (by omega : 1<radix A n),and_self]

theorem pathKey_run (cfg : Config n q s) (room : WeightRoom n q (radix A n))
    (base : Base n s) (hk : lightR n*k+i<4*n^2) (hi : i<lightR n) (hx : x<4*n) (hy : y<4*n)
    (r2 : s.reg 2=k) (r3 : s.reg 3=i+1) (r41 : s.reg 47=flipBit b)
    (left : s.mem (Aux.raw n+2*(lightR n*k+i))=x)
    (right : s.mem (Aux.raw n+2*(lightR n*k+i)+1)=y) :
    ∃ z, Exec A X Y w (straight pathKey) s 12 z ∧ z.mem=s.mem ∧ Stable s z 15 ∧
      z.reg 11=q+1+x ∧ z.reg 12=q+1+y ∧ z.reg 13=flipBit b ∧ z.reg 14=flipBit (!b) := by
  obtain ⟨a,c,d,e,f,g,h⟩ := room.limits
  have sub : (i+1+radix A n-1)%radix A n=i := by
    rw [show i+1+radix A n-1=i+radix A n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  have f₁ : lightR n*k<radix A n := by omega
  have f₂ : lightR n*k+i<radix A n := by omega
  have f₃ : lightR n*k+i+(lightR n*k+i)<radix A n := by omega
  have f₄ : Aux.raw n+(lightR n*k+i+(lightR n*k+i))<radix A n := by unfold Aux.raw;omega
  have f₅ : Aux.raw n+(lightR n*k+i+(lightR n*k+i))+1<radix A n := by unfold Aux.raw;omega
  have f₆ : x<radix A n := by omega
  have f₇ : y<radix A n := by omega
  have f₈ : q+1+x<radix A n := by omega
  have f₉ : q+1+y<radix A n := by omega
  have f₁₀ := (flip_lt b).trans_lt (by omega : 1<radix A n)
  rw [two_mul] at left right
  refine ⟨_,straight_exec A X Y _ w s,rfl,?_,?_⟩
  · intro j hj; simp only [pathKey,calculate,Prim.eval,Data.write,show j≠2 by omega,show j≠3 by omega,
      show j≠11 by omega,show j≠12 by omega,show j≠13 by omega,show j≠14 by omega,if_false]
  simp (config:={decide:=true}) only [pathKey,calculate,Prim.eval,Data.write,Op.eval,
    if_true,if_false,r2,r3,r41,cfg.off,cfg.len,cfg.raw,base.2.1,base.2.2,add_zero,
    Nat.mod_eq_of_lt f₁,Nat.mod_eq_of_lt f₂,Nat.mod_eq_of_lt f₃,Nat.mod_eq_of_lt f₄,
    Nat.mod_eq_of_lt f₅,Nat.mod_eq_of_lt f₆,Nat.mod_eq_of_lt f₇,Nat.mod_eq_of_lt f₈,
    Nat.mod_eq_of_lt f₉,Nat.mod_eq_of_lt f₁₀,sub,left,right,flip_sub _ (by omega : 1<radix A n),and_self]

end XYSort.RAM.Gap.OpMap
end

-- Solutions.UnionDispatch
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
open scoped Classical
variable {n M K q : ℕ} {s z : Data} {tag : Fin M → Fin (matchingCount n)}
  {P Q : Fin M → IndexPair n} {D : HeavyData n M K} {T : RoundTape n}
  {σ : Fin q ≃ ↥(sources D T)} {R : ℕ → Fin q → ℤ}
variable (A : Program) (X Y : Fin n → ℝ) (w : ℕ → Fin (radix A n))
theorem routeKey_run (cfg : Config n q s) (room : WeightRoom n q (radix A n))
    (base : Base n s) {key : ℕ} {f : Fin q → ℤ} (b : Bool) (ht : key<4*n^3)
    (get : Fetched s n R key f) (zero : ∀ j, R 0 j=0)
    (r2 : s.reg 2=key) (r41 : s.reg 47=flipBit b) :
    ∃ t ≤ 19, ∃ z, Exec A X Y w routeKey s t z ∧ z.mem=s.mem ∧ Stable s z 15 ∧
      Delivered n z R (fun j => signed (flipBit (!b)) (f j)) := by
  obtain ⟨k,hk,look,how⟩ := get
  rcases how with ⟨mark,hx,eq⟩|⟨i,x,y,hi,lim,hx,hy,mark,left,right,eq⟩
  · obtain ⟨u,eu,mu,su,u2,u3⟩ := loadKey_run A X Y w cfg room base hk ht (Nat.zero_le _) r2 look mark
    have bu := base_eq base su
    obtain ⟨z,ez,mz,sz,zx,zy,zu,zv⟩ := newKey_run A X Y (dropTape (dropTape w 5) 1)
      (cfg.move (fun j hj => su j (by omega))) room bu hk u2
      ((su 47 (by decide)).trans r41) ((congrFun mu _).trans_le hx)
    refine ⟨12,by decide,z,.seq eu (.ifTrue (by rw [u3,bu.2.2]) ez),mz.trans mu,
      fun j hj => (sz j hj).trans (su j hj),?_⟩
    unfold Delivered
    rw [zx,zy,zu,zv,mu]
    refine ⟨by omega,by omega,flip_lt _,by decide,?_⟩
    intro j
    simp [eq j,zero j,signed]
  · obtain ⟨u,eu,mu,su,u2,u3⟩ := loadKey_run A X Y w cfg room base hk ht lim r2 look mark
    have bu := base_eq base su
    obtain ⟨z,ez,mz,sz,zx,zy,zu,zv⟩ := pathKey_run A X Y (dropTape (dropTape w 5) 1)
      (cfg.move (fun j hj => su j (by omega))) room bu hi lim hx hy u2 u3
      ((su 47 (by decide)).trans r41) ((congrFun mu _).trans left) ((congrFun mu _).trans right)
    refine ⟨19,by decide,z,.seq eu (.ifFalse (by rw [u3,bu.2.2];omega) ez),mz.trans mu,
      fun j hj => (sz j hj).trans (su j hj),?_⟩
    unfold Delivered
    rw [zx,zy,zu,zv]
    refine ⟨by omega,by omega,flip_lt _,flip_lt _,?_⟩
    intro j
    cases b <;> simp [flipBit,signed,eq j] <;> ring

end XYSort.RAM.Gap.OpMap
end

-- Solutions.UnionProduce
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
open scoped Classical
variable {n M K q : ℕ} {s z : Data} {tag : Fin M → Fin (matchingCount n)}
  {P Q : Fin M → IndexPair n} {D : HeavyData n M K} {T : RoundTape n}
  {σ : Fin q ≃ ↥(sources D T)} {R : ℕ → Fin q → ℤ}
def Fixed (s z : Data) := ∀ j, j<2 ∨ j=9 ∨ 20<j ∧ j≠47 → z.reg j=s.reg j

theorem Config.preserve (cfg : Config n q s) (fixed : Fixed s z) : Config n q z := by
  obtain ⟨a,b,c,d,e,f,g,h,i,j⟩ := cfg
  constructor <;> rw [fixed _ (by decide)] <;> assumption

theorem addr_preserve (cfg : Batch.Addr n s) (fixed : Fixed s z) : Batch.Addr n z := by
  obtain ⟨a,b,c,d⟩ := cfg
  constructor <;> rw [fixed _ (by decide)] <;> assumption

theorem Fixed.base (fixed : Fixed s z) (base : Base n s) : Base n z :=
  base_eq (k:=47) base (fun j hj => fixed j (by omega))

variable (A : Program) (X Y : Fin n → ℝ) (w : ℕ → Fin (radix A n))
theorem splitTicket_run (cfg : Config n q s) (room : WeightRoom n q (radix A n))
    (base : Base n s) {t : ℕ} (r41 : s.reg 47=t) (ht : t<4*n^2) :
    ∃ z, Exec A X Y w (straight splitTicket) s 5 z ∧ z.mem=s.mem ∧ Fixed s z ∧
      z.reg 20=1+t/4 ∧ z.reg 47=flipBit (decide (2≤t%4)) := by
  obtain ⟨a,c,d,e,f,g,h⟩ := room.limits
  have f₁ : 4<radix A n := by omega
  have f₂ : t/4<radix A n := by omega
  have f₃ : 1+t/4<radix A n := by omega
  have f₄ : t%4<radix A n := by omega
  have f₅ : t%4/2<radix A n := by omega
  refine ⟨_,straight_exec A X Y _ w s,rfl,?_,?_⟩
  · intro j hj; simp only [splitTicket,calculate,Prim.eval,Data.write,
      show j≠2 by omega,show j≠20 by omega,show j≠47 by omega,if_false]
  simp (config:={decide:=true}) only [splitTicket,calculate,Prim.eval,Data.write,Op.eval,
    if_true,if_false,r41,cfg.two,base.2.1,Nat.mod_eq_of_lt f₁,Nat.mod_eq_of_lt f₂,
    Nat.mod_eq_of_lt f₃,Nat.mod_eq_of_lt f₄,Nat.mod_eq_of_lt f₅,true_and]
  simp only [flipBit,decide_eq_true_eq]
  split <;> omega

theorem hints_run (cfg : Config n q s) (room : WeightRoom n q (radix A n))
    (hm : M≤n^2) (i : Fin M) (row : Batch.Row s tag P Q i)
    (held : Propose.Hints s tag P Q D) :
    ∃ z, Exec A X Y w (straight hints) s 2 z ∧ z.mem=s.mem ∧ Stable s z 8 ∧
      z.reg 8=z.mem (3*n^4+8*n^2+i.val) := by
  obtain ⟨a,c,d,e,f,g,h⟩ := room.limits
  have hi := i.isLt
  have f₁ : 3*n^4+8*n^2+i.val<radix A n := by omega
  have f₂ : s.mem (3*n^4+8*n^2+i.val)<radix A n := by
    have := Batch.side_lt (D.b i) (D.c i)
    rcases held i with ⟨_,eq⟩|⟨_,eq⟩ <;> omega
  refine ⟨_,straight_exec A X Y _ w s,rfl,?_,?_⟩
  · intro j hj; simp only [hints,calculate,Prim.eval,Data.write,show j≠8 by omega,if_false]
  simp [hints,calculate,Prim.eval,Data.write,Op.eval,cfg.hint,row.idx,Nat.mod_eq_of_lt f₁,
    Nat.mod_eq_of_lt f₂]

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

def Save (s z : Data) := ∀ j, j<2 ∨ j=9 ∨ 20<j ∧ j≠47 ∧ j≠45 → z.reg j=s.reg j

theorem Save.base (fixed : Save s z) (base : Base n s) : Base n z :=
  base_eq (k:=47) base (fun j hj => fixed j (by omega))

variable (A : Program) (X Y : Fin n → ℝ) (w : ℕ → Fin (radix A n))
theorem getTicket_run (base : Base n s) (space : h+4*(j+1)<radix A n)
    (ht : ticket s h j<radix A n) (r39 : s.reg 39=2) (r42 : s.reg 48=h)
    (r45 : s.reg 45=1+j) :
    ∃ z, Exec A X Y w (straight getTicket) s 6 z ∧ z.mem=s.mem ∧ Fixed s z ∧
      z.reg 47=ticket s h j := by
  have sub : (1+j+radix A n-1)%radix A n=j := by
    rw [show 1+j+radix A n-1=j+radix A n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  have f₁ : 4<radix A n := by omega
  have f₂ : 4*j<radix A n := by omega
  have f₃ : h+4*j<radix A n := by omega
  have f₄ : h+4*j+2<radix A n := by omega
  unfold ticket addr at ht
  refine ⟨_,straight_exec A X Y _ w s,rfl,?_,?_⟩
  · intro i hi; simp only [getTicket,calculate,Prim.eval,Data.write,show i≠2 by omega,
      show i≠3 by omega,show i≠47 by omega,if_false]
  simp (config:={decide:=true}) only [getTicket,calculate,Prim.eval,Data.write,Op.eval,
    if_true,if_false,r39,r42,r45,base.2.1,sub,ticket,addr,Nat.mod_eq_of_lt f₁,
    Nat.mod_eq_of_lt f₂,Nat.mod_eq_of_lt f₃,Nat.mod_eq_of_lt f₄,Nat.mod_eq_of_lt ht]

theorem storePacket_run (base : Base n s) (space : a+4*(j+1)<radix A n)
    (prev : Packets s n a j R F) (op : Delivered n s R (F j))
    (r44 : s.reg 44=a) (r45 : s.reg 45=1+j) :
    ∃ z, Exec A X Y w (straight storePacket) s 11 z ∧ Stable s z 3 ∧
      Frame s z (addr a j) 4 ∧ Packets z n a (j+1) R F := by
  have sub : (1+j+radix A n-1)%radix A n=j := by
    rw [show 1+j+radix A n-1=j+radix A n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  have f₁ : 4<radix A n := by omega
  have f₂ : 4*j<radix A n := by omega
  have f₃ : a+4*j<radix A n := by omega
  have f₄ : a+4*j+1<radix A n := by omega
  have f₅ : a+4*j+1+1<radix A n := by omega
  have f₆ : a+4*j+1+1+1<radix A n := by omega
  let z := calculate A X Y w s storePacket
  have mem (i : ℕ) : z.mem i=if i=addr a j+3 then s.reg 14 else
      if i=addr a j+2 then s.reg 13 else if i=addr a j+1 then s.reg 12 else
      if i=addr a j then s.reg 11 else s.mem i := by
    simp (config:={decide:=true}) only [z,storePacket,calculate,Prim.eval,Data.write,Data.store,Op.eval,
      if_true,if_false,r44,r45,base.2.1,sub,addr,Nat.mod_eq_of_lt f₁,Nat.mod_eq_of_lt f₂,
      Nat.mod_eq_of_lt f₃,Nat.mod_eq_of_lt f₄,Nat.mod_eq_of_lt f₅,Nat.mod_eq_of_lt f₆]
    rfl
  have frame : Frame s z (addr a j) 4 := by intro i hi;rw [mem];split_ifs <;> omega
  refine ⟨_,straight_exec A X Y _ w s,?_,frame,?_⟩
  · intro i hi; simp only [storePacket,calculate,Prim.eval,Data.write,Data.store,show i≠2 by omega,
      show i≠3 by omega,if_false]
  intro i hi
  by_cases eq : i=j
  · subst i
    change Packet n R _ (z.mem _) (z.mem _) (z.mem _) (z.mem _)
    rw [mem,mem,mem,mem]
    simp only [if_neg (show addr a j≠addr a j+3 by omega),
      if_neg (show addr a j≠addr a j+2 by omega),if_neg (show addr a j≠addr a j+1 by omega),
      if_neg (show addr a j+1≠addr a j+2 by omega),if_neg (show addr a j+1≠addr a j+3 by omega),
      if_neg (show addr a j+2≠addr a j+3 by omega)]
    exact op
  · exact prev.move (z:=z) (fun j hj hj' => frame _ (by unfold addr;omega)) i (by omega)

end XYSort.RAM.Gap.OpMap
end

-- Solutions.UnionLayer
section
namespace XYSort.RAM.UF
open Forest Finset
variable {n N m h k : ℕ} {s : Data} {V I J : Type} [DecidableEq V] [Fintype V]
  {enc : V ≃ Fin N} {S : Forest.State V I} {e : ℕ → I → ℤ} {U : Finset V}
theorem Built.reindex (ok : Built s h enc S e m k U) (f : J → I) :
    Built s h enc ⟨S.name,fun x => S.pot x ∘ f⟩ (fun t => e t ∘ f) m k U := by
  induction ok with
  | start => exact .start
  | add _ hx hy op ih =>
    exact .add ih hx hy ⟨op.child,op.par,op.flag,op.bit,op.bound,fun j => op.equation (f j)⟩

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

-- Solutions.UnionConfig
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
variable {n M K q h m k : ℕ} {s z : Data} {tag : Fin M → Fin (matchingCount n)}
  {P Q : Fin M → IndexPair n} {D : HeavyData n M K} {T : RoundTape n}
  {σ : Fin q ≃ ↥(sources D T)} {R : ℕ → Fin q → ℤ}
variable (A : Program) (X Y : Fin n → ℝ) (w : ℕ → Fin (radix A n))
theorem initVars_run (room : WeightRoom n q (radix A n))
    (base : Base n s) (ptr : Batch.Ptr n s) (src : Batch.Addr n s)
    (r36 : s.reg 36=lightR n) (r49 : s.reg 49=q) :
    ∃ z, Exec A X Y w (straight initVars) s 13 z ∧ z.mem=s.mem ∧ Stable s z 46 ∧
      Config n q z ∧ Batch.Addr n z ∧ z.reg 43=s.reg 43 ∧ z.reg 44=s.reg 44 := by
  obtain ⟨a,c,d,e,f,g,h⟩ := room.limits
  have f₁ : n^2<radix A n := by omega
  have f₂ : n^4<radix A n := by omega
  have f₃ : n^5<radix A n := by omega
  have f₄ : 17<radix A n := by omega
  have f₅ : 16<radix A n := by omega
  have f₆ : 14<radix A n := by omega
  have f₇ : 17*n^5<radix A n := by omega
  have f₈ : 16*n^5<radix A n := by omega
  have f₉ : 14*n^5<radix A n := by omega
  have f₁₀ : q+1<radix A n := by omega
  have f₁₁ : n+n<radix A n := by omega
  have f₁₂ : 2<radix A n := by omega
  have f₁₃ : 3<radix A n := by omega
  refine ⟨_,straight_exec A X Y _ w s,rfl,?_,?_,⟨src.xs,src.tags,src.dest,src.cells⟩,rfl,rfl⟩
  · intro j hj; simp only [initVars,calculate,Prim.eval,Data.write,
      show j≠2 by omega,show j≠3 by omega,show j≠32 by omega,show j≠33 by omega,
      show j≠34 by omega,show j≠37 by omega,show j≠38 by omega,show j≠39 by omega,
      show j≠46 by omega,if_false]
  refine ⟨ptr.rev,ptr.mark,?_,?_,?_,r36,?_,?_,?_,?_⟩
  all_goals simp (config:={decide:=true}) only [initVars,calculate,Prim.eval,Data.write,Op.eval,
    if_true,if_false,base.1,base.2.1,r49,Aux.sourcesBase,Aux.marks,Aux.raw,
    show n*n=n^2 by ring,show n^2*n^2=n^4 by ring,show n^4*n=n^5 by ring,
    Nat.mod_eq_of_lt f₁,Nat.mod_eq_of_lt f₂,Nat.mod_eq_of_lt f₃,
    Nat.mod_eq_of_lt f₄,Nat.mod_eq_of_lt f₅,Nat.mod_eq_of_lt f₆,
    Nat.mod_eq_of_lt f₇,Nat.mod_eq_of_lt f₈,Nat.mod_eq_of_lt f₉,
    Nat.mod_eq_of_lt f₁₀,Nat.mod_eq_of_lt f₁₁,Nat.mod_eq_of_lt f₁₂,Nat.mod_eq_of_lt f₁₃]
  all_goals omega

theorem configure_run (room : WeightRoom n q (radix A n)) (base : Base n s)
    (r36 : s.reg 36=lightR n) (r49 : s.reg 49=q) :
    ∃ z, Exec A X Y w configure s 38 z ∧ z.mem=s.mem ∧ Stable s z 46 ∧
      Config n q z ∧ Batch.Addr n z ∧ z.reg 43=s.reg 43 ∧ z.reg 44=s.reg 44 := by
  obtain ⟨u,eu,su,mu,_,_,ptr,addrs⟩ := Batch.setup_correct A X Y w room.1 room.2.1 base
  obtain ⟨z,ez,mz,sz,cfg,src,z43,z44⟩ := initVars_run A X Y (dropTape w 25)
    room (su.base base) ptr addrs ((su _ (by decide) (by decide)).trans r36)
    ((su _ (by decide) (by decide)).trans r49)
  exact ⟨z,.seq eu ez,mz.trans mu,fun j hj => (sz j hj).trans (su j (by omega) (by omega)),cfg,
    src,z43.trans (su _ (by decide) (by decide)),z44.trans (su _ (by decide) (by decide))⟩

end XYSort.RAM.Gap.OpMap
end

-- Solutions.UnionCompile
section
namespace XYSort.RAM.Gap.OpMap
open Finset Cross Signed MS UF
open scoped Classical
variable {n M K q h m k b : ℕ} {s z : Data} {tag : Fin M → Fin (matchingCount n)}
  {P Q : Fin M → IndexPair n} {D : HeavyData n M K} {T : RoundTape n}
  {σ : Fin q ≃ ↥(sources D T)} {R : ℕ → Fin q → ℤ} {cmd : Cmd}
  {l r : ℕ → Vertex n} {e : ℕ → MixedCoord n M K → ℤ}
variable (A : Program) (X Y : Fin n → ℝ) (w : ℕ → Fin (radix A n))
theorem prepLayer_run (room : WeightRoom n q (radix A n)) (space : h+32*n+1<radix A n)
    (base : Base n s) (r20 : s.reg 20=h) (r21 : s.reg 21=h+4*(4*n)) (r22 : s.reg 22=k)
    (lim : k≤4*n) :
    ∃ z, Exec A X Y w (straight prepLayer) s 7 z ∧
      (∀ j, j<2 ∨ j=9 ∨ j=36 ∨ 48<j → z.reg j=s.reg j) ∧
      Frame s z (sizePtr n h) 1 ∧ z.reg 48=h ∧ z.reg 43=k ∧ z.reg 44=packetBase n h ∧
      z.mem (sizePtr n h)=k := by
  have hn := room.1
  have f₁ : 32<radix A n := by omega
  have f₂ : 32*n<radix A n := by omega
  have f₃ : h+32*n<radix A n := by omega
  have f₄ : h<radix A n := by omega
  have f₅ : k<radix A n := by omega
  have f₆ : h+4*(4*n)<radix A n := by omega
  refine ⟨_,straight_exec A X Y _ w s,?_,?_,?_⟩
  · intro j hj; simp only [prepLayer,calculate,Prim.eval,Data.write,Data.store,
      show j≠2 by omega,show j≠43 by omega,show j≠44 by omega,show j≠48 by omega,if_false]
  · intro j hj
    simp [prepLayer,calculate,Prim.eval,Data.write,Data.store,Op.eval,
      base.1,r20,Nat.mod_eq_of_lt f₁,Nat.mod_eq_of_lt f₂,
      Nat.mod_eq_of_lt f₃,show j≠h+32*n from (by unfold sizePtr at hj;omega)]
  simp (config:={decide:=true}) only [prepLayer,calculate,Prim.eval,Data.write,Data.store,Op.eval,
    if_true,if_false,base.1,base.2.2,add_zero,r20,r21,r22,sizePtr,packetBase,
    Nat.mod_eq_of_lt f₁,Nat.mod_eq_of_lt f₂,Nat.mod_eq_of_lt f₃,Nat.mod_eq_of_lt f₄,
    Nat.mod_eq_of_lt f₅,Nat.mod_eq_of_lt f₆,true_and,and_true]
  omega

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

-- Solutions.PivotPair
section
namespace XYSort.RAM.PJ
open XYSort.Signed MS Pivot.Project Matrix Finset
variable {n M q p a : ℕ} [Fact p.Prime] {Φ : Input n → Fin q → ℤ}
  {P Q : Fin M → IndexPair n}
variable (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n)) (s : Data)
theorem diff_zero {x y N : ℕ} (hx : x<N) (hy : y<N) :
    (x+N-y)%N=0 ↔ x=y := by
  by_cases h : x<y
  · rw [Nat.mod_eq_of_lt (by omega)]; omega
  rw [show x+N-y=x-y+N by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  omega

end XYSort.RAM.PJ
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

end XYSort.RAM.Cut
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

-- Solutions.BinState
section
namespace XYSort.RAM.Bins
open MS GapQueries
variable {M n m : ℕ} {e : Fin m → Fin M} {δ : Fin M → ℝ}
    {P : Program} {s z : Data} {U V : Fin M → Cell n}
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

end XYSort.RAM.Bins
end

-- Solutions.PivotTime
section
namespace XYSort.RAM.PCols
open Finset BlockDraw
open scoped Classical
variable {n M k : ℕ}
namespace Model
variable (D : Model n M k)
theorem off_eq : D.total=∑ i : Fin D.F.ℓ with D.live (D.id i), D.draws i := by
  simp [total,off]

theorem bound (b : Bounds n D.F) : D.total≤n^2 := by
  rw [D.off_eq]
  exact (sum_le_sum_of_subset (filter_subset _ _)).trans (b.fits.trans (Nat.sub_le _ _))

end Model
end XYSort.RAM.PCols
end

-- Solutions.BinBuild
section
namespace XYSort.RAM.Bins
open MS
variable {M n m : ℕ} {e : Fin m → Fin M} {P : Program} {s z : Data} {U V : Fin M → Cell n}
    {tag : Fin M → Fin (matchingCount n)}
theorem ListAt.move (list : ListAt s n e) (sp : Space P n M m)
    (mem : ∀ j, 217*n^5≤j → j<219*n^5 → z.mem j=s.mem j) : ListAt z n e := by
  obtain ⟨_,_,_,_,_,_,_⟩ := sp
  refine ⟨list.sorted,?_,?_,?_⟩
  · intro i;rw [mem _ (by omega) (by omega),list.times]
  · intro i;rw [mem _ (by omega) (by omega),list.inverse]
  · intro t ht;rw [mem _ (by omega) (by omega),list.absent _ ht]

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

-- Solutions.ColNames
section
namespace XYSort.RAM.Cut.Columns
open MS Finset Blocks Events
open scoped Classical
variable {M n R : ℕ} {F J : Finset (Fin M)} {δ : Fin M → ℝ} {s : Data}
    (L : Bins.Layout (Bins.enumTimes F) δ)
    (rep : ∀ b, ℕ → Fin (L.sizes b) → Fin (L.sizes b))
variable (sub : J⊆F)
theorem pidx_time (j : J) : Bins.enumTimes F (pidx sub j)=j.val :=
  (indexed sub j).choose_spec

theorem slot_val {r : ℕ} (h : r<digitRounds) : (slot r).val=r+1 :=
  Nat.mod_eq_of_lt (by unfold digitRounds at h;omega)

end XYSort.RAM.Cut.Columns
end

-- Solutions.ColOrder
section
namespace XYSort.RAM.Cut.Columns
open MS Finset Blocks Events
open scoped Classical
variable {M n : ℕ} {F J : Finset (Fin M)} {δ : Fin M → ℝ} {s : Data}
    {L : Bins.Layout (Bins.enumTimes F) δ}
    {rep : ∀ b, ℕ → Fin (L.sizes b) → Fin (L.sizes b)}
    {α : Fin M → Fin M → ℚ} {w : J → ℕ} {r : ℕ}
local notation "B" => (Bins.plan L α w rep r)
local notation "C" => (Plan.cuts B (Hpar n))
local notation "E" => (event L rep J C)
local notation "Cols" => (allCols L rep J C)
theorem Numbered.pivot {sub : J⊆F} {e : Order (Bins.plan L α w rep r) n} (h : Numbered n s L sub e) (b : ℕ) (j : J)
    (x : (B).cols (Hpar n) digitRounds b) (hx : x.val=Sum.inl j) :
    s.mem (pivotAddress n (pidx sub j).val)=(e b x).val+1 := by
  have a := h b x
  have eq : name L sub x.val=(pidx sub j,0) := congrArg (name L sub) hx
  rw [eq] at a
  exact a

theorem Numbered.representative {sub : J⊆F} {e : Order (Bins.plan L α w rep r) n} (h : Numbered n s L sub e) (b : ℕ) (i : Fin L.N)
    (j : Fin (L.sizes i)) (t : ℕ) (ht : t<digitRounds)
    (x : (B).cols (Hpar n) digitRounds b) (hx : x.val=(B).repCol i t j) :
    s.mem (repAddress n (L.rank i j).val t)=(e b x).val+1 := by
  have a := h b x
  have eq : name L sub x.val=(L.rank i j,slot t) := congrArg (name L sub) hx
  rw [eq] at a
  change s.mem (30*n^5+(Bins.record n (L.rank i j).val+((slot t).val+1)))=_ at a
  rw [slot_val ht,show t+1+1=2+t by omega] at a
  exact a

end XYSort.RAM.Cut.Columns
end

-- Solutions.ColFamily
section
namespace XYSort.RAM.Cut.Columns
open Finset Blocks Signed Filter
variable {n M k : ℕ} {P Q : Fin M → IndexPair n} {good : Finset (Fin M)} {G : Finset (Fin M)}
theorem ofPlan {I : Type} (n : ℕ) (A : Plan M I) (c : Fin M → I → ℤ)
    (R : RowPartition (A.kept n (Hpar n) good) (A.block (Hpar n)) k) :
    (family n A c R).OfPlan A n (Hpar n) digitRounds good c := ⟨_,R,rfl⟩

end XYSort.RAM.Cut.Columns
end

-- Solutions.PColData
section
namespace XYSort.RAM.PCols
open MS BlockDraw Finset Cut
variable {n M k R : ℕ} {D : Model n M k} {s z : Data}
structure Space (D : Model n M k) (R : ℕ) : Prop where
  hn : 5000≤n
  rows : M≤n^2
  pivots : k≤n^2
  small : 5000*n^2≤n^4
  high : 100*n^4≤n^5
  rad : 500*n^5<R
  bounds : Bounds n D.F
  ids : ∀ i, D.id i<n^2
  bin : ∀ j, D.bin j<n^2
  block : ∀ j, D.block j<n^2
  rank : ∀ j, D.rank j<n^2
  column : ∀ j, D.column j+1<R

end XYSort.RAM.PCols
end

-- Solutions.PColCount
section
namespace XYSort.RAM.PCols
open Blocks Finset BlockDraw
open scoped Classical
variable {M k n q : ℕ} {G : Type} [Fintype G] {A : Plan M G}
  {g : Fin M → Fin q → ℤ} {good : Finset (Fin M)} {time : G → Fin M} {c : Fin M → G → ℤ}
theorem same_end {a b : ℕ} {C : Finset ℕ} (ha : a<A.N) (hb : b<A.N) :
    blockNo C a=blockNo C b ↔ blockOf A.N C a=blockOf A.N C b := by
  rcases le_total a b with h|h
  · exact blockNo_iff_blockOf h hb
  · exact (eq_comm.trans (blockNo_iff_blockOf h ha)).trans eq_comm

end XYSort.RAM.PCols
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
theorem batch_move (room : Propose.Room n (radix U n)) (hm : M≤n^2) (hq : matchingCount n≤n)
    (batch : Batch.Out s B) (size : z.reg 35=s.reg 35) (mem : ∀ j<10*n^5, z.mem j=s.mem j) :
    Batch.Out z B := by
  obtain ⟨hn,small,mid,big,_,_⟩ := room
  have high : 30*n^4 ≤ n^5 := by rw [pow_succ' n 4];exact Nat.mul_le_mul_right _ hn
  have k := (Nat.le_mul_of_pos_right K (show 0<lightR n from Nat.succ_pos _)).trans batch.work
  have skip (j : Fin K) : Batch.label B j < 4*n^3 := Batch.key_lt tag P Q hq _
  have lr : lightR n≤4*n := by
    have a := (lightR_range (n:=n) (by omega)).2.2
    exact le_trans (by rw [sq];exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) a
  refine ⟨size.trans batch.size,batch.work,?_,?_,?_,?_,?_,batch.number,batch.orderLog,?_⟩
  · intro j;rw [mem _ (by omega),batch.keys]
  · intro j;rw [mem _ (by omega),batch.times]
  · intro j i
    have le := Nat.mul_le_mul_right (n^2) (skip j).le
    rw [show 4*n^3*n^2=4*n^5 by ring] at le
    rw [mem _ (by omega),batch.occs]
  · intro j;have := skip j;rw [mem _ (by omega),batch.lookup]
  · intro i;rw [mem _ (by omega)];exact batch.mark _
  · intro i;rw [mem _ (by omega)];exact batch.latest _

end XYSort.RAM.Request
end

-- Solutions.SourceFront
section
namespace XYSort.RAM.Gap.Aux
open MS Signed Cross Finset
open scoped Classical
set_option exponentiation.threshold 1100
variable {n K M : ℕ} {s z : Data} {D : HeavyData n M K} {T : RoundTape n}
    {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
    {B : Batches tag P Q (lightR n) K} {hp : 0<n}
    {U : Program} {v : Words U n (Request.spare n)}
theorem forest_move {R : ℕ} (hr : Room n R) (hm : M≤n^2)
    (main : Request.ForestAt s tag P Q T D hp)
    (mem : ∀ j, j<raw n → z.mem j=s.mem j) :
    Request.ForestAt z tag P Q T D hp := by
  obtain ⟨a,b,c,d,f,g⟩ := hr
  obtain ⟨ok,pairs,tree,accepted,sys⟩ := main
  unfold raw at mem
  refine ⟨ok,?_,tree.move ?_,?_,sys⟩
  · intro i hi;rw [mem _ (by omega),mem _ (by omega)];exact pairs i hi
  · intro i hi l;exact mem _ (by omega)
  · intro i;rw [mem _ (by omega)]; exact accepted i

end XYSort.RAM.Gap.Aux
end

-- Solutions.OperatorSetup
section
namespace XYSort.RAM.Gap.OpMap
open MS Signed Cross Finset
open scoped Classical
set_option exponentiation.threshold 1100
variable {n K M q : ℕ} {s z : Data} {D : HeavyData n M K} {T : RoundTape n}
    {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
    {B : Batches tag P Q (lightR n) K} {hp : 0<n}
    {A : Program} {v : Words A n (Request.spare n)}
def Retain (n M K : ℕ) (s : Data) := Base n s ∧ s.reg 29=lightR n*K ∧
  s.reg 31=lightR n ∧ s.reg 32=sampleLength n ∧ s.reg 33=scales n ∧ s.reg 34=M ∧ s.reg 35=K

structure CacheRoom (n M K q R : ℕ) : Prop where
  big : 256≤n
  radix : n^6<R
  tags : matchingCount n≤n
  rows : M≤n^2
  work : lightR n*K≤4*n^2
  batches : K≤4*n^2
  var : q≤6*n^2

variable {R : ℕ}
theorem CacheRoom.limit (ok : CacheRoom n M K q R) :
    256≤n ∧ 30*n≤n^2 ∧ 30*n^2≤n^3 ∧ 30*n^3≤n^4 ∧ 30*n^4≤n^5 ∧ 256*n^5<R ∧
    M≤n^2 ∧ lightR n*K≤4*n^2 ∧ K≤4*n^2 ∧ q≤6*n^2 ∧ lightR n≤n ∧
    sampleLength n ≤ n^2 ∧ scales n ≤ n^2 := by
  have hn := ok.big
  obtain ⟨a,b,c,d,_⟩ := Batch.spaces (by omega : 30≤n)
  have h := sampleLength_le (by omega : 2≤n)
  exact ⟨hn,a,b,c,d,lt_of_le_of_lt (by rw [show n^6=n*n^5 by ring];exact Nat.mul_le_mul_right _ hn) ok.radix,
    ok.rows,ok.work,ok.batches,ok.var,Aux.light_le (by omega),h,
    le_trans (Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n:=sampleLength n)).le) h⟩

theorem CacheRoom.wt (ok : CacheRoom n M K q R) : WeightRoom n q R :=
  ⟨by have := ok.big;omega, ok.radix, ok.var⟩

end XYSort.RAM.Gap.OpMap
end

-- Solutions.OperatorFront
section
namespace XYSort.RAM.Gap.OpMap
open MS Signed Cross Finset
open scoped Classical
set_option exponentiation.threshold 1100
variable {n K M q : ℕ} {s z : Data} {D : HeavyData n M K} {T : RoundTape n}
    {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
    {B : Batches tag P Q (lightR n) K} {hp : 0<n}
    {A : Program} {v : Words A n (Request.spare n)}
theorem prep_move {A : Program} (room : CacheRoom n M K q (radix A n))
    (prep : Aux.Prepared s B D T hp) (reg : Retain n M K z)
    (low : ∀ i, i<20*n^5 → z.mem i=s.mem i) : Aux.Prepared z B D T hp := by
  obtain ⟨a,b,c,d,f,g,h,i,j,k,l,m,o⟩ := room.limit
  obtain ⟨base,r29,r31,r32,r33,r34,r35⟩ := reg
  have sp : Propose.Room n (radix A n) := ⟨by omega,by omega,c,d,f,by omega⟩
  have sp' : Aux.Room n (radix A n) := ⟨by omega,b,c,d,f,by omega⟩
  have mm (i) (hi : i<10*n^5) := low i (by omega)
  refine ⟨base,r34,
    Request.batch_move sp h room.tags prep.out (r35.trans prep.built.2.1.symm) mm,
    prep.ready.move sp h mm,
    Aux.forest_move sp' h prep.main (fun _ hi => low _ (by unfold Aux.raw at hi;omega)),
    ⟨r31,r35,?_⟩,⟨?_,?_⟩⟩
  · intro inst
    have ok := prep.built.2.2
    refine ⟨⟨?_,?_,UF.AtTime.move ok.stage.tree ?_⟩,?_,r29⟩
    · intro x hx;rw [low _ (by unfold Aux.raw;omega),low _ (by unfold Aux.raw;omega)]
      exact ok.stage.input _ hx
    · intro x hx;rw [low _ (by unfold Aux.filtered;omega),low _ (by unfold Aux.filtered;omega)]
      exact ok.stage.pairs _ hx
    · intro x hx hx';exact low _ (by unfold Aux.forest at hx';omega)
    · intro x hx;exact (low _ (by unfold Aux.marks;omega)).trans (ok.mark _ hx)
  · rw [low _ (by unfold Aux.sourcesBase;omega)]; exact prep.sources.size
  · intro x
    have := Aux.src_lt x
    rw [low _ (by unfold Aux.sourcesBase;omega)]; exact prep.sources.index x

end XYSort.RAM.Gap.OpMap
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

end XYSort.RAM.Bins
end

-- Solutions.ColSample
section
namespace XYSort.RAM.Cut.Columns
open MS Blocks Finset Filter
variable {M n k : ℕ} {G : Type} {good : Finset (Fin M)}
    {P Q : Fin M → IndexPair n} {A : Plan M G} {c : Fin M → G → ℤ}
    {R : RowPartition (A.kept n (Hpar n) good) (A.block (Hpar n)) k}
    {e : Order A n} {s : Data}
set_option exponentiation.threshold 1100
theorem physical_count [Fintype G] (small : A.P.card≤2*n) (gaps : Fintype.card G≤12*n) :
    (∑ i, (physical n A c R e).q i)≤30002*n := by
  have le := (ofPlan n A c R).count
  exact le.trans (show A.P.card + 2500*Fintype.card G ≤ 30002*n by omega)

end XYSort.RAM.Cut.Columns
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

-- Solutions.GramPin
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
theorem boosts_run (P : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix P n)) (s : Data)
    (sp : Space P n) (hn : 2^1000≤n) (base : Base n s) :
    ∃ z, Exec P X Y tape boosts s (Bins.prepTime n) z ∧
      (∀ j, j<2 ∨ j=9 ∨ 25≤j ∧ j≠168 ∧ j≠177 → z.reg j=s.reg j) ∧
      z.mem=s.mem ∧ z.reg 177=Hpar n ∧ z.reg 168=ell n := by
  have h := hpar_le sp.hn
  have small := sp.small
  have mid := sp.mid
  have big := sp.big
  have fit := sp.rad
  have log := (ell_space sp.hn).2
  obtain ⟨a,ea,ka,ma,ha⟩ := root_run P X Y tape s sp hn base
  let b := a.write (radix P n) 177 (a.reg 6+a.reg 9)
  have ba := ka.base base
  have bb : Base n b := ba
  have hb : b.reg 177=Hpar n := by
    change (a.reg 6+a.reg 9)%radix P n=_
    rw [ha,ba.2.2,add_zero,Nat.mod_eq_of_lt (by omega)]
  let τ := dropTape (dropTape tape (rootTime n)) 1
  obtain ⟨c,ec,kc,mc,hc⟩ := den_run P X Y τ b sp bb ha
  obtain ⟨d,ed,kd,md,_,_,hd⟩ := log_run P X Y (dropTape τ (denTime n)) c sp (kc.base bb) hc
  have k := kc.trans kd
  let z := d.write (radix P n) 168 (d.reg 5+d.reg 9)
  refine ⟨z,.seq ea (.seq (.prim (.bin 177 .add 6 9)) (.seq ec (.seq ed
    (.prim (.bin 168 .add 5 9))))),?_,md.trans (mc.trans ma),(k _ (by decide)).trans hb,?_⟩
  · intro j hj
    have bk : b.reg j=s.reg j := by
      simp only [b,Data.write,show j≠177 by omega,if_false]
      exact ka _ (by omega)
    simp only [z,Data.write,show j≠168 by omega,if_false]
    exact (k _ (by omega)).trans bk
  · change (d.reg 5+d.reg 9)%radix P n=_
    rw [hd,(k.base bb).2.2,add_zero,Nat.mod_eq_of_lt (by omega)]

variable {l k g : ℕ}
structure Pins (s : Data) (n M g l q k W : ℕ) : Prop where
  base : Base n s
  rows : s.reg 34=M
  gaps : s.reg 35=g
  count : s.reg 38=l
  dim : s.reg 81=q
  wide : s.reg 140=W
  rank : s.reg 141=k

structure Stash (s : Data) (n M g l q k W : ℕ) : Prop where
  base : Base n s
  rows : s.reg 160=M
  gaps : s.reg 161=g
  count : s.reg 162=l
  dim : s.reg 163=q
  wide : s.reg 140=W
  rank : s.reg 141=k
  root : s.reg 177=Hpar n
  log : s.reg 168=ell n
  ratio : s.reg 191=PCols.ratioHeight n q

theorem Stash.move (h : Stash s n M g l q k W) (st : Stable s z 87) :
    Stash z n M g l q k W := by
  cases h
  constructor
  · exact UF.base_eq (by assumption) st
  all_goals rw [st _ (by decide)];assumption

theorem push_run (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n))
    (ph : Phase S H n U) (hm : M≤n^2) (hg : g≤n^2) (hl : l≤n^2) (hq : q≤2*n)
    (p : Pins s n M g l q k W) (r55 : s.reg 55=q) :
    ∃ z, Exec U X Y tape (.seq boosts (straight pushDims)) s (Bins.prepTime n+8) z ∧
      z.mem=s.mem ∧ z.reg 35=g ∧ z.reg 38=l ∧ z.reg 55=q ∧ z.reg 172=s.reg 172 ∧ Stash z n M g l q k W := by
  obtain ⟨a,ea,ka,ma,a177,a168⟩ := boosts_run U X Y tape s ph.sp.req ph.hn p.base
  have hn := ph.big
  obtain ⟨p1,p2,p3,p4,p5,p6,p7,p8,p9,p10⟩ := cap_powers hn
  have cap := ph.cap
  have v0 : M<radix U n := by omega
  have v1 : g<radix U n := by omega
  have v2 : l<radix U n := by omega
  have v3 : q<radix U n := by omega
  have v4 : 200<radix U n := by omega
  have v5 : q+1<radix U n := by omega
  have v6 : 200*(q+1)<radix U n := by omega
  have v7 : 200*(q+1)*ell n<radix U n := by
    have le := Nat.mul_le_mul (show 200*(q+1)≤1000*n by omega) (ell_space (by omega : 32≤n)).2
    rw [show 1000*n*(4*n)=4000*n^2 by ring] at le
    omega
  have b : Base n a := ⟨(ka _ (by decide)).trans p.base.1,
    (ka _ (by decide)).trans p.base.2.1,(ka _ (by decide)).trans p.base.2.2⟩
  have m := (ka _ (by decide)).trans p.rows
  have f := (ka _ (by decide)).trans p.gaps
  have t := (ka _ (by decide)).trans p.count
  have d := (ka _ (by decide)).trans p.dim
  refine ⟨_,.seq ea (straight_exec U X Y pushDims _ a),ma,f,t,
    (ka _ (by decide)).trans r55,ka 172 (by decide),b,?_,?_,?_,?_,(ka _ (by decide)).trans p.wide,
    (ka _ (by decide)).trans p.rank,a177,a168,?_⟩
  all_goals simp (config:={decide:=true}) only [pushDims,calculate,Prim.eval,Data.write,Op.eval,
    if_true,if_false,b.2.1,b.2.2,add_zero,m,f,t,d,a168,PCols.ratioHeight,
    Nat.mod_eq_of_lt v0,Nat.mod_eq_of_lt v1,Nat.mod_eq_of_lt v2,Nat.mod_eq_of_lt v3,Nat.mod_eq_of_lt v4,Nat.mod_eq_of_lt v5,Nat.mod_eq_of_lt v6,Nat.mod_eq_of_lt v7]

theorem pop_run (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n))
    (cap : n^6<radix U n) (hn : 5000≤n) (hm : M≤n^2) (hg : g≤n^2) (hl : l≤n^2) (hq : q≤2*n)
    (p : Stash s n M g l q k W) :
    ∃ z, Exec U X Y tape (straight popDims) s 4 z ∧ z.mem=s.mem ∧ z.reg 172=s.reg 172 ∧ Pins z n M g l q k W ∧
      z.reg 177=Hpar n ∧ z.reg 168=ell n ∧ z.reg 191=PCols.ratioHeight n q := by
  obtain ⟨p1,p2,p3,p4,p5,_⟩ := cap_powers hn
  have v0 : M<radix U n := by omega
  have v1 : g<radix U n := by omega
  have v2 : l<radix U n := by omega
  have v3 : q<radix U n := by omega
  refine ⟨_,straight_exec U X Y popDims tape s,rfl,rfl,⟨p.base,?_,?_,?_,?_,p.wide,p.rank⟩,p.root,p.log,p.ratio⟩
  all_goals simp (config:={decide:=true}) only [popDims,calculate,Prim.eval,Data.write,Op.eval,
    if_true,if_false,p.base.2.2,add_zero,p.rows,p.gaps,p.count,p.dim,
    Nat.mod_eq_of_lt v0,Nat.mod_eq_of_lt v1,Nat.mod_eq_of_lt v2,Nat.mod_eq_of_lt v3]

end
end XYSort.RAM.Request
end

-- Solutions.PColLocation
section
namespace XYSort.RAM.PCols
open Finset BlockDraw Cut Cut.Columns Blocks
open scoped Classical
variable {M n q k r : ℕ} {F J good : Finset (Fin M)} {δ : Fin M → ℝ} {s : Data}
    {g : Fin M → Fin q → ℤ}
section
variable {G : Type} [Fintype G] {A : Plan M G} {time : G → Fin M} {c : Fin M → G → ℤ}
  {R : RowPartition (A.kept n (Hpar n) good) (A.block (Hpar n)) k}
  {e : Order A n} {y : (physical n A c R e).Tape n} {rank : A.P → ℕ}
local notation "D" => (model n A c R e y rank)
local notation "V" => Valid A n (Hpar n) (digitDepth n) digitRounds good time g c
end
variable {L : Bins.Layout (Bins.enumTimes F) δ}
    {rep : ∀ b, ℕ → Fin (L.sizes b) → Fin (L.sizes b)}
    {α : Fin M → Fin M → ℚ} {w : J → ℕ} {sub : J⊆F}
local notation "A" => (Bins.plan L α w rep r)
theorem site_of {e : Order A n} (hm : M≤n^2) (piv : PJ.Output s n J)
    (built : Bins.Built n s L) (tab : Tables n s A good) (nums : Numbered n s L sub e) :
    Site n s A e (fun j => (pidx sub j).val) := by
  have fm : F.card≤M := by simpa using card_le_univ F
  refine ⟨piv,L.size.trans (fm.trans hm),fun j => (pidx sub j).isLt.trans_le (fm.trans hm),
    built.boundary.2.1,tab.ids,?_,fun j => built.boundary.2.2 _,?_⟩
  · intro j
    have h := built.list.inverse (pidx sub j)
    erw [pidx_time sub] at h
    exact h
  · intro j
    exact nums.pivot _ j (pkey n A j) rfl

end XYSort.RAM.PCols
end

-- Solutions.GramParts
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
theorem SurveyFrame.pivots (f : SurveyFrame n s z) (hn : 5000≤n) (hm : M≤n^2)
    (out : PJ.Output s n J) : PJ.Output z n J := by
  obtain ⟨p1,p2,p3,p4,_⟩ := cap_powers hn
  have size : J.card≤M := by simpa using card_le_univ J
  constructor
  · intro i; exact (f _ (by unfold PJ.flags;omega)).trans (out.flag i)
  · exact (f _ (by unfold PJ.flags;omega)).trans out.count
  · intro i; exact (f _ (by unfold PJ.listBase;omega)).trans (out.list i)

end
end XYSort.RAM.Request
end

-- Solutions.RecoveredPlan
section
namespace XYSort.RAM.Request
open Finset Filter Signed Cross Gap Gap.OpMap Blocks Pivot.Project MS Cut.Columns
open scoped Classical
variable {n K M q : ℕ} {s z : Data} {D : HeavyData n M K} {T : RoundTape n}
    {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
    {B : Batches tag P Q (lightR n) K} {hp : 0<n}
    {U : Program} {v : Words U n (spare n)}
    {J G good : Finset (Fin M)} {α : Fin M → Fin M → ℚ}
theorem Recovered.extended (recov : Recovered U s B D T hp G J α)
    (hn : 16≤n) (hs : sourceLimit n≤2*n) :
    System P Q D T (goodRows tag P Q D T hp) (G ∪ J) (transforms tag P Q D T hp) := by
  have h := recov.selection
  have bound := h.system.inputCount
  have sys := h.system.transfer recov.gaps.1 (recov.gaps.2.1.trans (by omega)) hn hs
  exact sys.addPivots recov.gaps.2.1 (h.basis.size.trans (by omega)) hn hs

end XYSort.RAM.Request
end

-- Solutions.GramSample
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
theorem Sampled.matrix (h : Sampled S H s z tag P Q D T hp G J α L rowsPart e y)
    (old : Recovered U s B D T hp G J α) :
    Valid A₀ n (Hpar n) (digitDepth n) digitRounds F₀ Subtype.val
      (matrixRows tag P Q D T hp) C₀ :=
  {h.input with basis := old.selection.order}

theorem Sampled.site (h : Sampled S H s z tag P Q D T hp G J α L rowsPart e y)
    (old : Recovered U s B D T hp G J α) (hn : 5000≤n) (hm : M≤n^2) :
    PCols.Site n z A₀ e (fun j => (Cut.Columns.pidx (show J⊆G∪J from subset_union_right) j).val) :=
  PCols.site_of hm (h.survey.frame.pivots hn hm old.pivots) h.survey.built h.survey.tab h.survey.nums

end
end XYSort.RAM.Request
end

-- Solutions.PColFit
section
namespace XYSort.RAM.PCols
open Finset BlockDraw Cut Cut.Columns Blocks
open scoped Classical
variable {M n q k r : ℕ} {F J good : Finset (Fin M)} {δ : Fin M → ℝ} {s : Data}
    {g : Fin M → Fin q → ℤ}
section
variable {G : Type} [Fintype G] {A : Plan M G} {time : G → Fin M} {c : Fin M → G → ℤ}
  {R : RowPartition (A.kept n (Hpar n) good) (A.block (Hpar n)) k}
  {e : Order A n} {y : (physical n A c R e).Tape n} {rank : A.P → ℕ}
local notation "D" => (model n A c R e y rank)
local notation "V" => Valid A n (Hpar n) (digitDepth n) digitRounds good time g c
theorem Site.space_of_cols {T : ℕ} (h : Site n s A e rank) (v : V) (large : 50000≤n) (hm : M≤n^2)
    (rad : 500*n^5<T) (sp : Bounds n (physical n A c R e))
    (hp : A.P.card≤2*n) (hg : Fintype.card G ≤12*n) : Space D T := by
  have hn : 5000≤n := by omega
  have jm : A.P.card≤M := by simpa using card_le_univ A.P
  have le := h.size
  have small : 5000*n^2≤n^4 := by
    rw [show n^4=n^2*n^2 by ring]
    exact Nat.mul_le_mul_right _ (by nlinarith)
  have high : 100*n^4≤n^5 := by
    rw [pow_succ' n 4]
    exact Nat.mul_le_mul_right _ (by omega)
  have pb (j : Fin A.P.card) : (D).bin j<n^2 :=
    (v.rowBin _ (v.basis.subset (A.P.orderEmbOfFin_mem rfl j))).trans_le le
  refine ⟨hn,hm,jm.trans hm,small,high,rad,sp,?_,pb,fun j => lt_of_le_of_lt (number_bound (A.cuts (Hpar n)) ((D).bin j)) (pb j),
    fun j => h.num _,?_⟩
  · intro i
    let j : Fin (R.m i) := ⟨0,R.pos i⟩
    change R.id i<n^2
    rw [←R.label i j]
    exact lt_of_le_of_lt (number_bound (A.cuts (Hpar n)) (A.bin (R.row i j))) ((v.rowBin _ (mem_sdiff.mp (R.mem i j)).1).trans_le le)
  · intro j

    let u := A.P.orderIsoOfFin rfl j
    let b := A.block (Hpar n) u
    have bd := A.total_cols (Hpar n) digitRounds (fun _ : Unit => b) (fun _ _ _ => Subsingleton.elim _ _)
    simp only [Fintype.sum_unique] at bd
    have le : 50000*n≤n^2 := by rw [sq];exact Nat.mul_le_mul_right _ large
    have mid : n^2≤n^5 := Nat.pow_le_pow_right (by omega) (by decide)
    have co : (e b (pkey n A u)).val < (A.cols (Hpar n) digitRounds b).card := Fin.isLt _
    change (e b (pkey n A u)).val+1<T
    have final := co.trans_le bd
    unfold digitRounds at final ⊢
    omega

end
end XYSort.RAM.PCols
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

-- Solutions.PColBuild
section
namespace XYSort.RAM.PCols
open MS FP Fast PJ.GP Gap.OpMap Signed Finset
variable {n K k q x m M : ℕ} {S : Scheme} {s z : Data} {D : Model n M k}
theorem Ready.move {R : ℕ} (h : Ready s D) (sp : Space D R)
    (mem : ∀ i, 260*n^5≤ i → i<266*n^5 → z.mem i=s.mem i) : Ready z D := by
  have := sp.high; have := sp.small;have := sp.pivots;have := sp.bounds.num
  have := D.bound sp.bounds
  exact ⟨⟨fun i hi => (mem _ (by unfold mark;omega) (by unfold mark;omega)).trans (h.marked.1 i hi),
    fun j => ⟨(mem _ (by unfold col;omega) (by unfold col;omega)).trans (h.marked.2 j).1,
      (mem _ (by unfold block;omega) (by unfold block;omega)).trans (h.marked.2 j).2⟩⟩,
    fun i => (mem _ (by unfold dir;omega) (by unfold dir;omega)).trans (h.offsets i),
    fun t => (mem _ (by unfold listAddr;omega) (by unfold listAddr;omega)).trans (h.times t)⟩

end XYSort.RAM.PCols
end

-- Solutions.PColFrozen
section
namespace XYSort.RAM.PCols
open MS FP Fast PJ.GP Gap.OpMap Signed Finset Filter Cross FP.GB
open Cut Cut.Columns Blocks
variable {n K k q x m M W T : ℕ} {S : Scheme} {s z : Data} {D : Model n M k}
theorem power_limit (hn : 5000≤n) (hk : k≤n^2) (hw : 0<k → W≤n) :
    k*W≤n^5 ∧ (0<k → k*W+W≤n^5) ∧ 5000*n^5≤n^6 := by
  have ⟨a,b,c,e,f,_⟩ := cap_powers hn
  have l (pos : 0<k) : k*W+W≤n^5 := by
    have u := (Nat.mul_le_mul hk (hw pos)).trans_eq (show n^2*n=n^3 by ring)
    have := hw pos;omega
  refine ⟨?_,l,f⟩
  by_cases pos : 0<k
  · exact (Nat.le_add_right _ _).trans (l pos)
  · simp [show k=0 by omega]

theorem Frozen.move (h : Frozen s D q W) (sp : Space D T) (hw : 0<k → W≤n)
    (mem : ∀ i, 260*n^5≤ i → i<312*n^5 → z.mem i=s.mem i) : Frozen z D q W := by
  obtain ⟨d,N,math,data⟩ := h
  have hn := sp.hn
  obtain ⟨u,v,r⟩ := power_limit hn sp.pivots hw
  refine ⟨d,N,math,⟨data.ready.move sp (fun i lo hi => mem _ lo (by omega)),?_,?_⟩⟩
  · intro pos j hj
    have := v pos
    exact (mem _ (by omega) (by omega)).trans (data.den pos j hj)
  · apply rect_move _ _ data.numbers
    intro i lo hi
    have lim : D.total*k*W≤n^5 := by
      by_cases pos : 0<k
      · have le := Nat.mul_le_mul (Nat.mul_le_mul (D.bound sp.bounds) sp.pivots) (hw pos)
        exact le.trans_eq (by ring)
      simp [show k=0 by omega]
    exact mem _ (by omega) (by omega)

section
end
end XYSort.RAM.PCols
end

-- Solutions.GramPivot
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
local notation "a₀" => (arena S H n q₀ J.card)
theorem Supported.large (h : Supported S H n U) : 50000≤n :=
  (by decide : 50000≤2^1000).trans h.hn

theorem Supported.rad (h : Supported S H n U) : 500*n^5<radix U n := by
  have hn := h.toPhase.big
  obtain ⟨a,b,c,d,f,_⟩ := cap_powers hn
  exact lt_of_le_of_lt (by omega) h.sp.rad

end
end XYSort.RAM.Request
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

-- Solutions.DualSlots
section
namespace XYSort.RAM.Gap.Dual
open Finset Cross Signed MS UF OpMap
open scoped Classical
variable {n M K q h m k g : ℕ} {s z : Data} {tag : Fin M → Fin (matchingCount n)}
  {P Q : Fin M → IndexPair n} {D : HeavyData n M K} {T : RoundTape n}
  {σ : Fin q ≃ ↥(sources D T)} {e : Fin g → Fin M} {R : ℕ → Fin (q+g) → ℤ}
  {B : Batches tag P Q (lightR n) K} {hp : 0<n}
def num (q r : ℕ) := r+q*(r/r)

theorem num_zero (q : ℕ) : num q 0=0 := by simp [num]

theorem num_succ (q r : ℕ) : num q (1+r)=q+r+1 := by
  rw [num,Nat.div_self (by omega),mul_one];omega

def gapNo (s : Data) (n q : ℕ) (t : Fin M) := num q (s.mem (217*n^5+t.val))

structure Joint (s : Data) (σ : Fin q ≃ ↥(sources D T)) (e : Fin g → Fin M)
    (R : ℕ → Fin (q+g) → ℤ) : Prop where
  zero : ∀ j, R 0 j=0
  lim : ∀ x : Cross.Source n K, lookup s x ≤ q
  basis : ∀ x : Cross.Source n K, ∀ j, R (lookup s x) j=if slot σ e j=.inl x then 1 else 0
  ranks : ∀ t : Fin M, s.mem (217*n^5+t.val) ≤ g
  gaps : ∀ t : Fin M, ∀ j, R (gapNo s n q t) j=if slot σ e j=.inr t then 1 else 0

theorem joint (A : Vertex n → Fin ((sources D T).card+g) → ℤ)
    {σ : Fin (sources D T).card ≃ ↥(sources D T)} (map : Aux.SourceMap s D T σ)
    (sorted : Bins.ListAt s n e) : Joint s σ e (bank _ A) := by
  have gap (t : Fin M) : s.mem (217*n^5+t.val) ≤ g ∧
      ∀ j, bank _ A (gapNo s n (sources D T).card t) j=if slot σ e j=.inr t then 1 else 0 := by
    by_cases ht : t ∈ Bins.listed e
    · obtain ⟨i,_,rfl⟩ := mem_image.mp ht
      rw [sorted.inverse]
      refine ⟨by have := i.isLt;omega,?_⟩
      intro j
      rw [gapNo,sorted.inverse,num_succ]
      change bank _ A ((Fin.natAdd (sources D T).card i).val+1) j=_
      rw [bank_one]
      refine Fin.addCases (m:=(sources D T).card) (n:=g) ?_ ?_ j
      · intro x
        have h : Fin.castAdd g x ≠ Fin.natAdd (sources D T).card i := by
          intro eq
          have := congrArg Fin.val eq
          simp only [Fin.coe_castAdd,Fin.val_natAdd] at this
          omega
        simp [slot_left,h]
      · intro x
        simp [slot_right,sorted.sorted.injective.eq_iff]
    · rw [sorted.absent t ht]
      refine ⟨Nat.zero_le _,?_⟩
      intro j
      rw [gapNo,sorted.absent t ht,num_zero,bank_zero]
      refine Fin.addCases (m:=(sources D T).card) (n:=g) ?_ ?_ j
      · intro x;simp [slot_left]
      · intro x
        have ne : e x≠t := fun eq => ht (eq ▸ mem_image_of_mem _ (mem_univ _))
        simp [slot_right,ne]
  refine ⟨bank_zero A,fun x => ?_,?_,fun t => (gap t).1,fun t => (gap t).2⟩
  · rw [lookup,map.index];split
    next => exact Fin.isLt _
    next => exact Nat.zero_le _
  intro x j
  rw [lookup,map.index];split
  next hx =>
    let y := σ.symm ⟨x,hx⟩
    change bank _ A ((Fin.castAdd g y).val+1) j=_
    rw [bank_one]
    refine Fin.addCases (m:=(sources D T).card) (n:=g) ?_ ?_ j
    · intro i
      have eq : i=y ↔ (σ i).val=x := by
        unfold y;rw [Equiv.eq_symm_apply];exact Subtype.ext_iff
      simp [slot_left,eq]
    · intro i
      have ne : Fin.natAdd (sources D T).card i≠Fin.castAdd g y := by
        intro h
        have := congrArg Fin.val h
        simp only [Fin.coe_castAdd,Fin.val_natAdd] at this
        omega
      simp [slot_right,ne]
  next hx =>
    rw [bank_zero]
    refine Fin.addCases (m:=(sources D T).card) (n:=g) ?_ ?_ j
    · intro i;simp [slot_left,show (σ i).val≠x from fun h => hx (h ▸ (σ i).property)]
    · intro i;simp [slot_right]

def Same (n : ℕ) (s z : Data) := ∀ i, i<20*n^5 ∨ 217*n^5≤ i ∧ i<218*n^5 → z.mem i=s.mem i

theorem Same.trans {u : Data} (a : Same n s u) (b : Same n u z) : Same n s z :=
  fun i hi => (b i hi).trans (a i hi)

theorem Same.of_mem (eq : z.mem=s.mem) : Same n s z := fun i _ => congrFun eq _

theorem Joint.move (j : Joint s σ e R) (hn : 30≤n) (hk : K≤4*n^2) (hm : M≤n^2)
    (same : Same n s z) : Joint z σ e R := by
  obtain ⟨a,b,c,d,_⟩ := Batch.spaces hn
  have eq (x : Cross.Source n K) : lookup z x=lookup s x := by
    unfold lookup
    apply same
    unfold Aux.sourcesBase
    rcases x with ⟨b,i⟩|i
    · have := i.isLt;cases b <;> simp [Aux.srcIdx] <;> omega
    · have := i.isLt;simp [Aux.srcIdx];omega
  refine ⟨j.zero,fun x => ?_,fun x i => ?_,fun t => ?_,fun t i => ?_⟩
  · rw [eq];exact j.lim x
  · rw [eq];exact j.basis x i
  · have := t.isLt;rw [same _ (by omega)];exact j.ranks t
  · have := t.isLt;rw [gapNo,same _ (by omega)];exact j.gaps t i

end XYSort.RAM.Gap.Dual
end

-- Solutions.DualInfo
section
namespace XYSort.RAM.Gap.Dual
open Finset Cross Signed MS UF OpMap
open scoped Classical
variable {n M K q h m k g : ℕ} {s z : Data} {tag : Fin M → Fin (matchingCount n)}
  {P Q : Fin M → IndexPair n} {D : HeavyData n M K} {T : RoundTape n}
  {σ : Fin q ≃ ↥(sources D T)} {e : Fin g → Fin M} {R : ℕ → Fin (q+g) → ℤ}
  {B : Batches tag P Q (lightR n) K} {hp : 0<n}
def unit (σ : Fin q ≃ ↥(sources D T)) (e : Fin g → Fin M) (i : Fin M) :=
  fun j => if slot σ e j=.inr i then (1:ℤ) else 0

def addend (σ : Fin q ≃ ↥(sources D T)) (e : Fin g → Fin M) (i : Option (Fin M)) :=
  match i with
  | none => (0 : Fin (q+g) → ℤ)
  | some t => unit σ e t

def Consult (s : Data) (n key : ℕ) (i : Option (Fin M)) :=
  ∃ k < 4*n^2, s.mem (2*n^4+4*n^3+key)=k+1 ∧
    ((s.mem (Aux.marks n+k)=0 ∧ i=none) ∨
      ∃ (w : Fin (lightR n)) (j : Fin M), s.mem (Aux.marks n+k)=w.val+1 ∧
        s.mem (3*n^4+k)=key ∧ s.mem (4*n^4+key*n^2+w.val)=j.val ∧ i=some j)

def Traced (s : Data) (σ : Fin q ≃ ↥(sources D T)) (e : Fin g → Fin M)
    (R : ℕ → Fin (q+g) → ℤ) (key : ℕ) (row : MixedCoord n M K → ℤ) :=
  ∃ (i : Option (Fin M)) (f : Fin (q+g) → ℤ), Consult s n key i ∧
    Fetched s n R key f ∧ ∀ j, row (slot σ e j)=f j+addend σ e i j

def Routed (s : Data) (tag : Fin M → Fin (matchingCount n)) (P Q : Fin M → IndexPair n)
    (σ : Fin q ≃ ↥(sources D T)) (e : Fin g → Fin M) (R : ℕ → Fin (q+g) → ℤ) :=
  Joint s σ e R ∧ Links s tag P Q ∧ Propose.Hints s tag P Q D ∧
    ∀ i, ¬LightAt tag P Q (lightR n) i →
      Traced s σ e R (Batch.key tag P Q (i,D.b i,D.c i)) (D.e i)

variable [NeZero (lightR n)]
section Aux
variable [NeZero K]
noncomputable def auxMap (B : Batches tag P Q (lightR n) K) (σ : Fin q ≃ ↥(sources D T))
    (e : Fin g → Fin M) (x : Vertex n) := (auxFinal B).pot x ∘ slot σ e

theorem expression (k : Fin K) (σ : Fin q ≃ ↥(sources D T)) (e : Fin g → Fin M)
    (bad : ¬ FreshBatch (Auxiliary.relation B.auxEdges k.val) (B.auxEdges k.val)) (j : Fin (q+g)) :
    let i := Auxiliary.first B.auxEdges bad
    B.expr k (slot σ e j) = (auxMap B σ e (B.auxEdges k.val i).2 j -
      auxMap B σ e (B.auxEdges k.val i).1 j) + unit σ e (B.occ k i) j := by
  let i := Auxiliary.first B.auxEdges bad
  let E := B.auxEdges
  let g' := Auxiliary.label B.gapUnit Batches.freshVar
  have old := (Aux.conn_iff E k.val (E k.val i).1 (E k.val i).2).mpr
    (Auxiliary.first_spec E bad)
  have same := (Forest.connected_iff (Auxiliary.lhs E) (Auxiliary.rhs E) g' _).mp old
  have eq := (Forest.persist (Auxiliary.lhs E) (Auxiliary.rhs E) g'
    (Nat.mul_le_mul_left (lightR n) k.isLt.le) same).2 (slot σ e j)
  dsimp only
  rw [Batches.expr,Auxiliary.expression,dif_neg bad]
  change B.gapUnit k.val i (slot σ e j) - _ = _
  rw [Pi.sub_apply,←eq]
  have gap : B.gapUnit k.val i (slot σ e j)=unit σ e (B.occ k i) j := by
    simp [Batches.gapUnit,Batches.unit,unit,Batches.batch_val]
  rw [gap]
  change _ - (auxMap B σ e (E k.val i).1 j - auxMap B σ e (E k.val i).2 j)=_
  dsimp only [E,i];ring

theorem trace (out : Batch.Out s B) (raw : Aux.Raw s B.auxEdges K)
    (mark : ∀ k < K, s.mem (Aux.marks n+k)=Aux.witness B.auxEdges k)
    (input : Joint s σ e R) (vals : ∀ x j, R ((q+g)+1+(Propose.enc n x).val) j=auxMap B σ e x j)
    (hm : M≤n^2) (k : Fin K) : Traced s σ e R (Batch.label B k) (B.expr k) := by
  have limit : lightR n*K≤4*n^2 := by rw [mul_comm];have := out.work;omega
  have nk : K≤lightR n*K := Nat.le_mul_of_pos_left K (NeZero.pos _)
  have tok := k.isLt
  by_cases hf : FreshBatch (Auxiliary.relation B.auxEdges k.val) (B.auxEdges k.val)
  · have m := (mark _ k.isLt).trans ((Aux.witness_zero B.auxEdges _).mpr hf)
    refine ⟨none,R (lookup s (.inr k)),⟨k.val,by omega,out.lookup k,.inl ⟨m,rfl⟩⟩,
      ⟨k.val,by omega,out.lookup k,.inl ⟨m,(input.lim (.inr k)).trans (by omega),fun _ => rfl⟩⟩,?_⟩
    intro j
    rw [input.basis,Batches.expr,Auxiliary.expression,dif_pos hf]
    simp [addend,Batches.freshVar,Batches.batch_val,Batches.unit]
  · let i := Auxiliary.first B.auxEdges hf
    let x := (B.auxEdges k.val i).1
    let y := (B.auxEdges k.val i).2
    have lim : lightR n*k.val+i.val<lightR n*K := by
      have v := Nat.mul_le_mul_left (lightR n) k.isLt
      rw [Nat.mul_succ] at v
      have := i.isLt
      omega
    have value := raw (lightR n*k.val+i.val) lim
    rw [(Aux.raw_at B.auxEdges k.val i).1,(Aux.raw_at B.auxEdges k.val i).2] at value
    have m : s.mem (Aux.marks n+k.val)=i.val+1 := by
      rw [mark _ k.isLt,Aux.witness,dif_neg hf]
    refine ⟨some (B.occ k i),fun j => auxMap B σ e y j - auxMap B σ e x j,
      ⟨k.val,by omega,out.lookup k,.inr ⟨i,B.occ k i,m,out.keys k,out.occs k i,rfl⟩⟩,
      ⟨k.val,by omega,out.lookup k,.inr ⟨i.val,(Propose.enc n x).val,(Propose.enc n y).val,
        lim.trans_le limit,i.isLt,Fin.isLt _,Fin.isLt _,m,value.1,value.2,?_⟩⟩,expression k σ e hf⟩
    intro j;rw [vals,vals]

end Aux
theorem routed (hm : M≤n^2) (out : Batch.Out s B)
    (links : Links s tag P Q) (hints : Propose.Hints s tag P Q D) (choice : Propose.Chosen B D)
    (input : Joint s σ e R)
    (data : ∀ [NeZero K], Aux.Raw s B.auxEdges K ∧
      (∀ k < K, s.mem (Aux.marks n+k)=Aux.witness B.auxEdges k) ∧
      (∀ x j, R ((q+g)+1+(Propose.enc n x).val) j=auxMap B σ e x j)) :
    Routed s tag P Q σ e R := by
  refine ⟨input,links,hints,?_⟩
  intro i hi
  have nz : NeZero K := by
    obtain ⟨j,_⟩ := B.cover i hi
    exact ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt j.isLt)⟩
  obtain ⟨_,_,pick,hpick,_,_,_,key⟩ := choice.2
  rw [←(key i hi).2,hpick,Function.comp_apply]
  exact trace out data.1 data.2.1 input data.2.2 hm _

end XYSort.RAM.Gap.Dual
end

-- Solutions.DualRead
section
namespace XYSort.RAM.Gap.Dual
open Finset Cross Signed MS UF OpMap
open scoped Classical
variable {n M K q h m k g : ℕ} {s z : Data} {tag : Fin M → Fin (matchingCount n)}
  {P Q : Fin M → IndexPair n} {D : HeavyData n M K} {T : RoundTape n}
  {σ : Fin q ≃ ↥(sources D T)} {e : Fin g → Fin M} {R : ℕ → Fin (q+g) → ℤ}
  {B : Batches tag P Q (lightR n) K} {hp : 0<n}
def Safe (s z : Data) := ∀ i, i<2 ∨ i=9 ∨ 11< i ∧ i≠19 → z.reg i=s.reg i

theorem Safe.fixed (p : Safe s z) : OpMap.Fixed s z := fun j h => p j (by omega)

theorem num_le {r : ℕ} (rank : r≤g) : num q r≤q+g := by
  by_cases eq : r=0
  · simp [eq,num]
  rw [num,Nat.div_self (by omega),mul_one];omega

variable (A : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix A n))
    {key : ℕ}
theorem readGap (room : CacheRoom n M K (q+g) (radix A n)) (base : Base n s)
    (ok : Joint s σ e R) (i : Fin M) (r19 : s.reg 19=i.val) (r55 : s.reg 55=q) :
    ∃ z, Exec A X Y tape (straight gapOp) s 10 z ∧ z.mem=s.mem ∧ (∀ j, j<2 ∨ j=9 ∨ 11<j ∨ j=8 → z.reg j=s.reg j) ∧
      z.reg 11=gapNo s n q i := by
  obtain ⟨a,b,c,d,f,h,j,_,_,l,_⟩ := room.limit
  let r := s.mem (217*n^5+i.val)
  have rank : r≤g := ok.ranks i
  have norm : r/r≤1 := by
    by_cases eq : r=0
    · simp [eq]
    rw [Nat.div_self (by omega)]
  have bound := Nat.mul_le_mul_left q norm
  have v0 : n^2<radix A n := by omega
  have v1 : n^4<radix A n := by omega
  have v2 : n^5<radix A n := by omega
  have v3 : 217<radix A n := by omega
  have v4 : 217*n^5<radix A n := by omega
  have v5 : 217*n^5+i.val<radix A n := by omega
  have v6 : r<radix A n := by omega
  have v7 : r/r<radix A n := by omega
  have v8 : q*(r/r)<radix A n := by omega
  have v9 : r+q*(r/r)<radix A n := by omega
  refine ⟨_,straight_exec A X Y _ tape s,rfl,?_,?_⟩
  · intro i hi; simp only [gapOp,calculate,Prim.eval,Data.write,
      show i≠4 by omega,show i≠5 by omega,show i≠11 by omega,if_false]
  unfold r at v6 v7 v8 v9
  simp (config:={decide:=true}) only [gapOp,calculate,Prim.eval,Data.write,Op.eval,
    if_true,if_false,base.1,r19,r55,show n*n=n^2 by ring,show n^2*n^2=n^4 by ring,
    show n^4*n=n^5 by ring,Nat.mod_eq_of_lt v0,Nat.mod_eq_of_lt v1,Nat.mod_eq_of_lt v2,
    Nat.mod_eq_of_lt v3,Nat.mod_eq_of_lt v4,Nat.mod_eq_of_lt v5,Nat.mod_eq_of_lt v6,
    Nat.mod_eq_of_lt v7,Nat.mod_eq_of_lt v8,Nat.mod_eq_of_lt v9,gapNo,num]

theorem pick_run (room : CacheRoom n M K (q+g) (radix A n)) (base : Base n s) (r55 : s.reg 55=q)
    (ok : Joint s σ e R)
    (w : Fin (lightR n)) (i : Fin M) (hk : k<4*n^2) (ht : key<4*n^3)
    (r2 : s.reg 2=k) (r3 : s.reg 3=w.val)
    (kx : s.mem (3*n^4+k)=key) (date : s.mem (4*n^4+key*n^2+w.val)=i.val) :
    ∃ z, Exec A X Y tape pick s 22 z ∧ z.mem=s.mem ∧ Safe s z ∧ z.reg 11=gapNo s n q i := by
  obtain ⟨a,b,c,d,f,g,h,_,_,_,l,_⟩ := room.limit
  have small := Nat.mul_le_mul_right (n^2) ht.le
  rw [show 4*n^3*n^2=4*n^5 by ring] at small
  have v0 : n^2<radix A n := by omega
  have v1 : n^4<radix A n := by omega
  have v2 : 3<radix A n := by omega
  have v3 : 3*n^4<radix A n := by omega
  have v4 : 3*n^4+k<radix A n := by omega
  have v5 : key<radix A n := by omega
  have v6 : key*n^2<radix A n := by omega
  have v7 : 4<radix A n := by omega
  have v8 : 4*n^4<radix A n := by omega
  have v9 : 4*n^4+key*n^2<radix A n := by omega
  have v10 : 4*n^4+key*n^2+w.val<radix A n := by omega
  have v11 : i.val<radix A n := by omega
  let u := calculate A X Y tape s occ
  have ku : Safe s u := by
    intro j hj; simp only [u,occ,calculate,Prim.eval,Data.write,show j≠4 by omega,
      show j≠5 by omega,show j≠6 by omega,show j≠7 by omega,show j≠19 by omega,if_false]
  have r19 : u.reg 19=i.val := by
    simp (config:={decide:=true}) only [u,occ,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,base.1,r2,r3,show n*n=n^2 by ring,show n^2*n^2=n^4 by ring,
      Nat.mod_eq_of_lt v0,Nat.mod_eq_of_lt v1,Nat.mod_eq_of_lt v2,Nat.mod_eq_of_lt v3,
      Nat.mod_eq_of_lt v4,kx,Nat.mod_eq_of_lt v5,Nat.mod_eq_of_lt v6,Nat.mod_eq_of_lt v7,
      Nat.mod_eq_of_lt v8,Nat.mod_eq_of_lt v9,Nat.mod_eq_of_lt v10,date,Nat.mod_eq_of_lt v11]

  have mu : u.mem=s.mem := rfl
  obtain ⟨z,ez,mz,sz,v⟩ := readGap A X Y (dropTape tape 12) room (ku.fixed.base base)
    (ok.move room.wt.1 room.batches room.rows (.of_mem mu)) i r19 ((ku 55 (by decide)).trans r55)
  refine ⟨z,.seq (straight_exec A X Y occ tape s) ez,mz.trans mu,
    fun j hj => (sz j (by omega)).trans (ku j hj),?_⟩
  rw [v,gapNo,mu];rfl

end XYSort.RAM.Gap.Dual
end

-- Solutions.DualAux
section
namespace XYSort.RAM.Gap.Dual
open Finset Cross Signed MS UF OpMap
open scoped Classical
variable {n M K q h m k g : ℕ} {s z : Data} {tag : Fin M → Fin (matchingCount n)}
  {P Q : Fin M → IndexPair n} {D : HeavyData n M K} {T : RoundTape n}
  {σ : Fin q ≃ ↥(sources D T)} {e : Fin g → Fin M} {R : ℕ → Fin (q+g) → ℤ}
  {B : Batches tag P Q (lightR n) K} {hp : 0<n}
variable (A : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix A n))
theorem splitAux_run (room : CacheRoom n M K (q+g) (radix A n)) (base : Base n s)
    (cfg : Config n (q+g) s) (ok : Joint s σ e R)
    (k : Fin K) (w : Fin (lightR n)) (r47 : s.reg 47/lightR n=k.val)
    (mod : s.reg 47%lightR n=w.val) :
    ∃ z, Exec A X Y tape (straight splitAux) s 7 z ∧ z.mem=s.mem ∧ Stable s z 14 ∧
      z.reg 2=k.val ∧ z.reg 3=w.val ∧ z.reg 12=lookup s (.inr (α:=Signed.Input n) k) ∧
      z.reg 13=1 ∧ z.reg 14=0 := by
  obtain ⟨a,b,c,d,f,h,j,_,_,l,y,_⟩ := room.limit
  let x : Cross.Source n K := .inr k
  have v := ok.lim x
  have v0 : k.val<radix A n := by omega
  have v1 : w.val<radix A n := by omega
  have v2 : 2*n+k.val<radix A n := by omega
  have v3 : Aux.sourcesBase n+(2*n+k.val)<radix A n := by unfold Aux.sourcesBase;omega
  have v4 : lookup s x < radix A n := by omega
  have v5 : 1 < radix A n := by omega
  have read : s.mem (Aux.sourcesBase n+(2*n+k.val))=lookup s x := rfl
  refine ⟨_,straight_exec A X Y _ tape s,rfl,?_,?_⟩
  · intro j hj; simp only [splitAux,calculate,Prim.eval,Data.write,show j≠2 by omega,
      show j≠3 by omega,show j≠4 by omega,show j≠12 by omega,show j≠13 by omega,
      show j≠14 by omega,if_false]
  simp (config:={decide:=true}) only [splitAux,calculate,Prim.eval,Data.write,Op.eval,
    if_true,if_false,cfg.len,cfg.vars,cfg.dbl,r47,mod,Nat.mod_eq_of_lt v0,Nat.mod_eq_of_lt v1,
    Nat.mod_eq_of_lt v2,Nat.mod_eq_of_lt v3,read,Nat.mod_eq_of_lt v4,Nat.mod_eq_of_lt v5,
    Nat.zero_mod,true_and]
  constructor <;> first | rfl | trivial

theorem auxLabel_run [NeZero K] [NeZero (lightR n)]
    (room : CacheRoom n M K (q+g) (radix A n)) (base : Base n s)
    (cfg : Config n (q+g) s) (ok : Joint s σ e R)
    (r55 : s.reg 55=q) (t : ℕ) (ht : t<lightR n*K) (r47 : s.reg 47=t)
    {o : Data} (out : Batch.Out o B) (same : Same n o s) :
    ∃ z, Exec A X Y tape auxLabel s 29 z ∧ z.mem=s.mem ∧ OpMap.Fixed s z ∧
      Delivered n z R (Auxiliary.label B.gapUnit Batches.freshVar t ∘ slot σ e) := by
  have lt : t/lightR n<K := (Nat.div_lt_iff_lt_mul (NeZero.pos _)).mpr (by rwa [mul_comm])
  let k : Fin K := ⟨_,lt⟩
  let w := Auxiliary.index (lightR n) t
  obtain ⟨a,b,c,d,f,h,j,_,_,l,y,_⟩ := room.limit
  have ht' := Aux.side_lt room.tags B k
  have bound := Nat.mul_le_mul_right (n^2) ht'.le
  rw [show 4*n^3*n^2=4*n^5 by ring] at bound
  obtain ⟨u,eu,mu,su,u2,u3,u12,u13,u14⟩ := splitAux_run A X Y tape room base cfg ok k w
    (by rw [r47]) (by rw [r47];rfl)
  obtain ⟨z,ez,mz,sz,z11⟩ := pick_run A X Y (dropTape tape 7) room (base_eq base su)
    ((su 55 (by decide)).trans r55) (ok.move room.wt.1 room.batches room.rows (.of_mem mu))
    w (B.occ k w) (by omega) ht' u2 u3
    (by rw [mu,same _ (by omega),out.keys])
    (by rw [mu,same _ (by have := w.isLt;omega),out.occs])
  refine ⟨z,.seq eu ez,mz.trans mu,fun i hi => (sz.fixed i hi).trans (su i (by omega)),?_⟩
  unfold Delivered
  have zg : z.reg 11=gapNo s n q (B.occ k w) := by rw [z11,gapNo,mu];rfl
  rw [zg,sz 12 (by decide),sz 13 (by decide),sz 14 (by decide),u12,u13,u14]
  have cap : gapNo s n q (B.occ k w)≤q+g := num_le (ok.ranks _)
  refine ⟨by omega,(ok.lim (.inr k)).trans (by omega),le_rfl,by decide,?_⟩
  have he : Batches.batch (t/lightR n)=k := Fin.ext (Nat.mod_eq_of_lt lt)
  intro i
  rw [ok.basis,ok.gaps]
  simp [Auxiliary.label,Batches.freshVar,he,Batches.gapUnit,Batches.unit,signed,w]
  <;> ring

end XYSort.RAM.Gap.Dual
end

-- Solutions.DualConsult
section
namespace XYSort.RAM.Gap.Dual
open Finset Cross Signed MS UF OpMap
open scoped Classical
variable {n M K q h m k g : ℕ} {s z : Data} {tag : Fin M → Fin (matchingCount n)}
  {P Q : Fin M → IndexPair n} {D : HeavyData n M K} {T : RoundTape n}
  {σ : Fin q ≃ ↥(sources D T)} {e : Fin g → Fin M} {R : ℕ → Fin (q+g) → ℤ}
  {B : Batches tag P Q (lightR n) K} {hp : 0<n}
theorem Consult.move {key : ℕ} {i : Option (Fin M)} (ok : Consult s n key i)
    (ht : key<4*n^3) (hn : 30≤n) (same : Same n s z) : Consult z n key i := by
  obtain ⟨a,b,c,d,_⟩ := Batch.spaces hn
  obtain ⟨k,hk,hx,old⟩ := ok
  refine ⟨k,hk,(same _ (by omega)).trans hx,?_⟩
  have eq := same (Aux.marks n+k) (by unfold Aux.marks;omega)
  rcases old with ⟨zero,rfl⟩|⟨w,i,x,y,z,rfl⟩
  · exact .inl ⟨eq.trans zero,rfl⟩
  have small := Nat.mul_le_mul_right (n^2) ht.le
  rw [show 4*n^3*n^2=4*n^5 by ring] at small
  have lw := Aux.light_le hn
  exact .inr ⟨w,i,eq.trans x,(same _ (by omega)).trans y,(same _ (by omega)).trans z,rfl⟩

variable (A : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix A n))
    {key : ℕ} {i : Option (Fin M)}
set_option maxHeartbeats 1200000 in
theorem choose_run (room : CacheRoom n M K (q+g) (radix A n)) (base : Base n s)
    (cfg : Config n (q+g) s) (ok : Joint s σ e R)
    (r55 : s.reg 55=q) (data : Consult s n key i) (ht : key<4*n^3) (r2 : s.reg 2=key) :
    ∃ u ≤ 30, ∃ z, Exec A X Y tape choose s u z ∧ z.mem=s.mem ∧ Stable s z 19 ∧
      z.reg 11≤q+g ∧ ∀ j, R (z.reg 11) j=addend σ e i j := by
  obtain ⟨a,b,c,d,f,h,j,_,_,l,y,_⟩ := room.limit
  obtain ⟨k,hk,look,choose⟩ := data
  rcases choose with ⟨mark,rfl⟩ | ⟨w,i,mark,kx,date,rfl⟩
  · obtain ⟨u,eu,mu,su,u2,u3⟩ := loadKey_run A X Y tape cfg room.wt base
      hk ht (Nat.zero_le _) r2 look mark
    have bu := base_eq base su
    refine ⟨7,by decide,_,.seq eu (.ifTrue (by rw [u3,bu.2.2]) (.prim (.const 11 0))),
      mu,?_,?_,?_⟩
    · intro x hx;simp only [Prim.eval,Data.write,if_neg (show x≠11 by omega)];exact su x (by omega)
    · simp [Prim.eval,Data.write]
    · intro j;simp [Prim.eval,Data.write,addend,ok.zero]
  obtain ⟨u,eu,mu,su,u2,u3⟩ := loadKey_run A X Y tape cfg room.wt base
    hk ht w.isLt r2 look mark
  have bu := base_eq base su
  let v := u.write (radix A n) 3 (u.reg 3+radix A n-u.reg 1)
  have v3 : v.reg 3=w.val := by
    simp [v,Data.write,u3,bu.2.1,show w.val+1+radix A n-1=w.val+radix A n by omega,
      Nat.mod_eq_of_lt (by omega : w.val<radix A n)]
  have sv : Stable s v 15 := by
    intro j hj;simp only [v,Data.write,if_neg (show j≠3 by omega)];exact su j hj
  have mv : v.mem=s.mem := mu
  obtain ⟨z,ez,mz,sz,z11⟩ := pick_run A X Y (dropTape (dropTape (dropTape tape 5) 1) 1)
    room (base_eq base sv) ((sv 55 (by decide)).trans r55)
    (ok.move room.wt.1 room.batches room.rows (.of_mem mv)) w i hk ht u2 v3
    ((congrFun mv _).trans kx) ((congrFun mv _).trans date)
  have val : z.reg 11=gapNo s n q i := by rw [z11,gapNo,mv];rfl
  refine ⟨30,by decide,z,.seq eu (.ifFalse (by rw [u3,bu.2.2];omega)
    (.seq (.prim (.bin 3 .sub 3 1)) ez)),mz.trans mv,fun j hj =>
      (sz j (by omega)).trans (sv j (by omega)),?_,?_⟩
  · rw [val];exact num_le (ok.ranks _)
  · intro j;rw [val];exact ok.gaps i j

theorem keepGap_run (room : CacheRoom n M K (q+g) (radix A n)) (base : Base n s)
    (ok : Joint s σ e R) (i : Fin M) (b : Bool)
    (r19 : s.reg 19=i.val) (r47 : s.reg 47=flipBit b) (r55 : s.reg 55=q) :
    ∃ z, Exec A X Y tape keepGap s 11 z ∧ z.mem=s.mem ∧
      (∀ j, j<2 ∨ j=9 ∨ (11<j ∧ j≠20 ∨ j=8) → z.reg j=s.reg j) ∧
      z.reg 20=if b then gapNo s n q i else 0 := by
  obtain ⟨u,eu,mu,su,u11⟩ := readGap A X Y tape room base ok i r19 r55
  have lim : gapNo s n q i≤q+g := num_le (ok.ranks _)
  obtain ⟨a,b',c,d,f,h,j,_,_,l,y,_⟩ := room.limit
  refine ⟨_,.seq eu (.prim (.bin 20 .mul 47 11)),mu,?_,?_⟩
  · intro j hj;simp only [Prim.eval,Data.write,if_neg (show j≠20 by omega)];exact su j (by omega)
  cases b <;> simp [Prim.eval,Data.write,Op.eval,su 47 (by decide),r47,u11,
    flipBit,Nat.mod_eq_of_lt (by omega : gapNo s n q i<radix A n)]

end XYSort.RAM.Gap.Dual
end

-- Solutions.DualDirect
section
namespace XYSort.RAM.Gap.Dual
open Finset Cross Signed MS UF OpMap
open scoped Classical
variable {n M K q h m k g : ℕ} {s z : Data} {tag : Fin M → Fin (matchingCount n)}
  {P Q : Fin M → IndexPair n} {D : HeavyData n M K} {T : RoundTape n}
  {σ : Fin q ≃ ↥(sources D T)} {e : Fin g → Fin M} {R : ℕ → Fin (q+g) → ℤ}
  {B : Batches tag P Q (lightR n) K} {hp : 0<n}
def correction (σ : Fin q ≃ ↥(sources D T)) (e : Fin g → Fin M)
    (i : Fin M) (b : Bool) (δ : Option (Fin M)) (j : Fin (q+g)) :=
  signed (flipBit (!b)) (addend σ e δ j) + (if b then unit σ e i j else 0)

theorem heavy_split {i : Fin M} {δ : Option (Fin M)} {f : Fin (q+g) → ℤ}
    (P Q : Fin M → IndexPair n) (b : Bool)
    (eq : ∀ j, D.e i (slot σ e j)=f j+addend σ e δ j) :
    (heavy P Q D i b).z ∘ slot σ e=(fun j => signed (flipBit (!b)) (f j))+correction σ e i b δ := by
  funext j
  have u : embedLabel (K:=K) (basis (n:=n) (.inr i)) (slot σ e j)=unit σ e i j := by
    rcases he : slot σ e j with (y|k)|l <;> simp [unit,he,embedLabel,basis]
  cases b <;> simp [heavy,eq,u,correction,signed,flipBit] <;> ring

variable (A : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix A n))
theorem endGap_run (base : Base n s) (b : Bool) (r47 : s.reg 47=flipBit b)
    (one : 1<radix A n) (cap : s.reg 20<radix A n) :
    ∃ z, Exec A X Y tape (straight endGap) s 3 z ∧ z.mem=s.mem ∧ Stable s z 14 ∧
      z.reg 11=s.reg 11 ∧ z.reg 12=s.reg 20 ∧ z.reg 13=flipBit (!b) ∧ z.reg 14=1 := by
  refine ⟨_,straight_exec A X Y _ tape s,rfl,?_,?_⟩
  · intro j hj;simp only [endGap,calculate,Prim.eval,Data.write,show j≠12 by omega,
      show j≠13 by omega,show j≠14 by omega,if_false]
  simp (config:={decide:=true}) only [endGap,calculate,Prim.eval,Data.write,Op.eval,
    if_true,if_false,r47,base.2.1,base.2.2,add_zero,Nat.mod_eq_of_lt one,Nat.mod_eq_of_lt cap,
    flip_sub _ one,and_self]

set_option maxHeartbeats 1300000 in
theorem gapHeavy_run (room : CacheRoom n M K (q+g) (radix A n)) (base : Base n s)
    (cfg : Config n (q+g) s) (ok : Joint s σ e R) (i : Fin M) (b : Bool)
    (row : Batch.Row s tag P Q i) (r8 : s.reg 8=1+Batch.side (D.b i) (D.c i))
    (r47 : s.reg 47=flipBit b) (r55 : s.reg 55=q) {δ : Option (Fin M)}
    (data : Consult s n (Batch.key tag P Q (i,D.b i,D.c i)) δ) :
    ∃ t ≤ 58, ∃ z, Exec A X Y tape gapHeavy s t z ∧ z.mem=s.mem ∧ OpMap.Fixed s z ∧
      Delivered n z R (correction σ e i b δ) := by
  obtain ⟨a,a₁,c,d,f,h,j,_,_,l,y,_⟩ := room.limit
  obtain ⟨u,eu,mu,su,u20⟩ := keepGap_run A X Y tape room base ok i b row.idx r47 r55
  have fu : OpMap.Fixed s u := fun j hj => su _ (by omega)
  have bu := fu.base base
  have cu := cfg.preserve fu
  have ru : Batch.Row u tag P Q i := by
    obtain ⟨h₁,h₂,h₃,h₄⟩ := row
    constructor <;> rw [su _ (by decide)] <;> assumption
  have u8 : u.reg 8=1+Batch.side (D.b i) (D.c i) := by rw [su _ (by decide),r8]
  obtain ⟨t,ht,v,ev,mv,sv,v2⟩ := keyChoice_run A X Y (dropTape tape 11) cu room.wt
    bu room.tags i ru _ _ u8
  have key := Batch.key_lt tag P Q room.tags (i,D.b i,D.c i)
  have same : Same n s v := .of_mem (mv.trans mu)
  let τ := dropTape (dropTape tape 11) t
  obtain ⟨k,hk,w,ew,mw,sw,w11,eq⟩ := choose_run A X Y τ room (base_eq bu sv)
    (cu.move (fun j hj => sv j (by omega))) (ok.move room.wt.1 room.batches room.rows same)
    ((sv 55 (by decide)).trans ((su 55 (by decide)).trans r55))
    (data.move key room.wt.1 same) key v2
  have fw : OpMap.Fixed s w := fun i hi =>
    (sw i (by omega)).trans ((sv i (by omega)).trans (fu i hi))
  have w20 := (sw 20 (by decide)).trans ((sv 20 (by decide)).trans u20)
  have bound : gapNo s n q i≤q+g := num_le (ok.ranks _)
  have cap : w.reg 20≤q+g := by rw [w20];split <;> omega
  obtain ⟨z,ez,mz,sz,z11,z12,z13,z14⟩ := endGap_run A X Y (dropTape τ k) (fw.base base)
    b ((sw 47 (by decide) |>.trans ((sv 47 (by decide)).trans (su 47 (by decide)))).trans r47) (by omega) (by omega)
  refine ⟨11+(t+(k+3)),by omega,z,.seq eu (.seq ev (.seq ew ez)),
    mz.trans (mw.trans (mv.trans mu)),fun j hj => (sz j (by omega)).trans (fw j hj),?_⟩
  unfold Delivered;rw [z11,z12,z13,z14]
  refine ⟨by omega,by omega,flip_lt _,le_rfl,?_⟩
  intro x
  rw [eq,w20]
  cases b <;> simp [correction,ok.zero,ok.gaps,unit,signed]

theorem gapLight_run (room : CacheRoom n M K (q+g) (radix A n)) (base : Base n s)
    (ok : Joint s σ e R) (i : Fin M) (r19 : s.reg 19=i.val) (r55 : s.reg 55=q) :
    ∃ z, Exec A X Y tape gapLight s 13 z ∧ z.mem=s.mem ∧ Stable s z 14 ∧
      Delivered n z R (unit σ e i) := by
  obtain ⟨a,a₁,c,d,f,h,j,_,_,l,y,_⟩ := room.limit
  obtain ⟨u,eu,mu,su,u11⟩ := readGap A X Y tape room base ok i r19 r55
  refine ⟨_,.seq eu (straight_exec A X Y lightEnd _ u),mu,?_,?_⟩
  · intro j hj;simp only [lightEnd,calculate,Prim.eval,Data.write,show j≠12 by omega,
      show j≠13 by omega,show j≠14 by omega,if_false]
    exact su j (by omega)
  have bound : gapNo s n q i≤q+g := num_le (ok.ranks _)
  simp (config:={decide:=true}) only [Delivered,lightEnd,calculate,Prim.eval,Data.write,
    if_true,if_false,u11,Nat.mod_eq_of_lt (by omega : 1<radix A n),Nat.zero_mod]
  refine ⟨by omega,by omega,le_rfl,by decide,?_⟩
  intro j;simp [ok.gaps,ok.zero,signed,unit]

end XYSort.RAM.Gap.Dual
end

-- Solutions.DualLight
section
namespace XYSort.RAM.Gap.Dual
open Finset Cross Signed MS UF OpMap
open scoped Classical
variable {n M K q h m k g : ℕ} {s z : Data} {tag : Fin M → Fin (matchingCount n)}
  {P Q : Fin M → IndexPair n} {D : HeavyData n M K} {T : RoundTape n}
  {σ : Fin q ≃ ↥(sources D T)} {e : Fin g → Fin M} {R : ℕ → Fin (q+g) → ℤ}
  {B : Batches tag P Q (lightR n) K} {hp : 0<n}
def lightRow (σ : Fin q ≃ ↥(sources D T)) (e : Fin g → Fin M)
    (b : Bool) (L : Fin M → IndexPair n) (i : Fin M) (j : Fin (q+g)) :=
  signed (flipBit b) (if slot σ e j=.inl (.inl (false,(L i).1)) then 1 else 0) +
    signed (flipBit b) (if slot σ e j=.inl (.inl (true,(L i).2)) then 1 else 0)

theorem light_split (σ : Fin q ≃ ↥(sources D T)) (e : Fin g → Fin M)
    (b : Bool) (L : Fin M → IndexPair n) (i : Fin M) :
    embedLabel (Signed.label (!b) L i) ∘ slot σ e=lightRow σ e b L i+unit σ e i := by
  funext j
  cases b <;> rcases he : slot σ e j with (x|k)|l <;>
    simp [lightRow,unit,he,embedLabel,Signed.label,basis,signed,flipBit] <;> ring

variable (A : Program) (X Y : Fin n → ℝ) (w : ℕ → Fin (radix A n))
theorem lightWords_run {r : ℕ} (ok : Joint s σ e R) (room : WeightRoom n (q+g) (radix A n))
    (base : Base n s) (b : Bool) (L : Fin M → IndexPair n) (i : Fin M) (rhi : 15<r)
    (rr : s.reg r=(indexCell n (L i)).val) (r32 : s.reg 32=Aux.sourcesBase n)
    (r41 : s.reg 47=flipBit b) :
    ∃ z, Exec A X Y w (straight (lightOps r)) s 9 z ∧ z.mem=s.mem ∧ Stable s z 15 ∧
      Delivered n z R (lightRow σ e b L i) := by
  obtain ⟨a,c,d,e,f,g,h⟩ := room.limits
  let x : Cross.Source n K := .inl (false,(L i).1)
  let y : Cross.Source n K := .inl (true,(L i).2)
  have vx := (L i).1.isLt
  have vy := (L i).2.isLt
  have u := ok.lim x
  have v := ok.lim y
  have readX : s.mem (Aux.sourcesBase n+(L i).1.val)=lookup s x := by
    simp [lookup,Aux.srcIdx,x]
  have readY : s.mem (Aux.sourcesBase n+(n+(L i).2.val))=lookup s y := by
    simp [lookup,Aux.srcIdx,y]
  have f₁ : (L i).1.val < radix A n := by omega
  have f₂ : (L i).2.val < radix A n := by omega
  have f₃ : n+(L i).2.val < radix A n := by omega
  have f₄ : Aux.sourcesBase n+(L i).1.val < radix A n := by unfold Aux.sourcesBase;omega
  have f₅ : Aux.sourcesBase n+(n+(L i).2.val) < radix A n := by unfold Aux.sourcesBase;omega
  have f₆ : lookup s x < radix A n := by omega
  have f₇ : lookup s y < radix A n := by omega
  have f₈ := (flip_lt b).trans_lt (by omega : 1 < radix A n)
  let z := calculate A X Y w s (lightOps r)
  have regs : z.reg 11=lookup s x ∧ z.reg 12=lookup s y ∧ z.reg 13=flipBit b ∧ z.reg 14=flipBit b := by
    simp (config:={decide:=true}) only [z,lightOps,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,show r≠2 by omega,rr,r32,r41,base.1,base.2.2,add_zero,
      indexCell_div,indexCell_rem,Nat.mod_eq_of_lt f₁,Nat.mod_eq_of_lt f₂,Nat.mod_eq_of_lt f₃,
      Nat.mod_eq_of_lt f₄,Nat.mod_eq_of_lt f₅,readX,readY,Nat.mod_eq_of_lt f₆,
      Nat.mod_eq_of_lt f₇,Nat.mod_eq_of_lt f₈,and_self]
  refine ⟨_,straight_exec A X Y _ w s,rfl,?_,?_⟩
  · intro j hj
    simp only [lightOps,calculate,Prim.eval,Data.write,show j≠2 by omega,show j≠3 by omega,
      show j≠11 by omega,show j≠12 by omega,show j≠13 by omega,show j≠14 by omega,if_false]
  change Delivered n z R _
  unfold Delivered
  rw [regs.1,regs.2.1,regs.2.2.1,regs.2.2.2]
  refine ⟨by omega,by omega,flip_lt b,flip_lt b,?_⟩
  intro j
  rw [ok.basis x j,ok.basis y j]
  rfl

theorem light_run (ok : Joint s σ e R) (room : WeightRoom n (q+g) (radix A n))
    (base : Base n s) (b : Bool) (i : Fin M) (row : Batch.Row s tag P Q i)
    (r32 : s.reg 32=Aux.sourcesBase n) (r41 : s.reg 47=flipBit b) :
    ∃ t ≤ 11, ∃ z, Exec A X Y w lightMap s t z ∧ z.mem=s.mem ∧ Stable s z 15 ∧
      Delivered n z R (lightRow σ e b (if b then Q else P) i) := by
  cases b
  · obtain ⟨z,ez,mz,sz,post⟩ := lightWords_run A X Y (dropTape w 1) ok room base false P i
      (by decide) row.p r32 r41
    exact ⟨11,by decide,z,.ifFalse (by rw [base.2.1,r41];decide) ez,mz,sz,post⟩
  · obtain ⟨z,ez,mz,sz,post⟩ := lightWords_run A X Y (dropTape w 1) ok room base true Q i
      (by decide) row.qid r32 r41
    exact ⟨10,by decide,z,.ifTrue (by rw [base.2.1,r41];decide) ez,mz,sz,post⟩

theorem copy_row {key : ℕ} {R' : ℕ → Fin q → ℤ} {f : Fin q → ℤ}
    (hn : 30≤n) (ht : key<4*n^3) (h : Fetched s n R' key f) (same : Same n s z) :
    Fetched z n R' key f := by
  obtain ⟨a,b,c,d,_⟩ := Batch.spaces hn
  obtain ⟨k,lim,look,act⟩ := h
  refine ⟨k,lim,(same _ (by omega)).trans look,?_⟩
  unfold Aux.marks Aux.sourcesBase Aux.raw at *
  rcases act with ⟨mark,cap,v⟩|⟨j,x,y,hj,lj,hx,hy,mark,l,r,v⟩
  · left; rw [same _ (by omega),same _ (by omega)];exact ⟨mark,cap,v⟩
  · exact Or.inr ⟨j,x,y,hj,lj,hx,hy,(same _ (by omega)).trans mark,
      (same _ (by omega)).trans l,(same _ (by omega)).trans r,v⟩

theorem copy_links (link : Links s tag P Q) (hn : 30≤n) (hm : M≤n^2)
    (same : Same n s z) : Links z tag P Q := by
  obtain ⟨a,b,c,d,_⟩ := Batch.spaces hn
  have hs := sampleLength_le (by omega : 2≤n)
  intro i
  have hi := i.isLt
  have l := link i
  dsimp only at l ⊢
  rw [same _ (by omega),same (1+2*n^2+s.mem (n^3+i.val)) (by omega),
    same (1+21*n^2+_) (by omega),same (1+4*n^2+s.mem (1+2*n^2+_)) (by omega),
    same (1+4*n^2+_) (by omega)]
  exact l

end XYSort.RAM.Gap.Dual
end

-- Solutions.DualEmitSpec
section
namespace XYSort.RAM.Gap.Dual
open Finset Cross Signed MS UF OpMap
open scoped Classical
variable {n M K q h m k g : ℕ} {s z : Data} {tag : Fin M → Fin (matchingCount n)}
  {P Q : Fin M → IndexPair n} {D : HeavyData n M K} {T : RoundTape n}
  {σ : Fin q ≃ ↥(sources D T)} {e : Fin g → Fin M} {R : ℕ → Fin (q+g) → ℤ}
  {B : Batches tag P Q (lightR n) K} {hp : 0<n}
variable (A : Program) (X Y : Fin n → ℝ)
def Handler (s : Data) (q : ℕ) {r : ℕ} (R : ℕ → Fin r → ℤ) (t : ℕ) (f : Fin r → ℤ) (cmd : Cmd) :=
  ∀ (u : Data) (tape : ℕ → Fin (radix A n)),
    Same n s u → Config n r u → Batch.Addr n u → Base n u → u.reg 55=q → u.reg 47=t →
    ∃ c ≤ 86, ∃ z, Exec A X Y tape cmd u c z ∧ z.mem=u.mem ∧ OpMap.Fixed u z ∧ Delivered n z R f

def beforeLabel (cmd : Cmd) := Cmd.seq (straight splitTicket)
  (.seq (straight Batch.loadOps) (.seq (straight hints) cmd))

theorem handle {cmd : Cmd} {t : ℕ} {f : Fin (q+g) → ℤ}
    (room : CacheRoom n M K (q+g) (radix A n))
    (ok : Routed s tag P Q σ e R) (ht : t<4*M) (i : Fin M) (idx : t/4=i.val)
    (rest : ∀ (u : Data) (w : ℕ → Fin (radix A n)), Same n s u → Config n (q+g) u →
      Base n u → Joint u σ e R → Batch.Row u tag P Q i →
      u.reg 8=s.mem (3*n^4+8*n^2+i.val) →
      u.reg 47=flipBit (decide (2≤t%4)) → u.reg 55=q →
      ∃ c ≤ 67, ∃ z, Exec A X Y w cmd u c z ∧ z.mem=u.mem ∧ OpMap.Fixed u z ∧ Delivered n z R f) :
    Handler A X Y s q R t f (beforeLabel cmd) := by
  intro u w same cfg addrs base r55 r47
  have hn := room.wt.1
  have hm := room.rows
  have hq := room.tags
  obtain ⟨a,b,c,d,f₁⟩ := Batch.spaces hn
  obtain ⟨x,ea,ma,sa,a20,a41⟩ := splitTicket_run A X Y w cfg room.wt base r47 (by omega)
  rw [idx] at a20
  have ba := sa.base base
  have ca := cfg.preserve sa
  have ia := copy_links ok.2.1 hn hm (same.trans (.of_mem ma))
  obtain ⟨l,eb,sb,mb,row⟩ := Batch.load_correct A X Y (dropTape w 5) hn room.radix
    hm hq ba (addr_preserve addrs sa) ia i a20
  have cb := ca.move (fun j hj => sb j (by omega))
  have same' : Same n s l := same.trans (.of_mem (mb.trans ma))
  have hints' : Propose.Hints l tag P Q D := by
    intro i;rw [same' _ (by omega)];exact ok.2.2.1 i
  obtain ⟨y,ec,mc,sc,c8⟩ := hints_run A X Y (dropTape (dropTape w 5) 12) cb room.wt hm i row hints'
  have fixed : OpMap.Fixed u y := fun j hj =>
    (sc j (by omega)).trans ((sb j (by omega)).trans (sa j hj))
  have m := mc.trans (mb.trans ma)
  have rowc := row.stays (z:=y) (fun j hj _ => sc j (by omega))
  have low := same.trans (.of_mem m)
  obtain ⟨v,hv,z,ez,mz,sz,post⟩ := rest y (dropTape (dropTape (dropTape w 5) 12) 2)
    low (cfg.preserve fixed) (fixed.base base) (ok.1.move hn room.batches hm low) rowc
    (c8.trans (low _ (by omega))) ((sc 47 (by decide)).trans ((sb 47 (by decide)).trans a41))
    ((fixed 55 (by decide)).trans r55)
  exact ⟨5+(12+(2+v)),by omega,z,.seq ea (.seq eb (.seq ec ez)),mz.trans m,
    fun j hj => (sz j hj).trans (fixed j hj),post⟩

set_option maxHeartbeats 1500000 in
theorem labelled (room : CacheRoom n M K (q+g) (radix A n)) (ok : Routed s tag P Q σ e R)
    (hn : 0<n) (t : ℕ)
    (used : t ∈ Forest.kept (left hn (proposals tag P Q D T)) (right hn (proposals tag P Q D T))
      (fun j => (Cross.step hn (proposals tag P Q D T) j).z) (4*M)) :
    ∃ f₁ f₂ : Fin (q+g) → ℤ,
      (Cross.step hn (proposals tag P Q D T) t).z ∘ slot σ e = f₁ + f₂ ∧
      Handler A X Y s q R t f₁ produce ∧ Handler A X Y s q R t f₂ extraLabel := by
  obtain ⟨ht,tk⟩ := (Forest.mem_kept _ _ _).mp used
  let i : Fin M := ⟨t/4,by omega⟩
  let b := decide (2≤t%4)
  rcases ok.2.2.1 i with ⟨yes,h⟩|⟨no,h⟩
  · rw [OpMap.active hn t i rfl b rfl yes tk]
    refine ⟨_,_,light_split σ e b (if b then Q else P) i,
      handle A X Y (cmd:=dispatch) room ok ht i rfl ?_,
      handle A X Y (cmd:=route) room ok ht i rfl ?_⟩
    · intro u w same cfg base joint row r8 r47 r55
      obtain ⟨c,hc,z,ez,mz,sz,res⟩ := light_run A X Y (dropTape w 1)
        joint room.wt base b i row cfg.vars r47
      exact ⟨1+c,by omega,z,.ifTrue (by rw [r8,h,base.2.2]) ez,mz,fun j hj => sz j (by omega),res⟩
    · intro u w same cfg base joint row r8 r47 r55
      obtain ⟨z,ez,mz,sz,res⟩ := gapLight_run A X Y (dropTape w 1)
        room base joint i row.idx r55
      exact ⟨14,by decide,z,.ifTrue (by rw [r8,h,base.2.2]) ez,mz,fun j hj => sz j (by omega),res⟩
  · have same : Cross.step hn (proposals tag P Q D T) t=heavy P Q D i b := by
      have he : t/4=i.val := rfl
      simp [Cross.step,he,i.isLt,proposals,no,b]
    obtain ⟨δ,f,aux,fetched,eq⟩ := ok.2.2.2 i no
    rw [same]
    refine ⟨_,_,heavy_split P Q b eq,
      handle A X Y (cmd:=dispatch) room ok ht i rfl ?_,
      handle A X Y (cmd:=route) room ok ht i rfl ?_⟩
    · intro u w low cfg base joint row r8 r47 r55
      obtain ⟨c,hc,x,ex,mx,sx,x2⟩ := keyChoice_run A X Y (dropTape w 1) cfg room.wt base
        room.tags i row _ _ (r8.trans h)
      have key := Batch.key_lt tag P Q room.tags (i,D.b i,D.c i)
      obtain ⟨v,hv,z,ez,mz,sz,res⟩ := routeKey_run A X Y (dropTape (dropTape w 1) c)
        (cfg.move (fun j hj => sx j (by omega))) room.wt (base_eq base sx) b key
        (copy_row room.wt.1 key fetched (low.trans (.of_mem mx))) joint.zero
        x2 ((sx 47 (by decide)).trans r47)
      exact ⟨1+(c+v)+1,by omega,z,.ifFalse (by rw [r8,h,base.2.2];omega) (.seq ex ez),
        mz.trans mx,fun j hj => (sz j (by omega)).trans (sx j (by omega)),res⟩
    · intro u w low cfg base joint row r8 r47 r55
      obtain ⟨v,hv,z,ez,mz,sz,res⟩ := gapHeavy_run A X Y (dropTape w 1) room base cfg joint
        i b row (r8.trans h) r47 r55 (aux.move (Batch.key_lt _ _ _ room.tags _) room.wt.1 low)
      exact ⟨1+v+1,by omega,z,.ifFalse (by rw [r8,h,base.2.2];omega) ez,mz,sz,res⟩

end XYSort.RAM.Gap.Dual
end

-- Solutions.DualFirst
section
namespace XYSort.RAM.Gap.Dual
open Finset Cross Signed MS UF OpMap
open scoped Classical
variable {n M K q h m k g : ℕ} {s z : Data} {tag : Fin M → Fin (matchingCount n)}
  {P Q : Fin M → IndexPair n} {D : HeavyData n M K} {T : RoundTape n}
  {σ : Fin q ≃ ↥(sources D T)} {e : Fin g → Fin M} {R : ℕ → Fin (q+g) → ℤ}
  {B : Batches tag P Q (lightR n) K} {hp : 0<n}
variable {b a j r : ℕ} {cmd : Cmd} {l l' : ℕ → Vertex n} {ρ : ℕ → MixedCoord n M K → ℤ}
variable (A : Program) (X Y : Fin n → ℝ) (w : ℕ → Fin (radix A n))
set_option maxHeartbeats 750000 in
theorem emitLong_run {R F : ℕ → Fin q → ℤ} (base : Base n s) (code : h+4*k+1<radix A n) (space : a+4*k<radix A n)
    (sep : Apart h (4*k) a (4*k)) (fit : ∀ j < k, ticket s h j<radix A n)
    (r39 : s.reg 39=2) (r42 : s.reg 48=h) (r43 : s.reg 43=k) (r44 : s.reg 44=a)
    (body_ok : ∀ j<k, ∀ (u : Data) (tape : ℕ → Fin (radix A n)), Save s u →
      Frame s u a (4*k) → u.reg 47=ticket s h j →
      ∃ t ≤ 86, ∃ z, Exec A X Y tape cmd u t z ∧ z.mem=u.mem ∧ OpMap.Fixed u z ∧
        Delivered n z R (F j)) :
    ∃ t ≤ 106*k+3, ∃ z, Exec A X Y w (emit cmd) s t z ∧ Save s z ∧
      Frame s z a (4*k) ∧ Packets z n a k R F := by
  let inv (i : ℕ) (v : Data) := Save s v ∧ Frame s v a (4*k) ∧ Packets v n a i R F
  let v := s.write (radix A n) 45 1
  have init : inv 0 v := by
    refine ⟨?_,fun _ _ => rfl,fun _ hi => by omega⟩
    intro i hi;simp only [v,Data.write,if_neg (show i≠45 by omega)]
  have body (i : ℕ) (hi : i<k) (u : Data) (tape : ℕ → Fin (radix A n))
      (idx : u.reg 45=1+i) (last : u.reg 43=1+k-1) (one : u.reg 1=1) (iu : inv i u) :
      ∃ t z, Exec A X Y tape (emitStep cmd) u t z ∧
        0 ≤ t ∧ t ≤ 103 ∧ z.reg 45=1+i ∧ z.reg 43=1+k-1 ∧ z.reg 1=1 ∧
        inv (i+1) (z.write (radix A n) 45 (1+i+1)) := by
    obtain ⟨su,mu,prev⟩ := iu
    unfold Apart at sep
    have eq : ticket u h i=ticket s h i := mu _ (by unfold addr;omega)
    obtain ⟨x,ex,mx,sx,x41⟩ := getTicket_run A X Y tape (su.base base)
      (by omega) (eq.trans_lt (fit i hi)) ((su 39 (by decide)).trans r39)
      ((su 48 (by decide)).trans r42) idx
    obtain ⟨t,ht,y,ey,my,sy,post⟩ := body_ok i hi x (dropTape tape 6)
      (fun j hj => (sx j (by omega)).trans (su j hj))
      (fun j hj => (congrFun mx j).trans (mu j hj)) (x41.trans eq)
    have st : OpMap.Fixed u y := fun j hj => (sy j hj).trans (sx j hj)
    have mm := my.trans mx
    obtain ⟨z,ez,sz,mz,pz⟩ := storePacket_run A X Y (dropTape (dropTape tape 6) t)
      (st.base (su.base base)) (by omega) (prev.move (fun _ _ _ => congrFun mm _)) post
      ((st 44 (by decide)).trans ((su 44 (by decide)).trans r44))
      ((st 45 (by decide)).trans idx)
    have sh : OpMap.Fixed u z := fun j hj => (sz j (by omega)).trans (st j hj)
    refine ⟨6+(t+11),z,.seq ex (.seq ey ez),by omega,by omega,(sh 45 (by decide)).trans idx,
      (sh 43 (by decide)).trans last,(sh 1 (by decide)).trans one,?_,?_,pz.move (fun _ _ _ => rfl)⟩
    · intro j hj
      simp only [Data.write,if_neg (show j≠45 by omega)]
      exact (sh j (by omega)).trans (su j hj)
    · intro j hj;exact (mz j (by unfold addr;omega)).trans ((congrFun mm _).trans (mu j hj))
  obtain ⟨t,z,ez,_,cost,_,_,_,post⟩ :=
    exec_range_bounds (cur:=45) (last:=43) (one:=1) (base:=1) (m:=k) A X Y
      (dropTape w 1) v (emitStep cmd) inv (fun _ => 0) (fun _ => 103)
      (by decide) (by decide) (by omega) (by omega) (Nat.mod_eq_of_lt (by omega))
      (by rw [init.1 43 (by decide),r43];omega)
      (init.1 1 (by decide) |>.trans base.2.1) init body
  rw [rangeCost_const] at cost
  exact ⟨1+t,by omega,z,.seq (.prim (.const 45 1)) ez,post⟩

structure Ready (n q r h k a : ℕ) (s : Data) : Prop where
  base : Base n s
  cfg : Config n r s
  batch : Batch.Addr n s
  code : s.reg 48=h
  len : s.reg 43=k
  dest : s.reg 44=a
  src : s.reg 55=q

theorem Ready.keep (old : Ready n q r h k a s) (st : Save s z) : Ready n q r h k a z := by
  obtain ⟨base,cfg,ad,w,x,y,t⟩ := old
  refine ⟨st.base base,?_,?_,(st _ (by decide)).trans w,(st _ (by decide)).trans x,
    (st _ (by decide)).trans y,(st _ (by decide)).trans t⟩
  · obtain ⟨a,b,c,d,e,f,g,h,i,j⟩ := cfg
    constructor <;> rw [st _ (by decide)] <;> assumption
  · obtain ⟨a,b,c,d⟩ := ad
    constructor <;> rw [st _ (by decide)] <;> assumption

theorem fill_run {o : Data} {F : ℕ → Fin (q+g) → ℤ}
    (rd : Ready n q (q+g) h k a s) (same : Same n o s)
    (lo : 20*n^5≤a) (hi : a+4*k<217*n^5) (sep : h+4*k≤a)
    (space : a+4*k+1<radix A n)
    (fit : ∀ j<k, ticket s h j < radix A n)
    (out : ∀ j<k, Handler A X Y o q R (ticket s h j) (F j) cmd) :
    ∃ t ≤ 106*k+3, ∃ z, Exec A X Y w (emit cmd) s t z ∧ Save s z ∧
      Frame s z a (4*k) ∧ Packets z n a k R F := by
  apply emitLong_run A X Y w rd.base (by omega) (by omega) (Or.inl sep) fit rd.cfg.two rd.code rd.len rd.dest
  intro j hj u tape su mu r47
  have ru := rd.keep su
  exact out j hj u tape (same.trans (fun i hi' => mu i (by omega))) ru.cfg ru.batch ru.base ru.src r47

set_option maxHeartbeats 1800000 in
theorem first_run {o : Data} {F : ℕ → Fin (q+g) → ℤ}
    (out : ∀ j ∈ Forest.kept l l' ρ m, Handler A X Y o q R j (F j) cmd)
    (same : Same n o s)
    (pairs : Pairs s b (Propose.enc n) l l' m)
    (room : WeightRoom n (q+g) (radix A n)) (space : h+48*n+2<radix A n)
    (sep : b+2*m<20*n^5) (lo : 20*n^5≤h) (hi : h+48*n+2<217*n^5)
    (base : Base n s) (r20 : s.reg 20=h) (r24 : s.reg 24=b) (r25 : s.reg 25=m)
    (r26 : s.reg 26=4*n) (r36 : s.reg 36=lightR n) (r49 : s.reg 49=q+g) (r55 : s.reg 55=q) :
    ∃ t ≤ 16*m+672*n^2+560*n+66, ∃ z, Exec A X Y w (compileLayer cmd) s t z ∧
      Stable s z 48 ∧ Frame s z h (32*n+1) ∧ ∃ k, Ready n q (q+g) h k (packetBase n h) z ∧
      z.mem (sizePtr n h)=k ∧ Built z h (Propose.enc n) (Forest.scan l l' ρ m) ρ m k univ ∧
      (∀ j<k, ticket z h j∈Forest.kept l l' ρ m) ∧
      Packets z n (packetBase n h) k R (fun j => F (ticket z h j)) := by
  obtain ⟨t,ht,u,eu,su,mu,u21,_,ord⟩ := compilePaths_run A X Y w ρ pairs
    (by omega) (by omega) (Or.inl (by omega)) base r20 r24 r25 r26
  have bu : Base n u := base_eq (k:=28) base (fun i hi => su i (by omega))
  let k := u.reg 22
  have bound : k≤4*n := ord.built.bound
  obtain ⟨v,ev,sv,mv,v48,v43,v44,size⟩ := prepLayer_run A X Y (dropTape w t) room
    (by omega) bu ((su 20 (by decide)).trans r20) u21 (k:=k) rfl bound
  have bv := base_eq (k:=48) bu (fun i hi => sv i (by omega))
  obtain ⟨x,ex,mx,sx,cfg,addrs,x43,x44⟩ := configure_run A X Y (dropTape (dropTape w t) 7)
    room bv ((sv 36 (by decide)).trans ((su 36 (by decide)).trans r36))
    ((sv 49 (by decide)).trans ((su 49 (by decide)).trans r49))
  have ordered : Built x h (Propose.enc n) (Forest.scan l l' ρ m) ρ m k univ :=
    ord.built.move (fun i _ hi => (congrFun mx i).trans (mv _ (by unfold sizePtr;unfold k at bound;omega)))
  have sameTicket (j : ℕ) (hj : j<k) : ticket x h j=ticket u h j :=
    (congrFun mx _).trans (mv _ (by unfold sizePtr addr;omega))

  have ready : Ready n q (q+g) h k (packetBase n h) x :=
    ⟨base_eq bv sx,cfg,addrs,(sx 48 (by decide)).trans v48,x43.trans v43,x44.trans v44,
      (sx 55 (by decide)).trans ((sv 55 (by decide)).trans ((su 55 (by decide)).trans r55))⟩
  have low : Same n o x := same.trans (by
    intro i hi'
    rw [mx,mv _ (by unfold sizePtr;omega),mu _ (by omega)])
  obtain ⟨u',hu',z,ez,sz,mz,pack⟩ := fill_run A X Y (dropTape (dropTape (dropTape w t) 7) 38)
    ready low (by unfold packetBase;omega) (by unfold packetBase;omega)
    (by unfold packetBase;omega) (by unfold packetBase;omega)
    (fun j hj => (ordered.ticket j hj).trans (by omega)) (R:=R) (F:=fun j => F (ticket x h j))
    (fun j hj => out _ (by rw [sameTicket j hj];exact ord.use j hj))
  have eq (j : ℕ) (hj : j<k) : ticket z h j=ticket x h j := mz _ (by unfold packetBase addr;omega)
  refine ⟨t+(7+(38+u')),by nlinarith,z,.seq eu (.seq ev (.seq ex ez)),?_,?_,k,ready.keep sz,?_,
    ordered.move (fun i _ hi => mz _ (by unfold packetBase;omega)),?_,?_⟩
  · intro i hi
    exact (sz i (by omega)).trans ((sx i (by omega)).trans ((sv i (by omega)).trans (su i (by omega))))
  · intro i hi;rw [mz _ (by unfold packetBase;omega),mx,mv _ (by unfold sizePtr;omega),mu _ (by omega)]
  · rw [mz _ (by unfold sizePtr packetBase;omega),mx,size]
  · intro j hj;rw [eq j hj,sameTicket j hj];exact ord.use j hj
  · intro j hj;dsimp only;rw [eq j hj];exact pack j hj

end XYSort.RAM.Gap.Dual
end

-- Solutions.DualLayers
section
namespace XYSort.RAM.Gap.Dual
open Finset Cross Signed MS UF OpMap
open scoped Classical
variable {n M K q h m k g : ℕ} {s z : Data} {tag : Fin M → Fin (matchingCount n)}
  {P Q : Fin M → IndexPair n} {D : HeavyData n M K} {T : RoundTape n}
  {σ : Fin q ≃ ↥(sources D T)} {e : Fin g → Fin M} {R : ℕ → Fin (q+g) → ℤ}
  {B : Batches tag P Q (lightR n) K} {hp : 0<n}
variable {b a j r : ℕ} {cmd : Cmd} {l l' : ℕ → Vertex n} {ρ : ℕ → MixedCoord n M K → ℤ}
variable (A : Program) (X Y : Fin n → ℝ) (w : ℕ → Fin (radix A n))
theorem shift_run (room : WeightRoom n (q+g) (radix A n)) (space : h+48*n+2<radix A n)
    (rd : Ready n q (q+g) h k (packetBase n h) s) :
    ∃ z, Exec A X Y w (straight shift) s 4 z ∧ z.mem=s.mem ∧ Stable s z 44 ∧
      Ready n q (q+g) h k (extra n h) z := by
  have hn := room.1
  let z := calculate A X Y w s shift
  have dest : z.reg 44=extra n h := by
    simp [z,shift,calculate,Prim.eval,Data.write,Op.eval,rd.base.1,rd.base.2.1,rd.dest,extra,packetBase,
      Nat.mod_eq_of_lt (by omega : 16<radix A n),Nat.mod_eq_of_lt (by omega : 16*n<radix A n),
      Nat.mod_eq_of_lt (by omega : h+16*n+16*n<radix A n),
      Nat.mod_eq_of_lt (by omega : h+16*n+16*n+1<radix A n)]
    omega
  refine ⟨z,straight_exec A X Y _ w s,rfl,?_,
    ⟨⟨rd.base.1,rd.base.2.1,rd.base.2.2⟩,?_,?_,rd.code,rd.len,dest,rd.src⟩⟩
  · intro j hj;simp only [z,shift,calculate,Prim.eval,Data.write,show j≠2 by omega,
      show j≠44 by omega,if_false]
  · exact ⟨rd.cfg.tab,rd.cfg.hint,rd.cfg.vars,rd.cfg.marks,rd.cfg.raw,rd.cfg.len,
      rd.cfg.off,rd.cfg.dbl,rd.cfg.two,rd.cfg.three⟩
  · exact ⟨rd.batch.xs,rd.batch.tags,rd.batch.dest,rd.batch.cells⟩

set_option maxHeartbeats 1800000 in
theorem compileBoth_run {o : Data}
    (out : ∀ j ∈ Forest.kept l l' ρ m, ∃ f₁ f₂ : Fin (q+g) → ℤ,
      ρ j ∘ slot σ e = f₁ + f₂ ∧
      Handler A X Y o q R j f₁ produce ∧ Handler A X Y o q R j f₂ extraLabel)
    (same : Same n o s)
    (pairs : Pairs s b (Propose.enc n) l l' m)
    (room : WeightRoom n (q+g) (radix A n)) (space : h+48*n+2<radix A n)
    (sep : b+2*m<20*n^5) (lo : 20*n^5≤h) (hi : h+48*n+2<217*n^5)
    (base : Base n s) (r20 : s.reg 20=h) (r24 : s.reg 24=b) (r25 : s.reg 25=m)
    (r26 : s.reg 26=4*n) (r36 : s.reg 36=lightR n) (r49 : s.reg 49=q+g) (r55 : s.reg 55=q) :
    ∃ t ≤ 16*m+672*n^2+984*n+73, ∃ z, Exec A X Y w compileBoth s t z ∧
      Stable s z 48 ∧ Frame s z h (48*n+1) ∧
      Double z h R (fun x => (Forest.scan l l' ρ m).pot x ∘ slot σ e) := by
  choose! f₁ f₂ sp us vs using out
  obtain ⟨t,ht,u,eu,su,mu,k,rd,sz,pr,use,pack⟩ :=
    first_run A X Y w us same pairs room space sep lo hi base r20 r24 r25 r26 r36 r49 r55
  have bound := pr.bound
  obtain ⟨v,ev,mv,sv,rv⟩ := shift_run A X Y (dropTape w t) room space rd
  have eq (j : ℕ) : ticket v h j=ticket u h j := congrFun mv _
  have low : Same n o v := same.trans (fun i hi' => (congrFun mv _).trans (mu _ (by omega)))
  obtain ⟨r,hr,z,ez,st,mz,second⟩ := fill_run A X Y (dropTape (dropTape w t) 4)
    rv low (by unfold extra;omega) (by unfold extra;omega)
    (by unfold extra;omega) (by unfold extra;omega)
    (fun j hj => by rw [eq];exact (pr.ticket j hj).trans (by omega))
    (R:=R) (F:=fun j => f₂ (ticket v h j)) (cmd:=extraLabel)
    (fun j hj => vs _ (by rw [eq];exact use j hj))
  have kept (i : ℕ) (h' : i≤h+32*n) : z.mem i=u.mem i :=
    (mz _ (by unfold extra;omega)).trans (congrFun mv _)
  have pr' := pr.move (z:=z) (fun i _ _ => kept _ (by omega))
  refine ⟨t+(4+r),by omega,z,.seq eu (.seq ev ez),?_,?_,
    _,_,_,_,rfl,?_,(kept _ (by unfold sizePtr;omega)).trans sz,pr'.reindex (slot σ e),
    _,_,pack.move (fun i _ hi' => kept _ (by unfold packetBase at hi';omega)),second,?_⟩
  · intro j hj;exact (st j (by omega)).trans ((sv j (by omega)).trans (su j hj))
  · intro i hi';rw [mz _ (by unfold extra;omega),mv,mu _ (by omega)]
  · intro x hx i
    have eq := (root_zero l l' ρ m x).2 (slot σ e i)
    have hx' : (Forest.scan l l' ρ m).name x=x := (mem_filter.mp hx).2
    rw [hx'] at eq
    exact eq
  · intro j hj
    have hit : ticket z h j=ticket u h j := kept _ (by unfold addr;omega)
    rw [hit,eq];exact sp _ (use j hj)

theorem compileAux_run {o : Data}
    (out : ∀ j ∈ Forest.kept l l' ρ m, Handler A X Y o q R j (ρ j ∘ slot σ e) auxLabel)
    (same : Same n o s)
    (pairs : Pairs s b (Propose.enc n) l l' m)
    (room : WeightRoom n (q+g) (radix A n)) (space : h+48*n+2<radix A n)
    (sep : b+2*m<20*n^5) (lo : 20*n^5≤h) (hi : h+48*n+2<217*n^5)
    (base : Base n s) (r20 : s.reg 20=h) (r24 : s.reg 24=b) (r25 : s.reg 25=m)
    (r26 : s.reg 26=4*n) (r36 : s.reg 36=lightR n) (r49 : s.reg 49=q+g) (r55 : s.reg 55=q) :
    ∃ t ≤ 16*m+672*n^2+560*n+66, ∃ z, Exec A X Y w (compileLayer auxLabel) s t z ∧
      Stable s z 48 ∧ Frame s z h (32*n+1) ∧
      Layer z h R (fun x => (Forest.scan l l' ρ m).pot x ∘ slot σ e) := by
  obtain ⟨t,ht,u,eu,su,mu,k,rd,sz,pr,use,pack⟩ :=
    first_run A X Y w (F:=fun j => ρ j ∘ slot σ e) out same pairs room space sep lo hi base
      r20 r24 r25 r26 r36 r49 r55
  refine ⟨t,ht,u,eu,su,mu,_,_,_,_,rfl,?_,sz,pr.reindex (slot σ e),pack⟩
  intro x hx i
  have eq := (root_zero l l' ρ m x).2 (slot σ e i)
  have hx' : (Forest.scan l l' ρ m).name x=x := (mem_filter.mp hx).2
  rw [hx'] at eq
  exact eq

end XYSort.RAM.Gap.Dual
end

-- Solutions.DualSetup
section
namespace XYSort.RAM.Gap.Dual
open Finset Cross Signed MS UF OpMap
open scoped Classical
variable {n M K q h m k g : ℕ} {s z : Data} {tag : Fin M → Fin (matchingCount n)}
  {P Q : Fin M → IndexPair n} {D : HeavyData n M K} {T : RoundTape n}
  {σ : Fin q ≃ ↥(sources D T)} {e : Fin g → Fin M} {R : ℕ → Fin (q+g) → ℤ}
  {B : Batches tag P Q (lightR n) K} {hp : 0<n}
def Stored (n M K r : ℕ) (s : Data) :=
  Base n s ∧ s.reg 49=r ∧ s.reg 50=lightR n ∧ s.reg 53=M ∧ s.reg 54=K

theorem Stored.keep {r : ℕ} (ok : Stored n M K r s) (h : Stable s z 48) : Stored n M K r z := by
  refine ⟨base_eq ok.1 h,?_⟩
  rw [h 49 (by decide),h 50 (by decide),h 53 (by decide),h 54 (by decide)]
  exact ok.2

def Meta (n M K q : ℕ) (s : Data) := s.mem (20*n^5)=K ∧ s.mem (20*n^5+1)=lightR n ∧
  s.mem (20*n^5+2)=q ∧ s.mem (20*n^5+3)=M

variable (A : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix A n))
theorem readMeta_run (room : CacheRoom n M K (q+g) (radix A n)) (info : Meta n M K q s)
    (base : Base n s) (r35 : s.reg 35=g) (ok : s.reg 38<radix A n) :
    ∃ z, Exec A X Y tape (straight readMeta) s 15 z ∧ Stable s z 55 ∧ z.mem=s.mem ∧
      Stored n M K (q+g) z ∧ z.reg 55=q ∧ z.reg 51=g ∧ z.reg 52=s.reg 38 := by
  obtain ⟨a,b,c,d,f,g',h,i,j,k,l,m,o⟩ := room.limit
  have v0 : n^2<radix A n := by omega
  have v1 : n^4<radix A n := by omega
  have v2 : n^5<radix A n := by omega
  have v3 : 20<radix A n := by omega
  have v4 : 20*n^5<radix A n := by omega
  have v5 : 20*n^5+1<radix A n := by omega
  have v6 : 20*n^5+2<radix A n := by omega
  have v7 : 20*n^5+3<radix A n := by omega
  have v8 : K<radix A n := by omega
  have v9 : q<radix A n := by omega
  have v10 : lightR n<radix A n := by omega
  have v11 : M<radix A n := by omega
  have v12 : q+g<radix A n := by omega
  have v13 : g<radix A n := by omega
  obtain ⟨h₁,h₂,h₃,h₄⟩ := info
  refine ⟨_,straight_exec A X Y _ tape s,?_,rfl,⟨⟨base.1,base.2.1,base.2.2⟩,?_⟩,?_⟩
  · intro w hw; simp only [readMeta,calculate,Prim.eval,Data.write,if_false,
      show w≠2 by omega,show w≠3 by omega,show w≠49 by omega,show w≠50 by omega,show w≠51 by omega,
      show w≠52 by omega,show w≠53 by omega,show w≠54 by omega,show w≠55 by omega]
  all_goals simp (config:={decide:=true}) only [readMeta,calculate,Prim.eval,Data.write,Op.eval,if_true,if_false,
    and_true,add_zero,show n*n=n^2 by ring,show n^2*n^2=n^4 by ring,
    show n^4*n=n^5 by ring,base.1,base.2.1,base.2.2,r35,h₁,h₂,h₃,h₄,
    Nat.mod_eq_of_lt v0,Nat.mod_eq_of_lt v1,Nat.mod_eq_of_lt v2,Nat.mod_eq_of_lt v3,
    Nat.mod_eq_of_lt v4,Nat.mod_eq_of_lt v5,Nat.mod_eq_of_lt v6,Nat.mod_eq_of_lt v7,
    Nat.mod_eq_of_lt v8,Nat.mod_eq_of_lt v9,Nat.mod_eq_of_lt v10,Nat.mod_eq_of_lt v11,
    Nat.mod_eq_of_lt v12,Nat.mod_eq_of_lt v13,Nat.mod_eq_of_lt ok]

theorem putMeta_run {d : ℕ} (room : CacheRoom n M K (q+g) (radix A n))
    (saved : Stored n M K (q+g) s) (r51 : s.reg 51=g) (r52 : s.reg 52=d) (ok : d<radix A n) :
    ∃ z, Exec A X Y tape (straight putMeta) s 3 z ∧ Stable s z 38 ∧ z.mem=s.mem ∧
      z.reg 34=M ∧ z.reg 35=g ∧ z.reg 38=d := by
  obtain ⟨a,b,c,f,h,i,j,_,_,l,_⟩ := room.limit
  refine ⟨_,straight_exec A X Y _ tape s,?_,rfl,?_⟩
  · intro w hw; simp only [putMeta,calculate,Prim.eval,Data.write,if_false,
      show w≠34 by omega,show w≠35 by omega,show w≠38 by omega]
  simp (config:={decide:=true}) only [putMeta,calculate,Prim.eval,Data.write,Op.eval,if_true,if_false,
    and_true,add_zero,saved.1.2.2,r51,r52,saved.2.2.2.1,Nat.mod_eq_of_lt ok,
    Nat.mod_eq_of_lt (by omega : M<radix A n),Nat.mod_eq_of_lt (by omega : g<radix A n)]

theorem setupLeft_run (room : CacheRoom n M K q (radix A n))
    (saved : Stored n M K q s) :
    ∃ z, Exec A X Y tape (straight setupAux) s 11 z ∧ Stable s z 48 ∧ z.mem=s.mem ∧
      z.reg 20=100*n^5 ∧ z.reg 24=15*n^5 ∧ z.reg 25=lightR n*K ∧
      z.reg 26=4*n ∧ z.reg 36=lightR n := by
  obtain ⟨a,b,c,d,f,g,h,i,j,k,l,m,o⟩ := room.limit
  have v0 : n^2<radix A n := by omega
  have v1 : n^4<radix A n := by omega
  have v2 : n^5<radix A n := by omega
  have v3 : 100<radix A n := by omega
  have v4 : 100*n^5<radix A n := by omega
  have v5 : 15<radix A n := by omega
  have v6 : 15*n^5<radix A n := by omega
  have v7 : lightR n*K<radix A n := by omega
  have v8 : 4<radix A n := by omega
  have v9 : 4*n<radix A n := by omega
  have v10 : lightR n<radix A n := by omega
  refine ⟨_,straight_exec A X Y _ tape s,?_,rfl,?_⟩
  · intro w hw; simp only [setupAux,calculate,Prim.eval,Data.write,if_false,
      show w≠2 by omega,show w≠3 by omega,show w≠20 by omega,show w≠24 by omega,show w≠25 by omega,show w≠26 by omega,show w≠36 by omega]
  obtain ⟨base,_,x50,x53,x54⟩ := saved
  simp (config:={decide:=true}) only [setupAux,calculate,Prim.eval,Data.write,Op.eval,if_true,if_false,
    and_true,add_zero,show n*n=n^2 by ring,show n^2*n^2=n^4 by ring,
    show n^4*n=n^5 by ring,base.1,base.2.2,x50,x54,
    Nat.mod_eq_of_lt v0,Nat.mod_eq_of_lt v1,Nat.mod_eq_of_lt v2,Nat.mod_eq_of_lt v3,Nat.mod_eq_of_lt v4,Nat.mod_eq_of_lt v5,Nat.mod_eq_of_lt v6,Nat.mod_eq_of_lt v7,Nat.mod_eq_of_lt v8,Nat.mod_eq_of_lt v9,Nat.mod_eq_of_lt v10]

theorem setupRight_run (room : CacheRoom n M K q (radix A n))
    (saved : Stored n M K q s) :
    ∃ z, Exec A X Y tape (straight setupMain) s 11 z ∧ Stable s z 48 ∧ z.mem=s.mem ∧
      z.reg 20=101*n^5 ∧ z.reg 24=10*n^5 ∧ z.reg 25=4*M ∧
      z.reg 26=4*n ∧ z.reg 36=lightR n := by
  obtain ⟨a,b,c,d,f,g,h,i,j,k,l,m,o⟩ := room.limit
  have v0 : n^2<radix A n := by omega
  have v1 : n^4<radix A n := by omega
  have v2 : n^5<radix A n := by omega
  have v3 : 101<radix A n := by omega
  have v4 : 101*n^5<radix A n := by omega
  have v5 : 10<radix A n := by omega
  have v6 : 10*n^5<radix A n := by omega
  have v7 : 4*M<radix A n := by omega
  have v8 : 4<radix A n := by omega
  have v9 : 4*n<radix A n := by omega
  have v10 : lightR n<radix A n := by omega
  refine ⟨_,straight_exec A X Y _ tape s,?_,rfl,?_⟩
  · intro w hw; simp only [setupMain,calculate,Prim.eval,Data.write,if_false,
      show w≠2 by omega,show w≠3 by omega,show w≠20 by omega,show w≠24 by omega,show w≠25 by omega,show w≠26 by omega,show w≠36 by omega]
  obtain ⟨base,_,x50,x53,x54⟩ := saved
  simp (config:={decide:=true}) only [setupMain,calculate,Prim.eval,Data.write,Op.eval,if_true,if_false,
    and_true,add_zero,show n*n=n^2 by ring,show n^2*n^2=n^4 by ring,
    show n^4*n=n^5 by ring,base.1,base.2.2,x50,x53,
    Nat.mod_eq_of_lt v0,Nat.mod_eq_of_lt v1,Nat.mod_eq_of_lt v2,Nat.mod_eq_of_lt v3,Nat.mod_eq_of_lt v4,Nat.mod_eq_of_lt v5,Nat.mod_eq_of_lt v6,Nat.mod_eq_of_lt v7,Nat.mod_eq_of_lt v8,Nat.mod_eq_of_lt v9,Nat.mod_eq_of_lt v10]

end XYSort.RAM.Gap.Dual
end

-- Solutions.DualStages
section
namespace XYSort.RAM.Gap.Dual
open Finset Cross Signed MS UF OpMap
open scoped Classical
variable {n M K q h m k g : ℕ} {s z : Data} {tag : Fin M → Fin (matchingCount n)}
  {P Q : Fin M → IndexPair n} {D : HeavyData n M K} {T : RoundTape n}
  {σ : Fin q ≃ ↥(sources D T)} {e : Fin g → Fin M} {R : ℕ → Fin (q+g) → ℤ}
  {B : Batches tag P Q (lightR n) K} {hp : 0<n}
def First (z : Data) (B : Batches tag P Q (lightR n) K) (D : HeavyData n M K)
    (T : RoundTape n) (e : Fin g → Fin M) :=
  ∃ F : Vertex n → Fin ((sources D T).card+g) → ℤ,
    Layer z (100*n^5) (bank _ (fun _ : Vertex n => 0)) F ∧
    ∀ [NeZero K], F=auxMap B (orderedSrc D T) e

variable (A : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix A n)) {u : Data}
set_option maxHeartbeats 1600000 in
theorem leftStage_run (room : CacheRoom n M K ((sources D T).card+g) (radix A n))
    (prep : Aux.Prepared s B D T hp) (sorted : Bins.ListAt s n e)
    (save : Stored n M K ((sources D T).card+g) u) (r55 : u.reg 55=(sources D T).card)
    (low : Same n s u) :
    ∃ t ≤ 1000*n^2, ∃ z, Exec A X Y tape leftStage u t z ∧
      Stable u z 48 ∧ Frame u z (100*n^5) (32*n+1) ∧ First z B D T e := by
  obtain ⟨a,b,c,d,f,r,h,i,j,k,l,m,o⟩ := room.limit
  obtain ⟨v,ev,kv,mv,v20,v24,v25,v26,v36⟩ := setupLeft_run A X Y tape room save
  have sv := save.keep kv
  have mem : Same n s v := low.trans (.of_mem mv)
  let R := bank ((sources D T).card+g) (fun _ : Vertex n => 0)
  have go (l r' : ℕ → Vertex n) (ρ : ℕ → MixedCoord n M K → ℤ)
      (out : ∀ j ∈ Forest.kept l r' ρ (lightR n*K),
        Handler A X Y s (sources D T).card R j (ρ j ∘ slot (orderedSrc D T) e) auxLabel)
      (pairs : UF.Pairs v (15*n^5) (Propose.enc n) l r' (lightR n*K))
      (eq : ∀ [NeZero K], (fun x => (Forest.scan l r' ρ (lightR n*K)).pot x ∘
        slot (orderedSrc D T) e)=auxMap B (orderedSrc D T) e) :
      ∃ t ≤ 1000*n^2, ∃ z, Exec A X Y tape leftStage u t z ∧
        Stable u z 48 ∧ Frame u z (100*n^5) (32*n+1) ∧ First z B D T e := by
    obtain ⟨t,ht,z,ez,kz,mz,layer⟩ :=
      compileAux_run A X Y (dropTape tape 11) out mem pairs room.wt (h:=100*n^5)
        (by omega) (by omega) (by omega) (by omega) sv.1 v20 v24 v25 v26 v36 sv.2.1
        ((kv 55 (by decide)).trans r55)
    exact ⟨11+t,by omega,z,.seq ev ez,fun j hj => (kz _ hj).trans (kv _ hj),
      fun j hj => (mz _ hj).trans (congrFun mv j),_,layer,eq⟩
  by_cases hK : K=0
  · let zero : ℕ → Vertex n := fun _ => (false,false,⟨0,hp⟩)
    refine go zero zero (fun _ => 0) ?_ ?_ ?_
    · intro j hj
      have := ((Forest.mem_kept _ _ _).mp hj).1
      simp [hK] at this
    · simp [UF.Pairs,hK]
    · intro inst; exact False.elim (NeZero.ne K hK)
  let : NeZero K := ⟨hK⟩

  have ok : Joint s (orderedSrc D T) e R := joint (fun _ : Vertex n => 0) prep.sources sorted
  refine go (Auxiliary.lhs B.auxEdges) (Auxiliary.rhs B.auxEdges) (Auxiliary.label B.gapUnit Batches.freshVar) ?_ ?_ (by intro; rfl)
  · intro j hj w τ same cfg _ base r55 r47
    obtain ⟨z,ez,mz,kz,p⟩ := auxLabel_run A X Y τ room base cfg
      (ok.move room.wt.1 room.batches room.rows same) r55 j
      ((Forest.mem_kept _ _ _).mp hj).1 r47 prep.out same
    exact ⟨29,by decide,z,ez,mz,kz,p⟩
  intro x hx
  rw [mem _ (by omega),mem _ (by omega)]
  exact prep.built.2.2.stage.pairs x hx

set_option maxHeartbeats 1600000 in
theorem rightStage_run (room : CacheRoom n M K ((sources D T).card+g) (radix A n))
    (prep : Aux.Prepared s B D T hp) (sorted : Bins.ListAt s n e)
    (save : Stored n M K ((sources D T).card+g) u) (r55 : u.reg 55=(sources D T).card)
    (choice : Propose.Chosen B D) (layer : First u B D T e)
    (low : Same n s u) :
    ∃ t ≤ 1000*n^2, ∃ z, Exec A X Y tape rightStage u t z ∧
      Stable u z 48 ∧ Frame u z (101*n^5) (48*n+1) ∧
      Compiled z tag P Q (fullMap tag P Q D T hp e) := by
  obtain ⟨a,b,c,d,f,r,h,i,j,k,l,m,o⟩ := room.limit
  obtain ⟨v,ev,kv,mv,v20,v24,v25,v26,v36⟩ := setupRight_run A X Y tape room save
  have sv := save.keep kv
  have mem : Same n s v := low.trans (.of_mem mv)
  obtain ⟨F,aux,agree⟩ := layer
  have sig := routed h prep.out prep.ready.1 prep.ready.2.1 choice
    (joint F prep.sources sorted) (by
      intro inst
      have aux := prep.built.2.2
      refine ⟨aux.stage.input,aux.mark,?_⟩
      intro x j
      rw [bank_aux,agree])
  have out := labelled A X Y room sig hp
  let p := proposals tag P Q D T
  have pairs : UF.Pairs v (10*n^5) (Propose.enc n) (left hp p) (right hp p) (4*M) := by
    intro x hx;rw [mem _ (by omega),mem _ (by omega)]
    exact prep.main.2.1 x hx
  obtain ⟨t,ht,z,ez,kz,mz,main⟩ :=
    compileBoth_run A X Y (dropTape tape 11) out mem pairs room.wt (h:=101*n^5)
      (by omega) (by omega) (by omega) (by omega) sv.1 v20 v24 v25 v26 v36 sv.2.1
      ((kv 55 (by decide)).trans r55)
  have fr : Frame u z (101*n^5) (48*n+1) := fun j hj => (mz _ hj).trans (congrFun mv j)
  exact ⟨11+t,by omega,z,.seq ev ez,fun j hj => (kz _ hj).trans (kv _ hj),fr,F,
    aux.move (fun i _ hi => fr i (by unfold sizePtr at hi;omega)),main⟩

end XYSort.RAM.Gap.Dual
end

-- Solutions.DualRecovered
section
namespace XYSort.RAM.Gap.Dual
open Finset Cross Signed MS UF OpMap Request
open scoped Classical
variable {n M K : ℕ} {s oldState : Data} {tag : Fin M → Fin (matchingCount n)}
  {P Q : Fin M → IndexPair n} {D : HeavyData n M K} {T : RoundTape n}
  {B : Batches tag P Q (lightR n) K} {hp : 0<n}
  {G J : Finset (Fin M)} {α : Fin M → Fin M → ℚ}
variable (A : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix A n))
set_option maxHeartbeats 2500000 in
theorem compile_recovered (old : Recovered A oldState B D T hp G J α)
    (hn : 5000≤n) (cap : n^6<radix A n) (hc : matchingCount n≤n)
    (hm : M≤n^2) (bounds : (sources D T).card+(G∪J).card≤6*n^2)
    (f : ∀ i, i<21*n^5 → s.mem i=oldState.mem i) (base : Base n s)
    (sorted : Bins.ListAt s n (Bins.enumTimes (G∪J)))
    (r35 : s.reg 35=(G∪J).card) (ok : s.reg 38<radix A n) :
    ∃ t ≤ 2001*n^2, ∃ z, Exec A X Y tape compile s t z ∧ Stable s z 55 ∧
      Frame s z (100*n^5) (2*n^5) ∧ z.reg 34=M ∧ z.reg 35=(G∪J).card ∧ z.reg 38=s.reg 38 ∧
      z.reg 55=(sources D T).card ∧ Compiled z tag P Q (fullMap tag P Q D T hp (Bins.enumTimes (G∪J))) := by
  obtain ⟨y,py,fy⟩ := old.prep
  have work : K*lightR n≤4*n^2 := py.out.work.trans (by omega)
  have hk := (Nat.le_mul_of_pos_right K (NeZero.pos _)).trans work
  have room : CacheRoom n M K ((sources D T).card+(G∪J).card) (radix A n) :=
    ⟨by omega,cap,hc,hm,by rw [mul_comm];exact work,hk,bounds⟩
  let shadow : Data := ⟨fun i =>
    if i=29 then lightR n*K else if i=31 then lightR n else if i=32 then sampleLength n
    else if i=33 then scales n else if i=34 then M else if i=35 then K else s.reg i,s.mem⟩
  have keep : OpMap.Retain n M K shadow :=
    ⟨⟨base.1,base.2.1,base.2.2⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have prep := prep_move room py keep (fun i hi => (f i (by omega)).trans (fy i hi))
  have listed : Bins.ListAt shadow n (Bins.enumTimes (G∪J)) :=
    ⟨sorted.sorted,sorted.times,sorted.inverse,sorted.absent⟩
  obtain ⟨a,b,c,d,f',r,h,i,j,k,l,m,o⟩ := room.limit
  have info : Meta n M K (sources D T).card s := by
    unfold Meta
    rw [f _ (by omega),f _ (by omega),f _ (by omega),f _ (by omega)]
    exact old.«meta»
  obtain ⟨x,ex,sx,mx,save,x55,x51,x52⟩ := readMeta_run A X Y tape room info base r35 ok
  have same : Same n shadow x := fun i _ => congrFun mx i
  obtain ⟨t,ht,u,eu,su,mu,layer⟩ :=
    leftStage_run A X Y (dropTape tape 15) room prep listed save x55 same
  have saved := save.keep su
  have low : Same n shadow u := fun j hj => (mu j (by omega)).trans (congrFun mx _)
  let τ := dropTape (dropTape tape 15) t
  obtain ⟨v,hv,y,ey,sy,my,compiled⟩ := rightStage_run A X Y τ room prep listed saved
    ((su 55 (by decide)).trans x55) old.chosen layer low
  have st : Stable x y 48 := fun i hi => (sy i hi).trans (su i hi)
  obtain ⟨z,ez,sz,mz,z34,z35,z38⟩ := putMeta_run A X Y (dropTape τ v) room (saved.keep sy)
    ((st 51 (by decide)).trans x51) ((st 52 (by decide)).trans x52) ok
  refine ⟨15+(t+(v+3)),by omega,z,.seq ex (.seq eu (.seq ey ez)),?_,?_,z34,z35,z38,
    (sz 55 (by decide)).trans ((st 55 (by decide)).trans x55),
    compiled.move (by omega) (fun i _ _ => congrFun mz _)⟩
  · intro i hi;exact (sz i (by omega)).trans ((st i (by omega)).trans (sx i hi))
  · intro i hi;rw [mz,my i (by omega),mu i (by omega),mx]

end XYSort.RAM.Gap.Dual
end

-- Solutions.GapColData
section
namespace XYSort.RAM.GCols
open MS Finset Cut BlockDraw
variable {n M m h q p : ℕ} {s z : Data}
def storage (n : ℕ) := 247*n^5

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

abbrev Id (m : ℕ) := Fin (m*2500)

def rank (i : Id m) : Fin m := ⟨i.val/2500,(Nat.div_lt_iff_lt_mul (by decide)).mpr i.isLt⟩

def turn (i : Id m) := i.val%2500

def flat (i : Fin m) (t : ℕ) := i.val*2500+t

theorem turn_lt (i : Id m) : turn i<digitRounds := Nat.mod_lt _ (by decide)

def hit (L : Guide m) (b x : ℕ) (i : Fin m) (t : ℕ) :=
  L.block i=b ∧ L.col i t=x

instance (L : Guide m) (b x : ℕ) (i : Fin m) (t : ℕ) : Decidable (hit L b x i t) :=
  inferInstanceAs (Decidable (_ ∧ _))

def weight (L : Guide m) (b x : ℕ) (i : Fin m) (k : ℕ) :=
  ((range digitRounds).filter fun t => flat i t<k ∧ hit L b x i t).card

theorem weight_bound (L : Guide m) (b x : ℕ) (i : Fin m) (k : ℕ) :
    weight L b x i k ≤ 2500 :=
  (card_filter_le _ _).trans_eq (card_range _)

theorem weight_zero (L : Guide m) (b x : ℕ) (i : Fin m) : weight L b x i 0=0 := by
  simp [weight]

theorem weight_step (L : Guide m) (b x : ℕ) (i : Fin m) (j : Id m) :
    weight L b x i (j.val+1)=
      if i=rank j ∧ hit L b x (rank j) (turn j) then weight L b x i j.val+1 else weight L b x i j.val := by
  have eq (t) (ht : t<digitRounds) : flat i t=j.val ↔ i=rank j ∧ t=turn j := by
    unfold digitRounds at ht
    simp only [flat,rank,turn,Fin.ext_iff];omega
  have ht := turn_lt j
  unfold weight
  generalize hu : digitRounds=u at eq ht ⊢
  let S := fun k => (range u).filter fun t => flat i t<k ∧ hit L b x i t
  change (S _).card=if _ then (S _).card+1 else (S _).card
  split
  next pos =>
    obtain ⟨hi,h⟩ := pos
    rw [←hi] at h
    have e := (eq _ ht).mpr ⟨hi,rfl⟩
    have hS : S (j.val+1)=insert (turn j) (S j.val) := by
      ext t
      by_cases he : t=turn j
      · subst t; simp [S,ht,e,h]
      by_cases lt : t<u
      · have ne : flat i t≠j.val := fun a => he ((eq t lt).mp a).2
        simp [S,he,show flat i t≤j.val ↔ flat i t<j.val by omega]
      · simp [S,lt,he]
    rw [hS,card_insert_of_notMem (by simp [S,e])]
  next neg =>
    apply congrArg Finset.card
    ext t
    simp only [S,mem_filter,mem_range]
    constructor
    · rintro ⟨lt,le,h⟩
      have ne : flat i t≠j.val := by
        intro e
        obtain ⟨rfl,rfl⟩ := (eq _ lt).mp e
        exact neg ⟨rfl,h⟩
      exact ⟨lt,by omega,h⟩
    · exact fun ⟨l,v,h⟩ => ⟨l,by omega,h⟩

end XYSort.RAM.GCols
end

-- Solutions.GapColSelect
section
namespace XYSort.RAM.GCols
open MS Cut Finset
variable {n M m q p R b x : ℕ} {s z : Data} {L : Guide m}
structure Pins (s : Data) (n q m p b x : ℕ) : Prop where
  base : Base n s
  mod : s.reg 60=p
  total : s.reg 61=q+m
  vec : s.reg 62=storage n
  dest : s.reg 63=storage n
  left : s.reg 64=q
  right : s.reg 65=m
  blk : s.reg 66=b
  col : s.reg 67=x
  width : s.reg 68=m*2500

structure Config (s : Data) (n q m p b x : ℕ) : Prop extends Pins s n q m p b x where
  records : s.reg 22=219*n^5
  bins : s.reg 23=220*n^5
  blocks : s.reg 24=243*n^5
  shift : s.reg 25=30*n^5
  count : s.reg 26=2500
  start : s.reg 27=storage n+q

theorem Pins.move (r : Pins s n q m p b x) (st : Stable s z 57) : Pins z n q m p b x :=
  ⟨⟨(st _ (by decide)).trans r.base.1,(st _ (by decide)).trans r.base.2.1,
    (st _ (by decide)).trans r.base.2.2⟩,(st _ (by decide)).trans r.mod,
    (st _ (by decide)).trans r.total,
    (st _ (by decide)).trans r.vec,
    (st _ (by decide)).trans r.dest,
    (st _ (by decide)).trans r.left,
    (st _ (by decide)).trans r.right,
    (st _ (by decide)).trans r.blk,
    (st _ (by decide)).trans r.col,
    (st _ (by decide)).trans r.width⟩

theorem Config.move (r : Config s n q m p b x) (st : Stable s z 21) : Config z n q m p b x :=
  ⟨r.toPins.move (fun _ h => st _ (by omega)),(st _ (by decide)).trans r.records,
    (st _ (by decide)).trans r.bins,
    (st _ (by decide)).trans r.blocks,
    (st _ (by decide)).trans r.shift,
    (st _ (by decide)).trans r.count,
    (st _ (by decide)).trans r.start⟩

variable (A : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix A n))
set_option maxHeartbeats 900000 in
theorem prepare_run (sp : Space n m q p (radix A n)) (r : Pins s n q m p b x) :
    ∃ z, Exec A X Y tape (straight prepare) s 13 z ∧ Stable s z 57 ∧ z.mem=s.mem ∧ Config z n q m p b x := by
  obtain ⟨_,_,_,_,_,_,_,_⟩ := sp
  have f (x : ℕ) (h : x≤2500) : x<radix A n := by omega
  have g (x : ℕ) (h : x<300) : x*n^5<radix A n :=
    (Nat.mul_le_mul_right (n^5) h.le).trans_lt (by omega)
  have f1 : n^2<radix A n := by omega
  have f2 : n^4<radix A n := by omega
  have f3 : n^5<radix A n := by omega
  have f4 : storage n+q<radix A n := by unfold storage;omega
  let z := calculate A X Y tape s prepare
  have st : Stable s z 57 := by
    intro j hj
    simp only [z,prepare,calculate,Prim.eval,Data.write,if_false,
      show j≠3 by omega,show j≠22 by omega,show j≠23 by omega,show j≠24 by omega,show j≠25 by omega,show j≠26 by omega,show j≠27 by omega]
  refine ⟨z,straight_exec A X Y prepare tape s,st,rfl,r.move st,?_,?_,?_,?_,?_,?_⟩
  all_goals
    simp (config:={decide:=true}) only [z,prepare,calculate,Prim.eval,Data.write,Op.eval,if_true,if_false,
      r.base.1,r.vec,r.left,show n*n=n^2 by ring,show n^2*n^2=n^4 by ring,show n^4*n=n^5 by ring,
      Nat.mod_eq_of_lt f1,Nat.mod_eq_of_lt f2,Nat.mod_eq_of_lt f3,Nat.mod_eq_of_lt f4,
      Nat.mod_eq_of_lt (f 219 (by decide)),Nat.mod_eq_of_lt (g 219 (by decide)),
      Nat.mod_eq_of_lt (f 220 (by decide)),Nat.mod_eq_of_lt (g 220 (by decide)),
      Nat.mod_eq_of_lt (f 243 (by decide)),Nat.mod_eq_of_lt (g 243 (by decide)),
      Nat.mod_eq_of_lt (f 30 (by decide)),Nat.mod_eq_of_lt (g 30 (by decide)),
      Nat.mod_eq_of_lt (f 2500 (by decide))]

set_option maxHeartbeats 1800000 in
theorem read_run (sp : Space n m q p (radix A n)) (r : Config s n q m p b x)
    (loc : Located n s L) (j : Id m) (idx : s.reg 2=1+j.val) :
    ∃ z, Exec A X Y tape (straight read) s 17 z ∧ Stable s z 21 ∧ z.mem=s.mem ∧ z.reg 2=1+j.val ∧
      z.reg 6=L.col (rank j) (turn j)+1 ∧ z.reg 7=L.block (rank j) ∧
      z.reg 8=storage n+q+(rank j).val := by
  let i := rank j
  let t := turn j
  have lt : t<digitRounds := turn_lt j
  have rg := record_range sp i t lt
  have rh := record_range sp (L.repr i t) t lt
  have hb := loc.bin i
  have hu := loc.block i
  have hc := loc.col i t lt
  obtain ⟨_,_,_,_,_,_,_,_⟩ := sp
  have td : t<2500 := lt
  have f1 : j.val<radix A n := by omega
  have f2 : i.val<radix A n := by omega
  have f3 : t<radix A n := by omega
  have f4 : 2<radix A n := by omega
  have f5 : 2+t<radix A n := by omega
  have f6 : 219*n^5+i.val<radix A n := by omega
  have f7 : Bins.record n i.val<radix A n := by omega
  have f8 : Bins.record n i.val+(2+t)<radix A n := by omega
  have f9 : Bins.record n (L.repr i t).val<radix A n := by omega
  have f10 : Bins.record n (L.repr i t).val+(2+t)<radix A n := by omega
  have f11 : Columns.repAddress n (L.repr i t).val t<radix A n := by unfold Columns.repAddress;omega
  have f12 : L.col i t+1<radix A n := by omega
  have f13 : 220*n^5+i.val<radix A n := by omega
  have f14 : L.bin i<radix A n := by omega
  have f15 : 243*n^5+L.bin i<radix A n := by omega
  have f16 : L.block i<radix A n := by omega
  have f17 : storage n+q+i.val<radix A n := by unfold storage;omega
  have ea : 30*n^5+(Bins.record n (L.repr i t).val+(2+t))=Columns.repAddress n (L.repr i t).val t := rfl
  refine ⟨_,straight_exec A X Y read tape s,?_,rfl,idx,?_,?_,?_⟩
  · intro k hk
    simp only [read,calculate,Prim.eval,Data.write,if_false,
      show k≠3 by omega,show k≠4 by omega,show k≠5 by omega,show k≠6 by omega,show k≠7 by omega,show k≠8 by omega]
  all_goals
    simp (config:={decide:=true}) only [read,calculate,Prim.eval,Data.write,Op.eval,if_true,if_false,
      r.records,r.bins,r.blocks,r.shift,r.count,r.start,idx,r.base.2.1,dec f1,
      show j.val/2500=i.val from rfl,show j.val%2500=t from rfl,loc.record i,loc.ptr i t lt,ea,
      loc.num i t lt,loc.bins i,loc.id i,
      Nat.mod_eq_of_lt f2,Nat.mod_eq_of_lt f3,Nat.mod_eq_of_lt f4,Nat.mod_eq_of_lt f5,Nat.mod_eq_of_lt f6,Nat.mod_eq_of_lt f7,Nat.mod_eq_of_lt f8,Nat.mod_eq_of_lt f9,Nat.mod_eq_of_lt f10,Nat.mod_eq_of_lt f11,Nat.mod_eq_of_lt f12,Nat.mod_eq_of_lt f13,Nat.mod_eq_of_lt f14,Nat.mod_eq_of_lt f15,Nat.mod_eq_of_lt f16,Nat.mod_eq_of_lt f17] <;> rfl

end XYSort.RAM.GCols
end

-- Solutions.GapColMatch
section
namespace XYSort.RAM.GCols
open MS Cut
variable {n m q p b x : ℕ} {s z : Data} {L : Guide m}
structure Weights (s : Data) (n q b x : ℕ) (L : Guide m) (k : ℕ) (a : ℕ → ℕ) : Prop where
  frame : ∀ i, i<storage n ∨ storage n+(q+m)≤ i → a i=s.mem i
  zeros : ∀ i<q, a (storage n+i)=0
  counts : ∀ i, a (storage n+q+i.val)=weight L b x i k

theorem Weights.skip (j : Id m) (old : Weights s n q b x L j.val z.mem)
    (h : ¬ hit L b x (rank j) (turn j)) : Weights s n q b x L (j.val+1) z.mem := by
  refine ⟨old.frame,old.zeros,?_⟩
  intro i
  rw [old.counts,weight_step,if_neg (fun g => h g.2)]

theorem Weights.inc {a : ℕ → ℕ} (j : Id m) (old : Weights s n q b x L j.val z.mem)
    (h : hit L b x (rank j) (turn j))
    (wr : ∀ i, a i=if i=storage n+q+(rank j).val then weight L b x (rank j) j.val+1 else z.mem i) :
    Weights s n q b x L (j.val+1) a := by
  refine ⟨?_,?_,?_⟩
  · intro i hi;rw [wr,if_neg (by omega),old.frame _ hi]
  · intro i hi;rw [wr,if_neg (by omega),old.zeros _ hi]
  · intro i;rw [wr,weight_step]
    by_cases e : i=rank j
    · subst i;rw [if_pos rfl,if_pos ⟨rfl,h⟩]
    · have ne := mt Fin.ext e
      rw [if_neg (by omega),if_neg (fun g => e g.1),old.counts]

variable (A : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix A n))
set_option maxHeartbeats 1100000 in
theorem test_run (sp : Space n m q p (radix A n)) (r : Config z n q m p b x)
    (loc : Located n z L) (hb : b<n^2) (hx : x<n^2) (j : Id m) (idx : z.reg 2=1+j.val)
    (r6 : z.reg 6=L.col (rank j) (turn j)+1) (r7 : z.reg 7=L.block (rank j))
    (r8 : z.reg 8=storage n+q+(rank j).val) (old : Weights s n q b x L j.val z.mem) :
    ∃ u≤8, ∃ v, Exec A X Y tape test z u v ∧ Stable z v 21 ∧ v.reg 2=1+j.val ∧
      Weights s n q b x L (j.val+1) v.mem := by
  let y := L.col (rank j) (turn j)
  let d := L.block (rank j)
  have hy : y<n^2 := loc.col _ _ (turn_lt _)
  have hd : d<n^2 := loc.block _
  obtain ⟨_,_,_,_,_,_,_,_⟩ := sp
  have f1 : x+1<radix A n := by omega
  have f2 : y+1<radix A n := by omega
  have f3 : b<radix A n := by omega
  have f4 : d<radix A n := by omega
  let a := calculate A X Y tape z testOps
  have ea : Exec A X Y tape (straight testOps) z 3 a := straight_exec A X Y _ tape _
  have sa : Stable z a 21 := by
    intro i hi
    simp only [a,testOps,calculate,Prim.eval,Data.write,if_false,show i≠3 by omega,show i≠6 by omega,show i≠7 by omega]
  have hz : a.reg 9=0 := r.base.2.2
  have cy : a.reg 6=0 ↔ y=x := by
    change (z.reg 6+radix A n-((z.reg 67+z.reg 1)%radix A n))%radix A n=0 ↔ y=x
    rw [r6,r.col,r.base.2.1,Nat.mod_eq_of_lt f1,PJ.diff_zero f2 f1,Nat.add_right_cancel_iff]
  have db : a.reg 7=0 ↔ d=b := by
    change (z.reg 7+radix A n-z.reg 66)%radix A n=0 ↔ d=b
    rw [r7,r.blk,PJ.diff_zero f4 f3]
  by_cases col : y=x
  · have pos := cy.mpr col
    by_cases blk : d=b
    · have hit := db.mpr blk
      let v := calculate A X Y (dropTape (dropTape (dropTape tape 3) 1) 1) a bump
      have fit := weight_bound L b x (rank j) j.val
      have f5 : weight L b x (rank j) j.val < radix A n := by omega
      have f6 : weight L b x (rank j) j.val+1 < radix A n := by omega
      have ma : a.mem=z.mem := rfl
      have ra : a.reg 8=storage n+q+(rank j).val := r8
      have one : a.reg 1=1 := r.base.2.1
      refine ⟨8,by decide,v,.seq ea (.ifTrue (by omega) (.ifTrue (by omega) (straight_exec A X Y bump _ a))),
        ?_,idx,old.inc j ⟨blk,col⟩ ?_⟩
      · intro i hi
        simp only [v,bump,calculate,Prim.eval,Data.write,Data.store,if_false,show i≠3 by omega]
        exact sa i hi
      · intro i
        simp (config:={decide:=true}) only [v,bump,calculate,Prim.eval,Data.write,Data.store,Op.eval,
          if_true,if_false,ra,one,ma,old.counts,Nat.mod_eq_of_lt f5,Nat.mod_eq_of_lt f6]
    · have := mt db.mp blk
      exact ⟨6,by decide,a,.seq ea (.ifTrue (by omega) (.ifFalse (by omega) .skip)),sa,idx,
        old.skip j (fun h => blk h.1)⟩
  · have := mt cy.mp col
    exact ⟨5,by decide,a,.seq ea (.ifFalse (by omega) .skip),sa,idx,old.skip j (fun h => col h.2)⟩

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

-- Solutions.GapColIndicate
section
namespace XYSort.RAM.GCols
open MS Cut Finset
variable {n m q p b x M : ℕ} {s z : Data} {L : Guide m}
def Erased (s : Data) (n : ℕ) (k : ℕ) (a : ℕ → ℕ) :=
  (∀ j, j<storage n ∨ storage n+k≤j → a j=s.mem j) ∧
    ∀ j<k, a (storage n+j)=0

noncomputable def vector (L : Guide m) (q p b x : ℕ) (j : Fin (q+m)) : ZMod p :=
  if h : j.val<q then 0 else (weight L b x ⟨j.val-q,by omega⟩ (m*2500) : ℕ)

theorem Weights.full [NeZero p] (hp : 2500<p) (h : Weights s n q b x L (m*2500) z.mem) :
    PJ.Vector z (storage n) (vector L q p b x) := by
  intro j
  unfold vector
  split
  next lt => rw [h.zeros _ lt,ZMod.val_zero]
  next ge =>
    let i : Fin m := ⟨j.val-q,by omega⟩
    have eq : storage n+j.val=storage n+q+i.val := by dsimp [i];omega
    rw [eq,h.counts,ZMod.val_natCast,Nat.mod_eq_of_lt ((weight_bound _ _ _ _ _).trans_lt hp)]

variable (A : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix A n))
set_option maxHeartbeats 700000 in
theorem erase_run (sp : Space n m q p (radix A n)) (r : Pins s n q m p b x) :
    ∃ t≤6*(q+m)+3, ∃ z, Exec A X Y tape erase s t z ∧ Stable s z 21 ∧ Erased s n (q+m) z.mem := by
  obtain ⟨_,_,_,_,_,_,_,_⟩ := sp
  refine each_stable A X Y tape (straight eraseOps) 3 r.base r.total (by decide) (by omega)
    (Erased s n) ⟨fun _ _ => rfl,by intros;omega⟩ ?_
  intro i hi a w st idx old
  have base := r.move (fun _ hj => st _ (by omega))
  have fit : storage n+i<radix A n := by unfold storage;omega
  let z := calculate A X Y w a eraseOps
  have wr (j) : z.mem j=if j=storage n+i then 0 else a.mem j := by
    simp (config:={decide:=true}) only [z,eraseOps,calculate,Prim.eval,Data.write,Data.store,Op.eval,
      if_true,if_false,idx,base.base.2.1,base.base.2.2,base.vec,
      dec (show i<radix A n by omega),Nat.mod_eq_of_lt fit]
  refine ⟨3,by decide,z,straight_exec A X Y eraseOps w a,?_,idx,?_,?_⟩
  · intro j hj
    simp only [z,eraseOps,calculate,Prim.eval,Data.write,Data.store,if_false,show j≠3 by omega]
  · intro j hj;rw [wr,if_neg (by omega),old.1 _ (by omega)]
  · intro j hj;rw [wr];split
    · rfl
    · exact old.2 _ (by omega)

set_option maxHeartbeats 1000000 in
theorem indicate_run [NeZero p] (sp : Space n m q p (radix A n)) (hp : 2500<p)
    (r : Pins s n q m p b x) (loc : Located n s L) (hb : b<n^2) (hx : x<n^2) :
    ∃ t≤1000000*n, ∃ z, Exec A X Y tape indicate s t z ∧ Stable s z 57 ∧
      Frame s z (storage n) (q+m) ∧ PJ.Vector z (storage n) (vector L q p b x) := by
  obtain ⟨v,ev,sv,mv,rv⟩ := prepare_run A X Y tape sp r
  obtain ⟨u,hu,a,ea,sa,clr⟩ := erase_run A X Y (dropTape tape 13) sp rv.toPins
  have ra := rv.move sa
  have start : Weights s n q b x L 0 a.mem := by
    refine ⟨fun i hi => (clr.1 _ hi).trans (congrFun mv i),fun i hi => clr.2 _ (by omega),?_⟩
    intro i; rw [Nat.add_assoc,clr.2 _ (by omega),weight_zero]
  have space : 1+m*2500<radix A n := by obtain ⟨_,_,_,_,_,_,_,_⟩ := sp;omega
  obtain ⟨t,ht,z,ez,sz,out⟩ := each_stable A X Y (dropTape (dropTape tape 13) u) check 25
    ra.base ra.width (by decide) space (Weights s n q b x L) start (by
      intro j hj a w h idx old
      have rc := ra.move h
      have lc : Located n a L := loc.move sp (fun i lo hi => old.frame _ (by unfold storage;omega))
      obtain ⟨v,ev,sv,mv,iv,r6,r7,r8⟩ := read_run A X Y w sp rc lc ⟨j,hj⟩ idx
      obtain ⟨t,ht,d,ed,sd,id,od⟩ := test_run A X Y (dropTape w 17) sp (rc.move sv)
        (lc.move sp (fun _ _ _ => congrFun mv _)) hb hx ⟨j,hj⟩ iv r6 r7 r8
        (s:=s) (by rw [mv];exact old)
      exact ⟨17+t,by omega,d,.seq ev ed,fun i hi => (sd _ hi).trans (sv _ hi),id,od⟩)
  refine ⟨13+(u+t),?_,z,.seq ev (.seq ea ez),?_,out.frame,out.full hp⟩
  · have := sp.lim;have := sp.hn;omega
  · intro i hi; rw [sz _ (by omega),sa _ (by omega),sv _ hi]

open Gap Cross Signed
variable {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
  {G : Vertex n → Fin (q+m) → ℤ}
set_option maxHeartbeats 900000 in
theorem project_run [NeZero p] (sp : Space n m q p (radix A n)) (hp : 2500<p)
    (cap : n^6<radix A n) (r : Pins s n q m p b x) (loc : Located n s L)
    (hb : b<n^2) (hx : x<n^2) (c : Dual.Compiled s tag P Q G) :
    ∃ t≤1100000*n, ∃ z, Exec A X Y tape project s t z ∧ Stable s z 57 ∧
      Dual.Compiled z tag P Q G ∧ PJ.Protected n s z (storage n) (q+m+2*n) ∧
      PJ.Values z (storage n) (OpMap.output G) (vector L q p b x) := by
  obtain ⟨t,ht,v,ev,sv,mv,vec⟩ := indicate_run A X Y tape sp hp r loc hb hx
  have rv := r.move sv
  obtain ⟨_,_,_,_,_,_,_,_⟩ := sp
  have cv : Dual.Compiled v tag P Q G :=
    c.move (by omega) (fun _ _ _ => mv _ (by unfold storage;omega))
  obtain ⟨u,hu,z,ez,sz,cz,mz,vals⟩ :=
    Dual.forward_run A X Y tag P Q G (by omega) (by omega) cap p (by omega) (vector L q p b x)
      (storage n) (storage n) (dropTape tape t) v rv.base cv
      (by unfold storage;omega) (by unfold storage;omega)
      (by unfold storage;omega) (by unfold storage;omega) rv.mod rv.total rv.vec rv.dest vec
  refine ⟨t+u,by unfold Dual.cost at hu;omega,z,.seq ev ez,fun i hi => (sz _ hi).trans (sv _ hi),cz,?_,vals⟩
  exact fun j hj dj => (mz _ hj (by omega)).trans (mv _ (by omega))

end XYSort.RAM.GCols
end

-- Solutions.GapColEval
section
namespace XYSort.RAM.GCols
open PJ
open XYSort.Signed MS Pivot.Project Matrix Finset
variable {n M q p a : ℕ} [NeZero p] {Φ : Input n → Fin q → ℤ}
  {P Q : Fin M → IndexPair n}
def pairValue (v : Vec q (ZMod p)) (Φ : Input n → Fin q → ℤ) (h : IndexPair n) :=
  UF.dotMod v (Φ (false,h.1)) + UF.dotMod v (Φ (true,h.2))

theorem dot_row (v : Vec q (ZMod p)) (t : Fin M) :
    UF.dotMod v (Row P Q Φ t) =
      pairValue v Φ (P t) - pairValue v Φ (Q t) := by
  simp only [UF.dotMod,Row,Pi.sub_apply,Pi.add_apply,Int.cast_sub,Int.cast_add,
    sub_mul,add_mul,sum_sub_distrib,sum_add_distrib,pairValue]

variable (U : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n)) (s : Data)
theorem pair_run {src : ℕ} (h : IndexPair n) (v : Vec q (ZMod p)) (hi : 16≤src)
    (base : Base n s) (fit : a+2*n<radix U n) (space : 2*p<radix U n)
    (ra : s.reg 62=a) (rp : s.reg 60=p) (rh : s.reg src=(indexCell n h).val)
    (vals : Values s a Φ v) :
    ∃ z, Exec U X Y tape (straight (pairOps src)) s 9 z ∧ z.mem=s.mem ∧
      (∀ j, j≠4 → j≠5 → z.reg j=s.reg j) ∧ z.reg 4=(pairValue v Φ h).val := by
  obtain ⟨div,rem⟩ := indexCell_decode h
  let x := UF.dotMod v (Φ (false,h.1))
  let y := UF.dotMod v (Φ (true,h.2))
  have vx : s.mem (a+h.1.val)=x.val := by simpa [idx,x] using vals (false,h.1)
  have vy : s.mem (a+(n+h.2.val))=y.val := vals (true,h.2)
  have lx := ZMod.val_lt x
  have ly := ZMod.val_lt y
  refine ⟨_,straight_exec U X Y (pairOps src) tape s,rfl,?_,?_⟩
  · intro j j4 j5
    simp only [pairOps,calculate,Prim.eval,Data.write,if_neg j4,if_neg j5]
  · change _=(x+y).val
    simp (config := {decide:=true}) only [pairOps,calculate,Prim.eval,Data.write,Op.eval,
      if_true,if_false,rp,ra,rh,base.1,show src≠4 by omega,div,rem,vx,vy,
      Nat.mod_eq_of_lt (show h.1.val<radix U n by omega),
      Nat.mod_eq_of_lt (show h.2.val<radix U n by omega),
      Nat.mod_eq_of_lt (show a+h.1.val<radix U n by omega),
      Nat.mod_eq_of_lt (show n+h.2.val<radix U n by omega),
      Nat.mod_eq_of_lt (show a+(n+h.2.val)<radix U n by omega),
      Nat.mod_eq_of_lt (show x.val<radix U n by omega),
      Nat.mod_eq_of_lt (show y.val<radix U n by omega),
      Nat.mod_eq_of_lt (show x.val+y.val<radix U n by omega),
      Nat.mod_eq_of_lt (show (x.val+y.val)%p<radix U n by
        have := Nat.mod_lt (x.val+y.val) (NeZero.pos p);omega),ZMod.val_add]

set_option maxHeartbeats 900000 in
theorem eval_run (v : Vec q (ZMod p)) (j : Fin M)
    (base : Base n s) (fit : a+2*n<radix U n) (space : 2*p<radix U n)
    (ra : s.reg 62=a) (rp : s.reg 60=p)
    (r16 : s.reg 16=(indexCell n (P j)).val) (r17 : s.reg 17=(indexCell n (Q j)).val)
    (vals : Values s a Φ v) :
    ∃ z, Exec U X Y tape evaluate s 22 z ∧ z.mem=s.mem ∧ Stable s z 57 ∧
      z.reg 6=(UF.dotMod v (Row P Q Φ j)).val := by
  obtain ⟨u,eu,mu,su,lu⟩ := pair_run U X Y tape s (P j) v (by decide) base fit space ra rp r16 vals
  let t := u.write (radix U n) 6 (u.reg 4+u.reg 9)
  have et : Exec U X Y (dropTape tape 9) (.bin 6 .add 4 9) u 1 t := .prim _
  have st (i) (h : i≠4 ∧ i≠5 ∧ i≠6) : t.reg i=s.reg i := by
    simp only [t,Data.write,if_neg h.2.2];exact su _ h.1 h.2.1
  have bt : Base n t := ⟨(st _ (by decide)).trans base.1,(st _ (by decide)).trans base.2.1,
    (st _ (by decide)).trans base.2.2⟩
  have mt : t.mem=s.mem := mu
  have val : Values t a Φ v := fun i => (congrFun mt _).trans (vals _)
  let w := dropTape (dropTape tape 9) 1
  obtain ⟨d,ed,md,sd,ld⟩ := pair_run U X Y w t (Q j) v (by decide) bt fit space
    ((st _ (by decide)).trans ra) ((st _ (by decide)).trans rp) ((st _ (by decide)).trans r17) val
  let l := pairValue v Φ (P j)
  let r := pairValue v Φ (Q j)
  have low := l.val_lt
  have high := r.val_lt
  have ld' : d.reg 4=r.val := ld
  have ll : d.reg 6=l.val := by
    rw [sd _ (by decide) (by decide)]
    change (u.reg 4+u.reg 9)%_=_
    rw [su 9 (by decide) (by decide),base.2.2,add_zero,lu]
    exact Nat.mod_eq_of_lt (low.trans (by omega))
  have dp := (sd 60 (by decide) (by decide)).trans ((st _ (by decide)).trans rp)
  let ops : List Prim := [.bin 6 .add 6 60,.bin 6 .sub 6 4,.bin 6 .rem 6 60]
  let z := calculate U X Y (dropTape w 9) d ops
  refine ⟨z,.seq eu (.seq et (.seq ed (straight_exec U X Y ops _ d))),md.trans mt,?_,?_⟩
  · intro i hi
    simp only [z,ops,calculate,Prim.eval,Data.write,if_false,show i≠6 by omega]
    exact (sd _ (by omega) (by omega)).trans (st _ (by omega))
  · have sub : (l.val+p+radix U n-r.val)%radix U n=l.val+p-r.val :=
      Cut.minus (by omega) (by omega)
    have lim := (l-r).val_lt
    rw [dot_row]
    simp (config:={decide:=true}) only [z,ops,calculate,Prim.eval,Data.write,Op.eval,if_true,if_false,
      dp,ll,ld',Nat.mod_eq_of_lt (show l.val+p<radix U n by omega),sub,UF.forward_sub,
      Nat.mod_eq_of_lt (show (l-r).val<radix U n by omega)]
    <;> rfl

end XYSort.RAM.GCols
end

-- Solutions.GapColRows
section
namespace XYSort.RAM.GCols
open MS Cut Gap BlockDraw
variable {M n m q p R b x j : ℕ} {s z : Data}
  {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
  {F : Family M} {y : F.Tape n} {ids : Fin F.ℓ → ℕ}
structure Valid (n R : ℕ) (F : Family M) (ids : Fin F.ℓ → ℕ) : Prop where
  large : 5000≤n
  hm : M≤n^2
  hc : matchingCount n≤n
  cap : n^6<R
  bounds : Bounds n F
  id : ∀ i, ids i<n^2
  samples : ∀ i, count n F i≤n
  sum : (∑ i, F.q i)≤30002*n

theorem extension (hn : 5000≤n) (hi : b<n^2) (hj : j<n^2) : b*n^2+j<n^4 := by
  have z := Nat.mul_le_mul_right (n^2) (show b+1≤n^2 from hi)
  rw [Nat.add_mul,one_mul,show n^2*n^2=n^4 by ring] at z;omega

theorem Samples.move (sm : Samples n s y ids) (v : Valid n R F ids)
    (frame : ∀ j, 200*n^5≤j → j<243*n^5 → z.mem j=s.mem j) : Samples n z y ids := by
  have h := v.large
  have := v.bounds.num
  have lo : 5000*n^2≤n^4 := by
    have n₂ : 5000≤n^2 := h.trans (Nat.le_self_pow (by decide) n)
    rw [show n^4=n^2*n^2 by ring];exact Nat.mul_le_mul_right _ n₂
  have mid : n^4≤n^5 := Nat.pow_le_pow_right (by omega) (by decide)
  refine ⟨?_,?_,?_,?_⟩
  · intro i;exact (frame _ (by unfold Columns.destination;omega)
      (by unfold Columns.destination;omega)).trans (sm.count i)
  · intro i;exact (frame _ (by unfold aid;omega) (by unfold aid;omega)).trans (sm.block i)
  · intro i
    obtain ⟨a,b,c⟩ := sm.draws i
    refine ⟨(frame _ (by unfold out;omega) (by unfold out;omega)).trans a,
      (frame _ (by unfold lens out;omega) (by unfold lens out;omega)).trans b,?_⟩
    intro j
    have hj : j.val<BlockDraw.count n F i := j.isLt
    have := v.bounds.endpos i
    have := cap_bound n
    exact (frame _ (by unfold pool out;omega) (by unfold pool out;omega)).trans (c j)
  · intro i j
    have := extension h (v.id i) (j.isLt.trans_le (v.bounds.rows i))
    exact (frame _ (by unfold elt;omega) (by unfold elt;omega)).trans (sm.rows i j)

structure RowPins (n : ℕ) (s : Data) (F : Family M) (ids : Fin F.ℓ → ℕ)
    (i : Fin F.ℓ) (x : ℕ) : Prop where
  ptr : s.reg 69=pool n+off n F i.val
  rows : s.reg 70=242*n^5+ids i*n^2
  stop : s.reg 71=count n F i
  out : s.reg 72=word n (off n F i.val) x
  width : s.reg 73=n^2

variable {i : Fin F.ℓ}
theorem RowPins.move (r : RowPins n s F ids i x) {k} (st : Stable s z k) (hk : k<69) :
    RowPins n z F ids i x :=
  ⟨(st _ (by omega)).trans r.ptr,(st _ (by omega)).trans r.rows,(st _ (by omega)).trans r.stop,
    (st _ (by omega)).trans r.out,(st _ (by omega)).trans r.width⟩

def sampleTime (y : F.Tape n) (i : Fin F.ℓ) (j : Fin (count n F i)) := F.row i (y i j)

variable (A : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix A n))
set_option maxHeartbeats 1100000 in
theorem load_run (sp : Space n m q p (radix A n)) (v : Valid n (radix A n) F ids)
    (src : Samples n s y ids) (links : Links s tag P Q) (base : Base n s)
    (rp : RowPins n s F ids i x) (j : Fin (count n F i)) (idx : s.reg 74=1+j.val) :
    ∃ z, Exec A X Y tape load s 43 z ∧ Stable s z 57 ∧ z.mem=s.mem ∧
      z.reg 16=(indexCell n (P (sampleTime y i j))).val ∧
      z.reg 17=(indexCell n (Q (sampleTime y i j))).val := by
  have hn : 30≤n := by have := sp.hn;omega
  obtain ⟨a,ea,sa,ma,_,_,_,addr⟩ := Batch.setup_correct A X Y tape hn v.cap base
  have as' : Stable s a 57 := fun _ h => sa _ (by omega) (by omega)
  have ra := rp.move as' (by decide)
  have draw := (src.draws i).2.2 j
  have dj : a.mem (pool n+off n F i.val+j.val)=(y i j).val := by rw [ma,Nat.add_assoc];exact draw
  have tj : a.mem (242*n^5+ids i*n^2+(y i j).val)=(sampleTime y i j).val := by
    rw [ma,Nat.add_assoc];exact src.rows i _
  have := v.bounds.endpos i
  have := cap_bound n
  have := v.bounds.rows i
  have := extension v.large (v.id i) ((y i j).isLt.trans_le (v.bounds.rows i))
  have := v.hm
  obtain ⟨_,_,_,_,_,_,_,_⟩ := sp
  have f1 : j.val<radix A n := by omega
  have f2 : pool n+off n F i.val+j.val<radix A n := by unfold pool out;omega
  have f3 : (y i j).val<radix A n := by omega
  have f4 : 242*n^5+ids i*n^2+(y i j).val<radix A n := by omega
  have f5 : (sampleTime y i j).val<radix A n := by omega
  have f6 : 1+(sampleTime y i j).val<radix A n := by omega
  let u := calculate A X Y (dropTape tape 25) a loadOps
  have eu : Exec A X Y (dropTape tape 25) (straight loadOps) a 6 u := straight_exec A X Y _ _ _
  have one := (sa.base base).2.1
  have cur := (as' 74 (by decide)).trans idx
  have reg : u.reg 20=1+(sampleTime y i j).val := by
    simp (config:={decide:=true}) only [u,loadOps,calculate,Prim.eval,Data.write,Op.eval,if_true,if_false,
      one,cur,ra.ptr,ra.rows,dj,tj,dec f1,Nat.mod_eq_of_lt f2,Nat.mod_eq_of_lt f3,
      Nat.mod_eq_of_lt f4,Nat.mod_eq_of_lt f5,Nat.mod_eq_of_lt f6]
  have su : Stable s u 57 := by
    intro k hk
    simp only [u,loadOps,calculate,Prim.eval,Data.write,show k≠3 by omega,show k≠20 by omega,if_false]
    exact as' k hk
  have mu : u.mem=s.mem := ma
  have ln : Links u tag P Q := by intro t;rw [mu];exact links t
  have au : Batch.Addr n u := ⟨addr.xs,addr.tags,addr.dest,addr.cells⟩
  obtain ⟨z,ez,sz,mz,row⟩ := Batch.load_correct A X Y (dropTape (dropTape tape 25) 6)
    hn v.cap v.hm v.hc (BlockDraw.stable_base base su) au ln _ reg
  exact ⟨z,.seq ea (.seq eu ez),fun k hk => (sz _ (by omega)).trans (su _ hk),mz.trans mu,row.p,row.qid⟩

end XYSort.RAM.GCols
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

variable {F : Family M} {i : Fin F.ℓ} {b x : ℕ} {ids : Fin F.ℓ → ℕ}
theorem word_bounds {R : ℕ} (sp : Space n m q p R) (hr : j<n^2) (hx : x<n^2) :
    table n≤word n j x ∧ word n j x <249*n^5 := by
  have := extension sp.hn hr hx
  have := sp.mid
  unfold word table
  omega

theorem word_inj (n : ℕ) {i j x y : ℕ} (hx : x<n^2) (hy : y<n^2)
    (h : word n i x=word n j y) : i=j ∧ x=y := by
  unfold word at h
  have neg (a b : ℕ) (lt : a<b) : a*n^2+n^2 ≤ b*n^2 := by
    rw [←Nat.succ_mul];exact Nat.mul_le_mul_right _ lt
  rcases lt_trichotomy i j with lt|rfl|gt
  · have := neg _ _ lt;omega
  · omega
  · have := neg _ _ gt;omega

theorem within {R : ℕ} (v : Valid n R F ids) (i : Fin F.ℓ) (j : Fin (count n F i)) :
    off n F i.val+j.val<n^2 := by
  have := v.bounds.endpos i
  have := cap_bound n
  omega

set_option maxHeartbeats 850000 in
theorem store_run (sp : Space n m q p (radix A n)) (v : Valid n (radix A n) F ids)
    (base : Base n s) (rp : RowPins n s F ids i x) (j : Fin (count n F i))
    (idx : s.reg 74=1+j.val) (hx : x<n^2) :
    ∃ z, Exec A X Y tape (straight storeOps) s 4 z ∧ Stable s z 57 ∧
      ∀ a, z.mem a=if a=word n (off n F i.val+j.val) x then s.reg 6 else s.mem a := by
  have hj := within v i j
  have hw := word_bounds sp hj hx
  have eq : word n (off n F i.val) x+j.val*n^2=word n (off n F i.val+j.val) x := by
    unfold word;ring
  have small := extension sp.hn (show j.val<n^2 by omega) hx
  obtain ⟨_,_,_,_,_,_,_,_⟩ := sp
  have f1 : j.val<radix A n := by omega
  have f2 : j.val*n^2<radix A n := by omega
  have f3 : word n (off n F i.val+j.val) x<radix A n := by omega
  refine ⟨_,straight_exec A X Y storeOps tape s,?_,?_⟩
  · intro u hu
    simp only [storeOps,calculate,Prim.eval,Data.write,Data.store,if_false,show u≠3 by omega]
  · intro a
    simp (config:={decide:=true}) only [storeOps,calculate,Prim.eval,Data.write,Data.store,
      Op.eval,if_true,if_false,idx,base.2.1,rp.out,rp.width,eq,dec f1,
      Nat.mod_eq_of_lt f2,Nat.mod_eq_of_lt f3]

end XYSort.RAM.GCols
end

-- Solutions.GapColFill
section
namespace XYSort.RAM.GCols
open MS Finset Cut BlockDraw Gap
variable {n k m q p M R x : ℕ} {s z : Data}
  {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
  {F : Family M} {y : F.Tape n} {ids : Fin F.ℓ → ℕ} {i : Fin F.ℓ}
  {Φ : Signed.Input n → Fin (q+m) → ℤ} {v : Fin (q+m) → ZMod p}
def address (n : ℕ) (F : Family M) (i : Fin F.ℓ) (j : Fin (count n F i)) (x : ℕ) :=
  word n (off n F i.val+j.val) x

def rowVal (P Q : Fin M → IndexPair n) (Φ : Signed.Input n → Fin (q+m) → ℤ)
    (v : Fin (q+m) → ZMod p) (y : F.Tape n) (i : Fin F.ℓ) (j : Fin (count n F i)) :=
  (UF.dotMod v (PJ.Row P Q Φ (sampleTime y i j))).val

def Written (s : Data) (n : ℕ) (F : Family M) (i : Fin F.ℓ) (x : ℕ)
    (val : Fin (count n F i) → ℕ) (k : ℕ) (a : ℕ → ℕ) :=
  (∀ l, (∀ j : Fin (count n F i), l≠address n F i j x) → a l=s.mem l) ∧
  ∀ j : Fin (count n F i), j.val<k → a (address n F i j x)=val j

theorem Written.before {f : Fin (count n F i) → ℕ}
    (w : Written s n F i x f k z.mem) (l) (h : l<table n) : z.mem l=s.mem l :=
  w.1 _ (fun _ => by unfold address word;omega)

theorem Written.advance {a : ℕ → ℕ} {f : Fin (count n F i) → ℕ}
    (j : Fin (count n F i)) (hx : x<n^2) (w : Written s n F i x f j.val z.mem)
    (wr : ∀ l, a l=if l=address n F i j x then f j else z.mem l) :
    Written s n F i x f (j.val+1) a := by
  constructor
  · intro l hl;rw [wr,if_neg (hl _),w.1 _ hl]
  intro d hd
  rw [wr]
  by_cases e : d=j
  · subst d; rw [if_pos rfl]
  have ne := mt Fin.ext e
  have h : address n F i d x≠address n F i j x :=
    fun g => ne (Nat.add_left_cancel (word_inj n hx hx g).1)
  rw [if_neg h,w.2 _ (by omega)]

variable (A : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix A n))
set_option maxHeartbeats 900000 in
theorem oneRow_run [NeZero p] (sp : Space n m q p (radix A n)) (ok : Valid n (radix A n) F ids)
    (src : Samples n s y ids) (links : Links s tag P Q) (base : Base n s)
    (rp : RowPins n s F ids i x) (j : Fin (count n F i)) (idx : s.reg 74=1+j.val)
    (hx : x<n^2) (r60 : s.reg 60=p) (r62 : s.reg 62=storage n)
    (vals : PJ.Values s (storage n) Φ v) :
    ∃ z, Exec A X Y tape oneRow s 69 z ∧ Stable s z 57 ∧
      ∀ l, z.mem l=if l=address n F i j x then rowVal P Q Φ v y i j else s.mem l := by
  obtain ⟨a,ea,sa,ma,r16,r17⟩ := load_run A X Y tape sp ok src links base rp j idx
  have fit : storage n+2*n<radix A n := by
    obtain ⟨_,_,_,_,_,_,_,_⟩ := sp
    unfold storage;omega
  let w := dropTape tape 43
  obtain ⟨d,ed,md,sd,r6⟩ := eval_run A X Y w a v (sampleTime y i j)
    (stable_base base sa) fit sp.mod ((sa _ (by decide)).trans r62) ((sa _ (by decide)).trans r60)
    r16 r17 (Φ:=Φ) (fun t => (congrFun ma _).trans (vals t))
  have st : Stable s d 57 := fun l h => (sd _ h).trans (sa _ h)
  obtain ⟨z,ez,sz,wr⟩ := store_run A X Y (dropTape w 22) sp ok (stable_base base st)
    (rp.move st (by decide)) j ((st _ (by decide)).trans idx) hx
  refine ⟨z,.seq ea (.seq ed ez),fun _ h => (sz _ h).trans (st _ h),?_⟩
  intro l;rw [wr,md,ma,r6];rfl

set_option maxHeartbeats 1250000 in
theorem fill_run [NeZero p] (sp : Space n m q p (radix A n)) (ok : Valid n (radix A n) F ids)
    (src : Samples n s y ids) (links : Links s tag P Q) (base : Base n s)
    (rp : RowPins n s F ids i x) (hx : x<n^2) (r60 : s.reg 60=p) (r62 : s.reg 62=storage n)
    (vals : PJ.Values s (storage n) Φ v) :
    ∃ t≤80*n, ∃ z, Exec A X Y tape fill s t z ∧ Keep (· ≠ 74) s z ∧
      Written s n F i x (rowVal P Q Φ v y i) (count n F i) z.mem := by
  have span : 1+count n F i<radix A n := by
    have := ok.samples i;obtain ⟨_,_,_,_,_,_,_,_⟩ := sp;omega
  have bound : Request.ptrP n < table n := by
    have : n^3≤n^4 := Nat.pow_le_pow_right (by have := sp.hn;omega) (by decide)
    obtain ⟨_,_,_,_,_,_,_,_⟩ := sp
    unfold Request.ptrP table;omega
  obtain ⟨t,ht,z,ez,sz,out⟩ := loop_run (j:=74) A X Y tape (· ≠ 74) oneRow
    (fun _ : Fin (count n F i) => 69) base rp.stop (by decide) (by decide) (by decide)
    (by decide) (by decide) span (Written s n F i x (rowVal P Q Φ v y i))
    ⟨fun _ _ => rfl,by intros;omega⟩ (by
      intro j a w h cur old
      have sm : Samples n a y ids := src.move ok (fun l _ hi => old.before _ (by unfold table;omega))
      have ln := Request.links_move (z:=a) links ok.hm (by have := sp.hn;omega)
        (fun l lo => old.before _ (lo.trans bound))
      have pin : RowPins n a F ids i x := ⟨(h _ (by decide)).trans rp.ptr,(h _ (by decide)).trans rp.rows,
        (h _ (by decide)).trans rp.stop,(h _ (by decide)).trans rp.out,(h _ (by decide)).trans rp.width⟩
      have value : PJ.Values a (storage n) Φ v := by
        intro l
        refine (old.before _ ?_).trans (vals l)
        have hh : PJ.idx l < 2*n := by unfold PJ.idx;split <;> omega
        obtain ⟨_,_,_,_,_,_,_,_⟩ := sp;unfold storage table;omega
      obtain ⟨d,ed,sd,wr⟩ := oneRow_run A X Y w sp ok sm ln (h.base base) pin j cur hx
        ((h _ (by decide)).trans r60) ((h _ (by decide)).trans r62) value
      exact ⟨69,le_rfl,d,ed,fun _ hj => sd _ (by omega),(sd _ (by decide)).trans cur,
        old.advance j hx wr⟩)
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at ht
  exact ⟨t,by have := ok.samples i;have := sp.hn;omega,z,ez,sz,out⟩

end XYSort.RAM.GCols
end

-- Solutions.GapColMachine
section
namespace XYSort.RAM.GCols
open MS Finset Cut BlockDraw Gap Cross Signed
variable {n M m q p R : ℕ} {s v z : Data} {D : Model n M m q}
abbrev Index (D : Model n M m q) := Fin D.F.ℓ

noncomputable def Model.raw (D : Model n M m q) (p : ℕ) (i : Index D) (x : Fin (D.F.q i)) :=
  rowVal D.P D.Q (OpMap.output D.G) (vector D.L q p (D.ids i) x.val) D.y i

def WrittenCol (p : ℕ) (D : Model n M m q) (a : ℕ → ℕ) (i : Index D) (x : Fin (D.F.q i)) :=
  ∀ j, a (address n D.F i j x.val)=D.raw p i x j

structure Saved (D : Model n M m q) (s : Data) (a : ℕ → ℕ) : Prop where
  frame : ∀ l, (l<100*n^5 ∨ 102*n^5≤l) → (l<247*n^5 ∨ 249*n^5≤l) → a l=s.mem l
  map : ∃ d : Data, d.mem=a ∧ Dual.Compiled d D.tag D.P D.Q D.G

theorem Saved.files (sp : Space n m q p R) (ok : Valid n R D.F D.ids)
    (f : Files D s) (h : Saved D s z.mem) : Files D z := by
  have low := sp.low
  have mid := sp.mid
  have hn := sp.hn
  have h₃ : n^3≤n^4 := Nat.pow_le_pow_right (by omega) (by decide)
  obtain ⟨d,md,cd⟩ := h.map
  exact ⟨f.rows.move ok (fun l lo hi => h.frame _ (by omega) (by omega)),
    f.loc.move sp (fun l lo hi => h.frame _ (by omega) (by omega)),
    Request.links_move f.links ok.hm (by omega)
      (fun l hi => h.frame _ (by unfold Request.ptrP at hi;omega) (by unfold Request.ptrP at hi;omega)),
    cd.move (by omega) (fun _ _ _ => congrFun md.symm _)⟩

theorem Files.saved (f : Files D s) : Saved D s s.mem :=
  ⟨fun _ _ _ => rfl,_,rfl,f.map⟩

theorem Saved.trans (h : Saved D s v.mem) (g : Saved D v z.mem) : Saved D s z.mem :=
  ⟨fun _ lo hi => (g.frame _ lo hi).trans (h.frame _ lo hi),g.map⟩

def Distinct (D : Model n M m q) (i : Index D) (x : Fin (D.F.q i))
    (s z : Data) :=
  ∀ (l : Index D) (u : Fin (D.F.q l)), l≠i ∨ u.val≠x.val →
    ∀ j, z.mem (address n D.F l j u.val)=s.mem (address n D.F l j u.val)

theorem sep {F : Family M} (n) (i l : Fin F.ℓ) (j : Fin (count n F i)) (t : Fin (count n F l))
    (h : i≠l) : off n F i.val+j.val≠off n F l.val+t.val := by
  rcases lt_or_gt_of_ne h with lt|greater
  · have := off_mono n F (show i.val+1≤l.val from lt)
    rw [off_next] at this;omega
  · have := off_mono n F (show l.val+1≤ i.val from greater)
    rw [off_next] at this;omega

variable (A : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix A n))
set_option maxHeartbeats 1300000 in
theorem col_run [NeZero p] (sp : Space n m q p (radix A n)) (hp : 2500<p)
    (ok : Valid n (radix A n) D.F D.ids) (f : Files D s) (i : Index D) (x : Fin (D.F.q i))
    (r : Pins s n q m p (D.ids i) x.val) (rp : RowPins n s D.F D.ids i x.val) :
    ∃ t≤1100100*n, ∃ z, Exec A X Y tape col s t z ∧ Keep (· ≠ 74) s z ∧
      Saved D s z.mem ∧ WrittenCol p D z.mem i x ∧ Distinct D i x s z := by
  have hn := sp.hn
  have mid := sp.mid
  have low := sp.low
  have hx : x.val<n^2 := x.isLt.trans_le (bounds_q (by omega) ok.bounds i).1
  obtain ⟨t,ht,v,ev,sv,cv,mv,val⟩ := project_run A X Y tape sp hp ok.cap r f.loc (ok.id i) hx f.map
  have limit : storage n+(q+m+2*n)≤table n := by have := sp.lim;have := sp.sq;unfold storage table;omega
  have out : Saved D s v.mem :=
    ⟨fun l lo hi => mv _ lo (by unfold storage table at *;omega),v,rfl,cv⟩
  have fv := out.files sp ok f
  have rv := r.move sv
  obtain ⟨u,hu,z,ez,sz,w⟩ := fill_run A X Y (dropTape tape t) sp ok fv.rows fv.links rv.base
    (rp.move sv (by decide)) hx rv.mod rv.vec val
  have fr (l) (hl : l<247*n^5 ∨ 249*n^5≤l) : z.mem l=v.mem l := by
    apply w.1
    intro j
    have := word_bounds sp (within ok i j) hx
    unfold table at this;unfold address;omega
  have save : Saved D v z.mem := ⟨fun l _ hl => fr _ hl,z,rfl,
    cv.move (by omega) (fun l lo hi => fr _ (by omega))⟩
  refine ⟨t+u,by omega,z,.seq ev ez,fun l h => (sz _ h).trans (sv _ (by omega)),out.trans save,
    fun j => w.2 _ j.isLt,?_⟩
  intro l d ne j
  have hd : d.val<n^2 := d.isLt.trans_le (bounds_q (by omega) ok.bounds l).1
  have rg := word_bounds sp (within ok l j) hd
  have prev : v.mem (address n D.F l j d.val)=s.mem (address n D.F l j d.val) := by
    unfold address
    apply mv _ (by unfold table at rg;omega) (by omega)
  refine (w.1 _ ?_).trans prev
  intro t e
  obtain ⟨eq,col⟩ := word_inj n hd hx e
  exact ne.elim (fun h => sep n l i j t h eq) (fun h => h col)

end XYSort.RAM.GCols
end

-- Solutions.GapColBlock
section
namespace XYSort.RAM.GCols
open MS Finset Cut BlockDraw Gap
variable {n M m q p R : ℕ} {s v z : Data} {D : Model n M m q} {i : Index D}
abbrev never (j : ℕ) := j≠67 ∧ j≠72 ∧ j≠74

abbrev fixed (j : ℕ) := never j ∧ j≠77

structure Block (s : Data) (p : ℕ) (D : Model n M m q) (i : Index D) : Prop where
  base : Base n s
  mod : s.reg 60=p
  total : s.reg 61=q+m
  vec : s.reg 62=storage n
  dest : s.reg 63=storage n
  left : s.reg 64=q
  right : s.reg 65=m
  blk : s.reg 66=D.ids i
  width : s.reg 68=m*2500
  ptr : s.reg 69=pool n+off n D.F i.val
  rows : s.reg 70=242*n^5+D.ids i*n^2
  stop : s.reg 71=count n D.F i
  sq : s.reg 73=n^2
  dim : s.reg 78=D.F.q i
  start : s.reg 80=word n (off n D.F i.val) 0

theorem Block.move (r : Block s p D i) (st : Keep fixed s v) : Block v p D i :=
  ⟨st.base r.base,(st _ (by decide)).trans r.mod,
    (st _ (by decide)).trans r.total,
    (st _ (by decide)).trans r.vec,
    (st _ (by decide)).trans r.dest,
    (st _ (by decide)).trans r.left,
    (st _ (by decide)).trans r.right,
    (st _ (by decide)).trans r.blk,
    (st _ (by decide)).trans r.width,
    (st _ (by decide)).trans r.ptr,
    (st _ (by decide)).trans r.rows,
    (st _ (by decide)).trans r.stop,
    (st _ (by decide)).trans r.sq,
    (st _ (by decide)).trans r.dim,
    (st _ (by decide)).trans r.start⟩

structure Progress (p : ℕ) (D : Model n M m q) (s : Data) (i : Index D)
    (k : ℕ) (a : ℕ → ℕ) : Prop extends Saved D s a where
  done : ∀ x : Fin (D.F.q i), x.val<k → WrittenCol p D a i x
  prev : ∀ l : Index D, l≠ i → ∀ x : Fin (D.F.q l), ∀ j,
    a (address n D.F l j x.val)=s.mem (address n D.F l j x.val)

theorem Progress.next {x : Fin (D.F.q i)}
    (h : Progress p D s i x.val v.mem) (save : Saved D v z.mem)
    (wr : WrittenCol p D z.mem i x) (rest : Distinct D i x v z) :
    Progress p D s i (x.val+1) z.mem := by
  refine ⟨h.toSaved.trans save,?_,?_⟩
  · intro u hu
    by_cases he : u=x
    · subst u;exact wr
    have ne := mt Fin.ext he
    exact fun j => (rest i u (.inr ne) j).trans (h.done u (by omega) j)
  · intro l hl d j
    exact (rest _ d (.inl hl) j).trans (h.prev _ hl d j)

variable (A : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix A n))
set_option maxHeartbeats 900000 in
theorem build_run [NeZero p] (sp : Space n m q p (radix A n)) (hp : 2500<p)
    (ok : Valid n (radix A n) D.F D.ids) (f : Files D s) (x : Fin (D.F.q i))
    (r : Block s p D i) (cur : s.reg 77=1+x.val) :
    ∃ t≤1100100*n+2, ∃ z, Exec A X Y tape build s t z ∧ Keep never s z ∧
      Saved D s z.mem ∧ WrittenCol p D z.mem i x ∧ Distinct D i x s z := by
  have hn := sp.hn
  have hx : x.val<n^2 := x.isLt.trans_le (bounds_q (by omega) ok.bounds i).1
  have bound : word n (off n D.F i.val) x.val<radix A n := by
    have ho := ok.bounds.endpos i
    have hc := cap_bound n
    have lo : off n D.F i.val<n^2 := by unfold capacity cut at *;have := sp.sq;omega
    have := (word_bounds sp lo hx).2
    have := sp.rad
    omega
  have small : x.val<radix A n := by have := sp.rad;have := sp.mid;have := sp.low;omega
  let v := calculate A X Y tape s beginCol
  have ev : Exec A X Y tape (straight beginCol) s 2 v := straight_exec A X Y _ _ _
  have sv : Keep never s v := by
    intro j hj
    unfold never at hj
    simp only [v,beginCol,calculate,Prim.eval,Data.write,if_false,show j≠67 by omega,show j≠72 by omega]
  have cx : v.reg 67=x.val := by
    change (s.reg 77+radix A n-s.reg 1)%_=_
    rw [cur,r.base.2.1,dec small]
  have cw : v.reg 72=word n (off n D.F i.val) x.val := by
    change (s.reg 80+v.reg 67)%_=_
    rw [cx,r.start,show word n (off n D.F i.val) 0+x.val=word n (off n D.F i.val) x.val by unfold word;ring,
      Nat.mod_eq_of_lt bound]
  have pins : Pins v n q m p (D.ids i) x.val :=
    ⟨r.base,r.mod,r.total,r.vec,r.dest,r.left,r.right,r.blk,cx,r.width⟩
  have rows : RowPins n v D.F D.ids i x.val := ⟨r.ptr,r.rows,r.stop,cw,r.sq⟩
  have fv : Files D v := f.saved.files sp ok f
  obtain ⟨t,ht,z,ez,sz,out,wr,rest⟩ := col_run A X Y (dropTape tape 2) sp hp ok fv i x pins rows
  refine ⟨2+t,by omega,z,.seq ev ez,?_,?_,wr,?_⟩
  · intro j hj
    exact (sz _ (by unfold never at hj;omega)).trans (sv _ hj)
  · exact (show Saved D s v.mem from f.saved).trans out
  · exact fun l u h j => rest l u h j

set_option maxHeartbeats 1000000 in
theorem block_run [NeZero p] (sp : Space n m q p (radix A n)) (hp : 2500<p)
    (ok : Valid n (radix A n) D.F D.ids) (f : Files D s) (r : Block s p D i) :
    ∃ t≤(1100100*n+5)*D.F.q i+3, ∃ z, Exec A X Y tape block s t z ∧ Keep fixed s z ∧
      Progress p D s i (D.F.q i) z.mem := by
  have fit : 1+D.F.q i<radix A n := by
    have := (bounds_q (by have := sp.hn;omega) ok.bounds i).1
    obtain ⟨_,_,_,_,_,_,_,_⟩ := sp
    omega
  obtain ⟨t,ht,z,ez,sz,out⟩ := loop_run (j:=77) A X Y tape fixed build
    (fun _ : Fin (D.F.q i) => 1100100*n+2) r.base r.dim (by decide) (by decide) (by decide)
    (by decide) (by decide) fit (Progress p D s i) ⟨f.saved,by intros;omega,fun _ _ _ _ => rfl⟩ (by
      intro x v w h cur old
      obtain ⟨t,ht,z,ez,sz,out,wr,rest⟩ := build_run A X Y w sp hp ok (old.toSaved.files sp ok f)
        x (r.move h) cur
      refine ⟨t,ht,z,ez,fun j hj => sz _ (by unfold fixed at hj;omega),(sz _ (by decide)).trans cur,?_⟩
      exact old.next out wr rest)
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at ht
  refine ⟨t,?_,z,ez,sz,out⟩
  rw [Nat.mul_comm (D.F.q i) _] at ht
  rw [Nat.add_mul (1100100*n) 2] at ht
  rw [Nat.add_mul (1100100*n) 5];omega

end XYSort.RAM.GCols
end

-- Solutions.GapColStart
section
namespace XYSort.RAM.GCols
open MS Finset Cut BlockDraw Gap
variable {n M m q p : ℕ} {s v z : Data} {D : Model n M m q} {i : Index D}
abbrev retain (j : ℕ) := j≤65 ∨ j=68 ∨ j=73 ∨ j=75 ∨ j=76 ∨ 81≤j

abbrev global (j : ℕ) := retain j ∧ j≠75

structure Global (s : Data) (p : ℕ) (D : Model n M m q) : Prop where
  base : Base n s
  mod : s.reg 60=p
  total : s.reg 61=q+m
  vec : s.reg 62=storage n
  dest : s.reg 63=storage n
  left : s.reg 64=q
  right : s.reg 65=m
  width : s.reg 68=m*2500
  sq : s.reg 73=n^2
  len : s.reg 76=D.F.ℓ
  ids : s.reg 81=240*n^5
  ptr : s.reg 82=out n
  lens : s.reg 83=BlockDraw.lens n
  dim : s.reg 84=200*n^5+n^2
  rows : s.reg 85=242*n^5
  pool : s.reg 86=BlockDraw.pool n
  dst : s.reg 87=table n

theorem Global.move (r : Global s p D) (st : Keep global s v) : Global v p D :=
  ⟨st.base r.base,(st _ (by decide)).trans r.mod,
    (st _ (by decide)).trans r.total,
    (st _ (by decide)).trans r.vec,
    (st _ (by decide)).trans r.dest,
    (st _ (by decide)).trans r.left,
    (st _ (by decide)).trans r.right,
    (st _ (by decide)).trans r.width,
    (st _ (by decide)).trans r.sq,
    (st _ (by decide)).trans r.len,
    (st _ (by decide)).trans r.ids,
    (st _ (by decide)).trans r.ptr,
    (st _ (by decide)).trans r.lens,
    (st _ (by decide)).trans r.dim,
    (st _ (by decide)).trans r.rows,
    (st _ (by decide)).trans r.pool,
    (st _ (by decide)).trans r.dst⟩

variable (A : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix A n))
set_option maxHeartbeats 2100000 in
theorem init_run (sp : Space n m q (n^10) (radix A n)) (ok : Valid n (radix A n) D.F D.ids)
    (base : Base n s) (r35 : s.reg 35=m) (r38 : s.reg 38=D.F.ℓ) (r55 : s.reg 55=q) :
    ∃ z, Exec A X Y tape (straight init) s 26 z ∧ Stable s z 87 ∧ z.mem=s.mem ∧ Global z (n^10) D := by
  have := ok.bounds.num
  obtain ⟨_,_,_,_,_,_,_,_⟩ := sp
  have f (x : ℕ) (h : x≤2500) : x<radix A n := by omega
  have g (x : ℕ) (h : x<300) : x*n^5<radix A n :=
    (Nat.mul_le_mul_right (n^5) h.le).trans_lt (by omega)
  have f1 : n^2<radix A n := by omega
  have f2 : n^4<radix A n := by omega
  have f3 : n^5<radix A n := by omega
  have f4 : n^10<radix A n := by omega
  have f5 : q+m<radix A n := by omega
  have f6 : q<radix A n := by omega
  have f7 : m<radix A n := by omega
  have f8 : m*2500<radix A n := by omega
  have f9 : D.F.ℓ<radix A n := by omega
  have f10 : 201*n^5+n^2<radix A n := by omega
  have f11 : 200*n^5+n^2<radix A n := by omega
  have f12 : 201*n^5+n^2+n^2<radix A n := by omega
  refine ⟨_,straight_exec A X Y init tape s,?_,rfl,base,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro j hj
    simp only [init,calculate,Prim.eval,Data.write,if_false,
      show j≠73 by omega,show j≠3 by omega,show j≠60 by omega,show j≠61 by omega,show j≠62 by omega,show j≠63 by omega,show j≠64 by omega,show j≠65 by omega,show j≠68 by omega,show j≠76 by omega,show j≠81 by omega,show j≠82 by omega,show j≠83 by omega,show j≠84 by omega,show j≠85 by omega,show j≠86 by omega,show j≠87 by omega]
  all_goals
    simp (config:={decide:=true}) only [init,calculate,Prim.eval,Data.write,Op.eval,if_true,if_false,
      base.1,base.2.2,r35,r38,r55,add_zero,storage,pool,lens,out,table,
      show n*n=n^2 by ring,show n^2*n^2=n^4 by ring,show n^4*n=n^5 by ring,show n^5*n^5=n^10 by ring,
      Nat.mod_eq_of_lt f1,Nat.mod_eq_of_lt f2,Nat.mod_eq_of_lt f3,Nat.mod_eq_of_lt f4,Nat.mod_eq_of_lt f5,Nat.mod_eq_of_lt f6,Nat.mod_eq_of_lt f7,Nat.mod_eq_of_lt f8,Nat.mod_eq_of_lt f9,Nat.mod_eq_of_lt f10,Nat.mod_eq_of_lt f11,Nat.mod_eq_of_lt f12,
      Nat.mod_eq_of_lt (f 247 (by decide)),Nat.mod_eq_of_lt (g 247 (by decide)),
      Nat.mod_eq_of_lt (f 240 (by decide)),Nat.mod_eq_of_lt (g 240 (by decide)),
      Nat.mod_eq_of_lt (f 201 (by decide)),Nat.mod_eq_of_lt (g 201 (by decide)),
      Nat.mod_eq_of_lt (f 200 (by decide)),Nat.mod_eq_of_lt (g 200 (by decide)),
      Nat.mod_eq_of_lt (f 242 (by decide)),Nat.mod_eq_of_lt (g 242 (by decide)),
      Nat.mod_eq_of_lt (f 248 (by decide)),Nat.mod_eq_of_lt (g 248 (by decide)),
      Nat.mod_eq_of_lt (f 2500 (by decide))]
    <;> ring

set_option maxHeartbeats 1700000 in
theorem loadBlock_run (sp : Space n m q p (radix A n)) (ok : Valid n (radix A n) D.F D.ids)
    (src : Samples n s D.y D.ids) (r : Global s p D) (idx : s.reg 75=1+i.val) :
    ∃ z, Exec A X Y tape (straight loadBlock) s 14 z ∧ Keep retain s z ∧ z.mem=s.mem ∧ Block z p D i := by
  have len := ok.bounds.num
  have hd := (bounds_q (by have := sp.hn;omega) ok.bounds i).1
  have hi := ok.id i
  have hh := ok.samples i
  have ho := ok.bounds.endpos i
  have hc := cap_bound n
  have low := sp.sq
  have hn := sp.hn
  have cap : off n D.F i.val<n^2 := by unfold capacity cut at *;omega
  have bd1 := extension sp.hn (ok.id i) (by omega : 0<n^2)
  have bd2 := extension sp.hn cap (by omega : 0<n^2)
  obtain ⟨_,_,_,_,_,_,_,_⟩ := sp
  have f1 : i.val<radix A n := by omega
  have f2 : 240*n^5+i.val<radix A n := by omega
  have f3 : D.ids i<radix A n := by omega
  have f4 : out n+i.val<radix A n := by unfold out;omega
  have f5 : pool n+off n D.F i.val<radix A n := by unfold pool out;omega
  have f6 : D.ids i*n^2<radix A n := by omega
  have f7 : 242*n^5+D.ids i*n^2<radix A n := by omega
  have f8 : lens n+i.val<radix A n := by unfold lens out;omega
  have f9 : count n D.F i<radix A n := by omega
  have f10 : 200*n^5+n^2+i.val<radix A n := by omega
  have f11 : D.F.q i<radix A n := by omega
  have f12 : off n D.F i.val<radix A n := by omega
  have f13 : off n D.F i.val*n^2<radix A n := by omega
  have f14 : table n+off n D.F i.val*n^2<radix A n := by unfold table;omega
  have id : s.mem (240*n^5+i.val)=D.ids i := src.block i
  have dim : s.mem (200*n^5+n^2+i.val)=D.F.q i := src.count i
  have sub : (pool n+off n D.F i.val+radix A n-pool n)%radix A n=off n D.F i.val := by
    rw [minus (by omega) f5,Nat.add_sub_cancel_left]
  refine ⟨_,straight_exec A X Y loadBlock tape s,?_,rfl,r.base,r.mod,r.total,r.vec,r.dest,
    r.left,r.right,?_,r.width,?_,?_,?_,r.sq,?_,?_⟩
  · intro j hj
    unfold retain at hj
    simp only [loadBlock,calculate,Prim.eval,Data.write,if_false,
      show j≠3 by omega,show j≠66 by omega,show j≠69 by omega,show j≠70 by omega,show j≠71 by omega,show j≠78 by omega,show j≠80 by omega]
  all_goals
    simp (config:={decide:=true}) only [loadBlock,calculate,Prim.eval,Data.write,Op.eval,if_true,
      if_false,idx,r.base.2.1,r.ids,r.ptr,r.lens,r.rows,r.sq,r.dim,r.pool,r.dst,dec f1,id,dim,sub,
      (src.draws i).1,(src.draws i).2.1,word,add_zero,
      Nat.mod_eq_of_lt f2,Nat.mod_eq_of_lt f3,Nat.mod_eq_of_lt f4,Nat.mod_eq_of_lt f5,Nat.mod_eq_of_lt f6,Nat.mod_eq_of_lt f7,Nat.mod_eq_of_lt f8,Nat.mod_eq_of_lt f9,Nat.mod_eq_of_lt f10,Nat.mod_eq_of_lt f11,Nat.mod_eq_of_lt f12,Nat.mod_eq_of_lt f13,Nat.mod_eq_of_lt f14]

end XYSort.RAM.GCols
end

-- Solutions.GapColAssemble
section
namespace XYSort.RAM.GCols
open MS Finset Cut BlockDraw Gap
variable {n M m q p : ℕ} {s z : Data} {D : Model n M m q}
structure Done (D : Model n M m q) (s : Data) (u : ℕ) (a : ℕ → ℕ) : Prop extends Saved D s a where
  write : ∀ i : Index D, i.val<u → ∀ x, WrittenCol (n^10) D a i x

def cost (D : Model n M m q) (i : Index D) := 14+((1100100*n+5)*D.F.q i+3)

theorem budget {R} (ok : Valid n R D.F D.ids) :
    26+((∑ i, cost D i)+3*D.F.ℓ+3)≤34000000000*n^2 := by
  have he := ok.bounds.num
  have hn := ok.large
  have small := ok.sum
  have h₂ : n≤n^2 := Nat.le_self_pow (by decide) n
  have bd := Nat.mul_le_mul_left (1100100*n+5) small
  rw [show (1100100*n+5)*(30002*n)=33005200200*n^2+150010*n by ring] at bd
  unfold cost
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,sum_const,sum_const,card_univ,Fintype.card_fin]
  simp only [smul_eq_mul,Index]
  omega

variable (A : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix A n))
set_option maxHeartbeats 1000000 in
theorem next_run [NeZero p] (sp : Space n m q p (radix A n)) (hp : 2500<p)
    (ok : Valid n (radix A n) D.F D.ids) (f : Files D s) (r : Global s p D)
    (i : Index D) (cur : s.reg 75=1+i.val) :
    ∃ t≤cost D i, ∃ z, Exec A X Y tape nextBlock s t z ∧ Keep retain s z ∧
      Progress p D s i (D.F.q i) z.mem := by
  obtain ⟨v,ev,sv,mv,rv⟩ := loadBlock_run A X Y tape sp ok f.rows r cur
  have fs : Saved D s v.mem := by rw [mv];exact f.saved
  obtain ⟨t,ht,z,ez,sz,out⟩ := block_run A X Y (dropTape tape 14) sp hp ok (fs.files sp ok f) rv
  refine ⟨14+t,Nat.add_le_add_left ht _,z,.seq ev ez,?_,fs.trans out.toSaved,out.done,?_⟩
  · intro j hj
    exact (sz _ (by unfold fixed never;unfold retain at hj;omega)).trans (sv _ hj)
  · exact fun l hl x j => (out.prev _ hl x j).trans (congrFun mv _)

set_option maxHeartbeats 1100000 in
theorem generate_run (sp : Space n m q (n^10) (radix A n))
    (ok : Valid n (radix A n) D.F D.ids) (f : Files D s) (base : Base n s)
    (r35 : s.reg 35=m) (r38 : s.reg 38=D.F.ℓ) (r55 : s.reg 55=q) :
    ∃ t≤34000000000*n^2, ∃ z, Exec A X Y tape generate s t z ∧ Stable s z 87 ∧
      Saved D s z.mem ∧ Files D z ∧ (∀ i x, WrittenCol (n^10) D z.mem i x) := by
  have hp : 2500<n^10 := lt_of_lt_of_le (by have := sp.hn;omega : 2500<n) (Nat.le_self_pow (by decide) _)
  haveI : NeZero (n^10) := ⟨by omega⟩
  obtain ⟨v,ev,sv,mv,rv⟩ := init_run A X Y tape sp ok base r35 r38 r55
  have space : 1+D.F.ℓ<radix A n := by
    have := ok.bounds.num;obtain ⟨_,_,_,_,_,_,_,_⟩ := sp;omega
  have start : Done D s 0 v.mem := by rw [mv];exact ⟨f.saved,by intros;omega⟩
  obtain ⟨t,ht,z,ez,sz,out⟩ := loop_run (j:=75) A X Y (dropTape tape 26) global nextBlock
    (cost D) rv.base rv.len (by decide) (by decide) (by decide) (by decide) (by decide)
    space (Done D s) start (by
      intro i a w h cur old
      obtain ⟨t,ht,d,ed,sd,pr⟩ := next_run A X Y w sp hp ok (old.toSaved.files sp ok f) (rv.move h) i cur
      refine ⟨t,ht,d,ed,fun j hj => sd _ (by unfold global at hj;omega),(sd _ (by decide)).trans cur,
        old.toSaved.trans pr.toSaved,?_⟩
      intro l hl x
      by_cases e : l=i
      · subst l;exact pr.done x x.isLt
      have ne := mt Fin.ext e
      exact fun j => (pr.prev l e x j).trans (old.write l (by omega) x j))
  refine ⟨26+t,(Nat.add_le_add_left ht _).trans (budget ok),z,.seq ev ez,?_,out.toSaved,
    out.toSaved.files sp ok f,fun i => out.write _ i.isLt⟩
  intro j hj
  exact (sz _ (by unfold global retain;omega)).trans (sv _ hj)

end XYSort.RAM.GCols
end

-- Solutions.GapColRate
section
namespace XYSort.RAM.GCols
open Blocks Finset BlockDraw Cross PCols
open scoped Classical
variable {M n q k : ℕ} {G : Type} [Fintype G] {A : Plan M G}
  {g : Fin M → Fin q → ℤ} {good : Finset (Fin M)} {time : G → Fin M} {c : Fin M → G → ℤ}
local notation "H" => (Hpar n)
local notation "C" => (A.cuts H)
local notation "V" => Blocks.Valid A n H (digitDepth n) digitRounds good time g c
theorem bins_bound (v : V) {t : Fin M} (ht : t∈good) :
    (A.bins H (A.block H t)).card ≤ 9*((q+1)*(5*ell n+3))*H := by
  let e := blockOf A.N C (A.bin t)
  let a := blockStart A.N C e
  have h := v.rowBin t ht
  have mem := (blockOf_mem C h).1
  have sub : (A.bins H (A.block H t)).image Fin.val ⊆ Ico a e := by
    intro j hj
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hj
    have eq : blockOf A.N C b.val=e := (same_end b.isLt h).mp (mem_filter.mp hb).2
    have hi := (blockOf_mem C b.isLt).2
    rw [eq] at hi;exact hi
  have bound := card_le_card sub
  rw [card_image_of_injective _ Fin.val_injective,Nat.card_Ico] at bound
  have no := block_membership mem
  have length := block_length (W:=A.W) (a:=a) (b:=e) v.residue no.1 no.2.2.2.2
  refine bound.trans (length.trans (Nat.mul_le_mul_right _ ?_))
  have few := (card_le_card (show forbiddenCuts A.N A.W ∩ Ico a (e-1) ⊆ forbiddenCuts A.N A.W from inter_subset_left)).trans
    (forbiddenCuts_card A.N A.W)
  have total := v.weights
  rw [Nat.add_mul q 1,one_mul]
  omega

theorem block_rate (v : V) (hq : q<sourceLimit n)
    (rate : ∀ u≤sourceLimit n, liveLimit n u≤n) {t : Fin M} (ht : t ∈ good) :
    blockSampleCount n (A.cols H digitRounds (A.block H t)).card H ≤ n := by
  refine le_trans ?_ (rate (q+1) hq)
  unfold blockSampleCount liveLimit
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_right
  refine (A.cols_card H _ _ v.repCount).trans (Nat.add_le_add ?_ ?_)
  · have hv := (card_le_univ (A.pivots H (A.block H t))).trans_eq (Fintype.card_coe _)
    exact hv.trans (v.basis.size.trans (Nat.le_succ q))
  · refine le_trans ?_ (Nat.mul_le_mul_right _ (bins_bound v ht))
    rw [←smul_eq_mul,←sum_const]
    exact sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (min_le_right _ _)

theorem samples_bound (v : V) (hq : q<sourceLimit n)
    (rate : ∀ u≤sourceLimit n, liveLimit n u≤n)
    (R : RowPartition (A.kept n H good) (A.block H) k) (e : Cut.Columns.Order A n)
    (i : Fin k) : BlockDraw.count n (Cut.Columns.physical n A c R e) i ≤ n := by
  let j : Fin (R.m i) := ⟨0,R.pos i⟩
  have bound := block_rate v hq rate (mem_sdiff.mp (R.mem i j)).1
  rw [R.label] at bound
  exact bound

end XYSort.RAM.GCols
end

-- Solutions.GapColGuide
section
namespace XYSort.RAM.GCols
open MS Blocks Finset Cut Cut.Columns
open scoped Classical
variable {n M b : ℕ} {G : Type} {A : Plan M G} {e : Order A n}
theorem ordinal_eq (i : Listed A.m) (r : ℕ) (hr : r<digitRounds)
    (x : Fin (A.cols (Hpar n) digitRounds b).card) :
    (blockNo (A.cuts (Hpar n)) i.1.val=b ∧ ordinal n A e i r=x.val) ↔
    A.chosen i r=((e b).symm x).val := by
  constructor
  · rintro ⟨eq,h⟩
    subst b
    have same : e _ (fixedKey A n i r hr)=x := by
      unfold ordinal at h;rw [dif_pos hr] at h;exact Fin.ext h
    rw [←same,Equiv.symm_apply_apply];rfl
  · intro eq
    have hb : blockNo (A.cuts (Hpar n)) i.1.val=b :=
      (show A.coordBlock (Hpar n) (A.chosen i r)=b from
        (congrArg (A.coordBlock (Hpar n)) eq).trans (A.coordBlock_eq ((e b).symm x).property))
    subst b
    have same : fixedKey A n i r hr=(e _).symm x := Subtype.ext eq
    exact ⟨rfl,by unfold ordinal;rw [dif_pos hr,same,Equiv.apply_symm_apply]⟩

variable {F J : Finset (Fin M)} {δ : Fin M → ℝ} {s : Data}
    {L : Bins.Layout (Bins.enumTimes F) δ}
    {rep : ∀ b, ℕ → Fin (L.sizes b) → Fin (L.sizes b)}
    {α : Fin M → Fin M → ℚ} {w : J → ℕ} {r : ℕ}
local notation "B" => (Bins.plan L α w rep r)
local notation "C" => (Plan.cuts B (Hpar n))
noncomputable def listedRank (L : Bins.Layout (Bins.enumTimes F) δ) :
    Listed L.sizes ≃ Fin F.card :=
  Equiv.ofBijective (fun x => L.rank x.1 x.2) ⟨fun _ _ => rank_inj L _ _, L.at_rank⟩

theorem hit_iff (e : Order B n) (x : Fin ((B).cols (Hpar n) digitRounds b).card)
    (i : Listed L.sizes) (t : ℕ) (ht : t<digitRounds) :
    hit (guide n L e) b x.val (listedRank L i) t ↔
    (B).chosen i t=((e b).symm x).val := by
  change (blockNo C (L.bin (L.atTime i.1 i.2))=b ∧
      ordinal n B e (back L (L.rank i.1 i.2)) t=x.val) ↔ _
  rw [back_rank,L.at_bin]
  exact ordinal_eq i t ht x

set_option maxHeartbeats 1400000 in
theorem located {good : Finset (Fin M)} {sub : J⊆F} {u : Data}
    (e : Order B n) (built : Bins.Built n u L) (reps : Bins.Reps n u L rep)
    (frame : ∀ l, 214*n^5≤l → l<221*n^5 → s.mem l=u.mem l)
    (tab : Tables n s B good) (num : Numbered n s L sub e)
    (hn : 50000≤n) (hm : F.card≤12*n) (hp : J.card≤2*n) :
    Located n s (guide n L e) := by
  have le : 50000*n≤n^2 := by rw [sq];exact Nat.mul_le_mul_right _ hn
  have mid : n^2≤n^5 := Nat.pow_le_pow_right (by omega) (by decide)
  have bound := L.size
  have size : ∀ b, ((B).cols (Hpar n) digitRounds b).card≤n^2 := by
    intro b
    have h := (B).total_cols (Hpar n) digitRounds (fun _ : Unit => b) (fun _ _ _ => Subsingleton.elim _ _)
    simp only [Fintype.card_coe,Fintype.sum_unique] at h
    change _ ≤ J.card + digitRounds*F.card at h
    unfold digitRounds at h;exact h.trans (by omega)
  refine ⟨fun i => (frame _ (by omega) (by omega)).trans (built.boundary.1.bins i),
    fun i => (L.lt i).trans_le (by omega),fun i => tab.ids _ (L.lt i),
    fun i => (number_bound C _).trans_lt ((L.lt i).trans_le (by omega)),
    fun i => (frame _ (by omega) (by omega)).trans (built.boundary.2.2 i),?_,?_,?_⟩
  · intro i t ht
    have rg : 214*n^5≤Bins.record n i.val+(2+t) ∧ Bins.record n i.val+(2+t)<221*n^5 := by
      unfold Bins.record Bins.stride digitRounds
      unfold digitRounds at ht;omega
    rw [frame _ rg.1 rg.2]
    obtain ⟨⟨b,j⟩,rfl⟩ := L.at_rank i
    change _=Bins.record n (cell L rep (L.rank b j) t).val
    rw [cell_rank];exact reps.pointer _ _ ht _
  · intro i t ht
    obtain ⟨⟨b,j⟩,rfl⟩ := L.at_rank i
    change s.mem (repAddress n (cell L rep (L.rank b j) t).val t)=
      ordinal n B e (back L (L.rank b j)) t+1
    rw [cell_rank,back_rank];unfold ordinal;erw [dif_pos ht]
    exact num.representative _ _ _ _ ht _ rfl
  · intro i t ht
    change ordinal n B e (back L i) t<_
    unfold ordinal;erw [dif_pos ht]
    exact Fin.isLt _ |>.trans_le (size _)

end XYSort.RAM.GCols
end

-- Solutions.GapColMath
section
namespace XYSort.RAM.GCols
open MS Blocks Finset Cut Cut.Columns Gap Cross Signed
open scoped Classical
variable {n M b q p m a k : ℕ} {G : Type} {A : Plan M G} {t : Fin M} {c : Fin M → G → ℤ}
theorem gapInt_all {time : G → Fin M} [Fintype G] {good : Finset (Fin M)}
    {g : Fin M → Fin q → ℤ}
    (v : Blocks.Valid A n (Hpar n) (digitDepth n) a good time g c)
    (causal : ∀ j, c t j≠0 → time j≤t)
    (x : A.cols (Hpar n) a (A.block (Hpar n) t)) :
    gapInt A n a c t x.val=∑ i, ∑ r∈range a, if A.chosen i r=x.val then c t (A.e i) else 0 := by
  refine sum_subset (subset_univ _) ?_
  intro i _ hi
  refine sum_eq_zero ?_
  intro r _
  split
  next h =>
    by_contra nz
    have lower : i.1.val≤A.bin t := (v.gapBin_eq i).trans_le (v.mono (causal _ nz))
    have eq : blockNo (A.cuts (Hpar n)) i.1.val=A.block (Hpar n) t :=
      (show A.coordBlock (Hpar n) (A.chosen i r)=_ from
        (congrArg (A.coordBlock (Hpar n)) h).trans (A.coordBlock_eq x.property))
    exact hi (mem_filter.mpr ⟨mem_univ _,(blockNo_eq lower).mp eq⟩)
  · rfl

theorem weight_eq (L : Guide m) (b x : ℕ) (i : Fin m) :
    weight L b x i (m*2500)=∑ t∈range digitRounds, if hit L b x i t then 1 else 0 := by
  unfold weight
  generalize hu : digitRounds=u
  rw [←sum_filter,sum_const,smul_eq_mul,mul_one]
  congr 1
  ext t
  simp only [mem_filter,mem_range]
  refine ⟨fun ⟨h,_,u⟩ => ⟨h,u⟩,?_⟩
  rintro ⟨h,u⟩
  rw [←hu] at h;unfold digitRounds at h
  exact ⟨by rw [←hu];exact h,by unfold flat;omega,u⟩

theorem dot_vector (L : Guide m) (b x : ℕ) (g : Fin (q+m) → ℤ) :
    UF.dotMod (vector L q p b x) g =
    (↑(∑ i : Fin m, ∑ t ∈ range digitRounds,
      if hit L b x i t then g (Fin.natAdd q i) else 0) : ZMod p) := by
  have left (j : Fin q) : vector L q p b x (Fin.castAdd m j)=0 := dif_pos j.isLt
  have right (i : Fin m) : vector L q p b x (Fin.natAdd q i)=(weight L b x i (m*2500) : ℕ) := by
    unfold vector;rw [dif_neg (by simp)]
    have eq : (⟨(Fin.natAdd q i).val-q,by simp⟩ : Fin m)=i := Fin.ext (by simp)
    rw [eq]
  unfold UF.dotMod
  rw [Fin.sum_univ_add]
  simp only [left,mul_zero,sum_const_zero,zero_add,right,Int.cast_sum,weight_eq,Nat.cast_sum,mul_sum]
  refine sum_congr rfl ?_
  intro i _
  refine sum_congr rfl ?_
  intro t _
  split <;> simp

variable {F J : Finset (Fin M)} {δ : Fin M → ℝ}
    {L : Bins.Layout (Bins.enumTimes F) δ}
    {rep : ∀ b, ℕ → Fin (L.sizes b) → Fin (L.sizes b)}
    {α : Fin M → Fin M → ℚ} {w : J → ℕ} {r : ℕ}
    {P Q : Fin M → IndexPair n}
    {Φ : Input n → Fin (q+F.card) → ℤ} {cF : Fin M → F → ℤ}
def Aligned (P Q : Fin M → IndexPair n) (Φ : Input n → Fin (q+F.card) → ℤ)
    (cF : Fin M → F → ℤ) :=
  ∀ t (i : Fin F.card), PJ.Row P Q Φ t (Fin.natAdd q i)=
    cF t ⟨Bins.enumTimes F i,F.orderEmbOfFin_mem rfl _⟩

theorem aligned_mixed {K : ℕ} (tag : Fin M → Fin (matchingCount n))
    (P Q : Fin M → IndexPair n) (D : HeavyData n M K) (T : RoundTape n) (hp : 0<n)
    (F : Finset (Fin M)) : Aligned P Q
      (OpMap.output (Dual.fullMap tag P Q D T hp (Bins.enumTimes F)))
      (Cross.compactGaps P Q (Request.transforms tag P Q D T hp) F) := by
  intro t i
  simp only [PJ.Row,Pi.add_apply,Pi.sub_apply,OpMap.output,Dual.fullMap,Function.comp_apply,
    Dual.slot_right]
  rfl

end XYSort.RAM.GCols
end

-- Solutions.GapColEntry
section
namespace XYSort.RAM.GCols
open MS Blocks Finset Cut Cut.Columns Gap Cross Signed
open scoped Classical
variable {n M b q p m a k : ℕ} {G : Type} {A : Plan M G} {t : Fin M}
    {good : Finset (Fin M)} {g : Fin M → Fin q → ℤ}
    {F J : Finset (Fin M)} {δ : Fin M → ℝ}
    {L : Bins.Layout (Bins.enumTimes F) δ}
    {rep : ∀ b, ℕ → Fin (L.sizes b) → Fin (L.sizes b)}
    {α : Fin M → Fin M → ℚ} {w : J → ℕ} {r : ℕ}
    {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
    {U : Vertex n → Fin (q+F.card) → ℤ} {c : Fin M → F → ℤ}
local notation "B" => (Bins.plan L α w rep r)
local notation "H" => (Hpar n)
local notation "V" => Blocks.Valid B n H (digitDepth n) digitRounds good Subtype.val g c
set_option maxHeartbeats 1000000 in
theorem entry (e : Order B n) (v : V) (causal : ∀ j, c t j≠0 → j.val≤t)
    (align : Aligned P Q (OpMap.output U) c) (blk : (B).block H t=b)
    (x : Fin ((B).cols H digitRounds b).card) :
    UF.dotMod (vector (guide n L e) q p b x.val) (PJ.Row P Q (OpMap.output U) t) =
      (gapInt B n digitRounds c t ((e b).symm x).val : ZMod p) := by
  subst b
  rw [dot_vector,gapInt_all v causal]
  apply congrArg (fun z : ℤ => (z : ZMod p))
  rw [←(listedRank L).sum_comp]
  refine sum_congr rfl ?_
  intro i _
  refine sum_congr rfl ?_
  intro d hd
  have h := hit_iff e x i d (mem_range.mp hd)
  erw [if_congr h rfl rfl]
  split
  · exact align _ _
  · rfl

variable {R : RowPartition ((Bins.plan L α w rep r).kept n (Hpar n) good)
    ((Bins.plan L α w rep r).block (Hpar n)) k}
    {e : Order (Bins.plan L α w rep r) n}
    {y : (physical n (Bins.plan L α w rep r) c R e).Tape n}
local notation "D" => (model n L c R e y tag P Q U)
theorem raw_eq (v : V) (causal : ∀ t∈good, ∀ j, c t j≠0 → j.val≤t)
    (align : Aligned P Q (OpMap.output U) c)
    (i : Fin k) (x : Fin ((B).cols H digitRounds (R.id i)).card)
    (j : Fin (BlockDraw.count n (physical n B c R e) i)) :
    (D).raw p i x j =
      (gapInt B n digitRounds c (R.row i (y i j)) ((e (R.id i)).symm x).val : ZMod p).val :=
  congrArg ZMod.val (entry e v (causal _ (mem_sdiff.mp (R.mem i (y i j))).1) align
    (R.label i (y i j)) x)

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

variable {g : Fin M → Fin q → ℤ}
    {F J : Finset (Fin M)} {δ : Fin M → ℝ}
    {L : Bins.Layout (Bins.enumTimes F) δ}
    {rep : ∀ b, ℕ → Fin (L.sizes b) → Fin (L.sizes b)}
    {α : Fin M → Fin M → ℚ} {w : J → ℕ} {r : ℕ}
    {tag : Fin M → Fin (matchingCount n)} {P Q : Fin M → IndexPair n}
    {U : Vertex n → Fin (q+F.card) → ℤ} {c : Fin M → F → ℤ}
    {R : RowPartition ((Bins.plan L α w rep r).kept n (Hpar n) good)
      ((Bins.plan L α w rep r).block (Hpar n)) k}
    {e : Order (Bins.plan L α w rep r) n}
    {y : (physical n (Bins.plan L α w rep r) c R e).Tape n}
    {s : Data}
local notation "B" => (Bins.plan L α w rep r)
local notation "H" => (Hpar n)
local notation "V" => Blocks.Valid B n H (digitDepth n) digitRounds good Subtype.val g c
local notation "D" => (model n L c R e y tag P Q U)
local notation "T" => (physical n B c R e)
set_option maxHeartbeats 1600000 in
theorem run (A : Program) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix A n))
    (hn : 50000≤n) (hf : 70≤A.factor) (hm : M≤n^2) (hc : matchingCount n≤n)
    (hq : q<sourceLimit n) (ql : q≤2*n) (gaps : F.card≤12*n)
    (rate : ∀ u≤sourceLimit n, PCols.liveLimit n u≤n)
    (v : V) (causal : ∀ t∈good, ∀ j, c t j≠0 → j.val≤t)
    (align : Aligned P Q (OpMap.output U) c)
    (bounds : BlockDraw.Bounds n T)
    (files : Files D s) (base : Base n s)
    (r35 : s.reg 35=F.card) (r38 : s.reg 38=k) (r55 : s.reg 55=q) :
    ∃ t≤34000000000*n^2, ∃ z, Exec A X Y tape generate s t z ∧ Stable s z 87 ∧
      Saved D s z.mem ∧ Files D z ∧
      ∀ i : Fin k, ∀ j : Fin (BlockDraw.count n T i), ∀ x,
        z.mem (word n (BlockDraw.off n T i.val+j.val) x.val)=
          ((gapMatrix n B c R e y i j x:ZMod (n^10))).val := by
  have sp : Space n F.card q (n^10) (radix A n) := space A (by omega) hf (by omega)
  have le : 12*n≤n^2 := by rw [sq];exact Nat.mul_le_mul_right _ (by omega)
  have piv : (B).P.card≤2*n := v.basis.size.trans ql
  have sum : (∑ i, (T).q i)≤30002*n := physical_count piv (by simpa using gaps)
  have ids : ∀ i, R.id i<n^2 := by
    intro i
    let j : Fin (R.m i) := ⟨0,R.pos i⟩
    rw [←R.label i j]
    exact (number_bound _ _).trans_lt ((v.rowBin _ (mem_sdiff.mp (R.mem i j)).1).trans_le
      (L.size.trans (gaps.trans le)))
  have ok : Valid n (radix A n) (D).F (D).ids :=
    ⟨by omega,hm,hc,radix_power_lt A n (by omega),bounds,ids,samples_bound v hq rate R e,sum⟩
  obtain ⟨t,ht,z,ez,sz,save,f,cols⟩ := generate_run A X Y tape sp ok files base r35 r38 r55
  exact ⟨t,ht,z,ez,sz,save,f,fun i j x => (cols i x j).trans (raw_eq v causal align i x j)⟩

end XYSort.RAM.GCols
end

-- Solutions.GramDual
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
local notation "a₀" => (arena S H n q₀ J.card)
local notation "f₀" => (G∪J)
local notation "dbl₀" => (Dual.fullMap tag P Q D T hp (Bins.enumTimes f₀))
local notation "view₀" => (GCols.model (α:=α) (w:=formWeights tag P Q D T hp J)
  (rep:=reps n L) (r:=chosenPeriod n L (formWeights tag P Q D T hp J) F₀)
  n L C₀ rowsPart e y tag P Q dbl₀)
local notation "wid₀" => (fullWidth S H n q₀ J.card)
def PanelFrame (n : ℕ) (v z : Data) :=
  ∀ j, j<n^6 → (j<24*n^5 ∨ 25*n^5≤j) → (j<100*n^5 ∨ 102*n^5≤j) →
    (j<260*n^5 ∨ 266*n^5≤j) → (j<310*n^5 ∨ 312*n^5≤j) → z.mem j=v.mem j

theorem PanelFrame.low (f : PanelFrame n v z) (hn : 5000≤n) (j) (hj : j<21*n^5) :
    z.mem j=v.mem j := by
  obtain ⟨_,_,_,_,p5,_⟩ := cap_powers hn
  exact f _ (by omega) (by omega) (by omega) (by omega) (by omega)

theorem PanelFrame.mid (f : PanelFrame n v z) (hn : 5000≤n) (j)
    (hj : 200*n^5≤j) (hi : j<247*n^5) : z.mem j=v.mem j := by
  obtain ⟨_,_,_,_,p5,_⟩ := cap_powers hn
  exact f _ (by omega) (by omega) (by omega) (by omega) (by omega)

theorem Sampled.pcolSpace (h : Sampled S H s v tag P Q D T hp G J α L rowsPart e y)
    (ph : Supported S H n U) (hm : M≤n^2) (old : Recovered U s B D T hp G J α) :
    PCols.Space m₀ (radix U n) := by
  have hn := ph.large
  have cnt := (old.extended (by omega) ph.few).gapCount
  exact (h.site old (by omega) hm).space_of_cols (h.matrix old) hn hm ph.rad h.bounds
    (old.selection.basis.size.trans old.small) (by simpa only [Fintype.card_coe] using cnt)

theorem Sampled.validRows (h : Sampled S H s v tag P Q D T hp G J α L rowsPart e y)
    (ph : Supported S H n U) (hm : M≤n^2) (old : Recovered U s B D T hp G J α) :
    GCols.Valid n (radix U n) D₀ rowsPart.id := by
  have hn := ph.large
  have sp := h.pcolSpace ph hm old
  exact ⟨sp.hn,hm,ph.hc,ph.sp.rad,h.bounds,sp.ids,
    GCols.samples_bound (h.matrix old) old.selection.system.inputCount ph.live rowsPart e,h.total⟩

set_option maxHeartbeats 1200000 in
theorem Sampled.files (h : Sampled S H s v tag P Q D T hp G J α L rowsPart e y)
    (ph : Supported S H n U) (hm : M≤n^2) (old : Recovered U s B D T hp G J α)
    (frame : PanelFrame n v z) (code : Dual.Compiled z tag P Q dbl₀) : GCols.Files view₀ z := by
  have hn := ph.large
  have sys := old.extended (by omega) ph.few
  have g := sys.gapCount
  have q := old.small
  have jm := old.selection.basis.size.trans q
  have sp := GCols.space U (by omega) ph.toPhase.factor
    (by omega : q₀+(f₀).card≤14*n)
  have sm : GCols.Samples n v y rowsPart.id := ⟨h.widths,h.part.ids,h.calls,h.part.atRow⟩
  have loc := GCols.located e h.survey.built h.survey.rep (fun _ _ _ => rfl)
    h.survey.tab h.survey.nums hn g jm
  have mid := frame.mid (by omega)
  have low := frame.low (by omega)
  obtain ⟨p1,p2,p3,p4,_⟩ := cap_powers ph.toPhase.big
  refine ⟨sm.move (h.validRows ph hm old) (fun j lo hi => mid _ lo (by omega)),
    loc.move sp (fun j lo hi => mid _ (by omega) (by omega)),?_,code⟩
  exact links_move old.links hm (by omega) (fun j hi =>
    (low j (by unfold ptrP at hi;omega)).trans (h.survey.frame _ (by unfold ptrP at hi;omega)))

theorem Sampled.compile (h : Sampled S H s v tag P Q D T hp G J α L rowsPart e y)
    (ph : Supported S H n U) (hm : M≤n^2) (old : Recovered U s B D T hp G J α)
    (frame : PanelFrame n v z) (ret : PCols.Retain v z) (X Y : Fin n → ℝ)
    (tape : ℕ → Fin (radix U n)) :
    ∃ t≤2001*n^2, ∃ u, Exec U X Y tape Dual.compile z t u ∧
      MS.Frame z u (100*n^5) (2*n^5) ∧ Pins u n M (f₀).card l q₀ J.card wid₀ ∧
      u.reg 55=q₀ ∧ u.reg 172=L.N ∧ Dual.Compiled u tag P Q dbl₀ := by
  have hn := ph.toPhase.big
  have count : (f₀).card≤M := by simpa using card_le_univ f₀
  have sp := Bins.space_of ph.toPhase.factor hn hm count
  have sort := h.survey.built.list.move (z:=z) sp
    (fun j lo hi => frame.mid hn _ (by omega) (by omega))
  have base : Base n z := ⟨(ret _ (by decide)).trans h.survey.base.1,
    (ret _ (by decide)).trans h.survey.base.2.1,(ret _ (by decide)).trans h.survey.base.2.2⟩
  have src := old.small
  have small := sp.small
  have len : z.reg 38=l := (ret _ (by decide)).trans h.part.length
  have fit : l≤n^2 := h.bounds.num
  have cap := ph.sp.top
  obtain ⟨t,ht,u,eu,ku,fu,r34,r35,r38,r55,compiled⟩ :=
    Dual.compile_recovered U X Y tape old hn ph.sp.rad ph.hc hm (by omega)
      (fun j hi => (frame.low hn j hi).trans (h.survey.frame _ (by omega))) base sort
      ((ret _ (by decide)).trans h.survey.built.count) (by omega)
  refine ⟨t,ht,u,eu,fu,⟨UF.base_eq base ku,r34,r35,r38.trans len,?_,?_,?_⟩,r55,(ku 172 (by decide)).trans ((ret 172 (by decide)).trans h.bins),compiled⟩
  · exact (ku _ (by decide)).trans ((ret _ (by decide)).trans h.source)
  · exact (ku _ (by decide)).trans ((ret _ (by decide)).trans h.width)
  · exact (ku _ (by decide)).trans ((ret _ (by decide)).trans h.rank)

end
end XYSort.RAM.Request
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

-- Solutions.GramBoth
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
local notation "a₀" => (arena S H n q₀ J.card)
local notation "f₀" => (G∪J)
local notation "dbl₀" => (Dual.fullMap tag P Q D T hp (Bins.enumTimes f₀))
local notation "view₀" => (GCols.model (α:=α) (w:=formWeights tag P Q D T hp J)
  (rep:=reps n L) (r:=chosenPeriod n L (formWeights tag P Q D T hp J) F₀)
  n L C₀ rowsPart e y tag P Q dbl₀)
local notation "wid₀" => (fullWidth S H n q₀ J.card)
theorem both_time {a b c : ℕ} (hn : 5000≤n) (ha : a≤PCols.buildFactor S H*n^2)
    (hb : b≤2001*n^2) (hc : c≤34000000000*n^2) :
    a+(b+(Bins.prepTime n+8+(c+4))) ≤ bothFactor S H*n^2 := by
  have le : n≤n^2 := Nat.le_self_pow (by decide) _
  have := Bins.prep_time (n:=n) (by omega)
  unfold bothFactor
  rw [Nat.add_mul]
  omega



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
local notation "a₀" => (arena S H n q₀ J.card)
local notation "f₀" => (G∪J)
local notation "dbl₀" => (Dual.fullMap tag P Q D T hp (Bins.enumTimes f₀))
local notation "view₀" => (GCols.model (α:=α) (w:=formWeights tag P Q D T hp J)
  (rep:=reps n L) (r:=chosenPeriod n L (formWeights tag P Q D T hp J) F₀)
  n L C₀ rowsPart e y tag P Q dbl₀)
local notation "wid₀" => (fullWidth S H n q₀ J.card)
set_option maxHeartbeats 3200000 in
theorem solution (h : Sampled S H s v tag P Q D T hp G J α L rowsPart e y)
    (old : Recovered U s B D T hp G J α) (ph : Supported S H n U)
    (hm : M≤n^2) (X Y : Fin n → ℝ) (tape : ℕ → Fin (radix U n)) :
    ∃ t≤bothFactor S H*n^2, ∃ z, Exec U X Y tape (both S H) v t z ∧ Panel h z := by
  have hn := ph.toPhase.big
  have sys := old.extended (by omega) ph.few
  have g := sys.gapCount
  have q := old.small
  have hg : (f₀).card≤n^2 := (show (f₀).card≤M by simpa using card_le_univ f₀).trans hm
  have hl : l≤n^2 := h.bounds.num
  have sp := GCols.space U hn ph.toPhase.factor (by omega : q₀+(f₀).card≤14*n)
  obtain ⟨p1,p2,p3,p4,p5,_⟩ := cap_powers hn
  obtain ⟨a,ha,o,eo,ko,fo,frozen⟩ := h.pcol old ph hm X Y tape
  obtain ⟨b,hb,w,ew,fw,pins,w55,w172,code⟩ := h.compile ph hm old fo ko X Y (dropTape tape a)
  let τ := dropTape (dropTape tape a) b
  obtain ⟨u,eu,mu,u35,u38,u55,u172,stash⟩ :=
    push_run U X Y τ ph.toPhase hm hg hl q pins w55
  have panel : PanelFrame n v u := by
    intro j hi p r l t
    rw [mu,fw _ (by omega)]
    exact fo _ hi p r l t
  have files := h.files ph hm old panel (code.move (by omega) (fun _ _ _ => congrFun mu _))
  let σ := dropTape τ (Bins.prepTime n+8)
  obtain ⟨c,hc,d,ed,kd,save,fd,cols⟩ := GCols.run U X Y σ ph.large ph.toPhase.factor hm ph.hc
    old.selection.system.inputCount q g ph.live (h.matrix old) sys.causal
    (GCols.aligned_mixed tag P Q D T hp f₀) h.bounds files stash.base u35 u38 u55
  obtain ⟨z,ez,mz,z172,pz,root,log,ratio⟩ := pop_run U X Y (dropTape σ c) ph.sp.rad hn hm hg hl q
    (stash.move kd)
  have frame : ColumnFrame n v z := by
    intro j hj p r g l t
    rw [mz,save.frame _ r g,panel _ hj p r l t]
  have fz : GCols.Files view₀ z := GCols.Saved.files sp (h.validRows ph hm old) files
    (by rw [mz]; exact save)
  have hw : 0<J.card → (a₀).q≤n :=
    fun pos => ph.ad.width _ _ old.selection.system.inputCount.le pos old.selection.basis.size
  have zone (j) (lo : 214*n^5≤j) (hi : j<247*n^5) : z.mem j=v.mem j :=
    frame j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have site := (h.site old hn hm).move (z:=z) hn hm (fun j lo hi =>
    frame j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) zone
  refine ⟨a+(b+(Bins.prepTime n+8+(c+4))),both_time hn ha hb hc,z,.seq eo (.seq ew (.seq eu
    (.seq ed ez))),frame,⟨pz.base,pz.count,pz.gaps,pz.dim,pz.wide,pz.rank,log,root,ratio,
    fz.rows.block,fz.rows.count⟩,pz.rows,z172.trans ((kd 172 (by decide)).trans (u172.trans w172)),
    ?_,site,frozen.move (h.pcolSpace ph hm old) hw ?_,fz,?_⟩
  · intro i hi
    have sz : (A₀).N≤n^2 := L.size.trans hg
    exact (zone _ (by omega) (by omega)).trans (h.survey.weights _ hi)
  · intro j lo hi
    rw [mz,save.frame _ (by omega) (by omega),mu,fw _ (by omega)]
  · rw [mz]
    exact cols
end
end
