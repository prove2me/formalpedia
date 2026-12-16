-- Prove2me | solution 1 for B3Overlap.second_size_iff
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-16T12:34:33.96541+00:00
-- url     : https://prove2.me/submissions/488dc23f-2788-4519-8d09-05d93438e4d3

import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Tactic.Ring
import Definitions.hex_7b.hex_44.Def_B3Rigidity
import Definitions.hex_d9.hex_2d.Def_B3Overlap

/-! Sharpness of the translate overlap bound for B₃ subsets of the integers. -/
namespace B3Overlap
open Finset Pointwise B3Rigidity


variable {A B C D : Finset ℤ} {x y : ℤ}

private lemma pair (h : IsB3 A) {a b c d : ℤ}
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (e : a + b = c + d) : a = c ∨ a = d := by
  have := h a ha b hb c hc c hc d hd c hc (by omega)
  omega

private lemma unpack {s : ℤ} (hs : s ∈ A + {x}) : ∃ a ∈ A, a + x = s := by
  simpa only [mem_add, mem_singleton, exists_eq_left] using hs

private lemma sparse (h : IsB3 A) (hne : x ≠ y) :
    #((A + {x}) ∩ (A + {y})) ≤ 1 := by
  apply card_le_one.mpr
  intro s hs t ht
  obtain ⟨a,ha,ea⟩ := unpack (mem_inter.mp hs).1
  obtain ⟨b,hb,eb⟩ := unpack (mem_inter.mp hs).2
  obtain ⟨c,hc,ec⟩ := unpack (mem_inter.mp ht).1
  obtain ⟨d,hd,ed⟩ := unpack (mem_inter.mp ht).2
  have := pair h ha hd hb hc (by omega)
  omega


-- An outside translate meets the entire double sumset in at most one point.
private lemma outside (h : IsB3 A) (hc : C ⊆ A) (hx : x ∉ A) :
    #((A + {x}) ∩ (A + C)) ≤ 1 := by
  apply card_le_one.mpr
  intro s hs t ht
  obtain ⟨a,ha,ea⟩ := unpack (mem_inter.mp hs).1
  obtain ⟨b,hb,c,hc',eb⟩ := mem_add.mp (mem_inter.mp hs).2
  obtain ⟨u,hu,eu⟩ := unpack (mem_inter.mp ht).1
  obtain ⟨v,hv,w,hw,ev⟩ := mem_add.mp (mem_inter.mp ht).2
  have eq := h a ha v hv w (hc hw) u hu b hb c (hc hc') (by omega)
  rcases eq with e | e | e
  · omega
  · exact (hx ((show c = x by omega) ▸ hc hc')).elim
  · exact (hx ((show b = x by omega) ▸ hb)).elim

private lemma insertSum (A C : Finset ℤ) (x : ℤ) :
    A + insert x C = (A + {x}) ∪ (A + C) := by
  rw [← add_union, singleton_union]

-- Adding the translates indexed by a subset of A gives an exact count.
private theorem inside (h : IsB3 A) (hc : C ⊆ A) :
    2 * #(A + C) + #C * #C = 2 * #A * #C + #C := by
  induction C using Finset.induction_on with
  | empty => simp
  | @insert x C hx ih =>
    obtain ⟨ha,hs⟩ := insert_subset_iff.mp hc
    specialize ih hs
    have eq : (A + {x}) ∩ (A + C) = C + {x} := by
      ext s
      constructor
      · intro hm
        obtain ⟨a,ha',ea⟩ := unpack (mem_inter.mp hm).1
        obtain ⟨b,hb,c,hc',eb⟩ := mem_add.mp (mem_inter.mp hm).2
        have e := pair h ha ha' hb (hs hc') (by omega)
        have ne : x ≠ c := fun he => hx (he.symm ▸ hc')
        exact mem_add.mpr ⟨c,hc',x,mem_singleton_self _,by omega⟩
      · intro hm
        obtain ⟨c,hc',rfl⟩ := unpack hm
        exact mem_inter.mpr ⟨add_mem_add (hs hc') (mem_singleton_self _),
          by rw [add_comm c x]; exact add_mem_add ha hc'⟩
    have hu := card_union_add_card_inter (A + {x}) (A + C)
    rw [eq,card_add_singleton,card_add_singleton,← insertSum] at hu
    rw [card_insert_of_notMem hx, Nat.mul_add, Nat.mul_one, Nat.add_mul,
        Nat.mul_add, Nat.mul_one, Nat.one_mul]
    omega


private lemma otherShifts (h : IsB3 A) (hx : x ∉ D) :
    #((A + {x}) ∩ (A + D)) ≤ #D := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert y D hy ih =>
    simp only [mem_insert, not_or] at hx
    rw [insertSum, inter_union_distrib_left,card_insert_of_notMem hy]
    exact (card_union_le _ _).trans (by have := sparse h hx.1; specialize ih hx.2; omega)


variable {k m : ℕ}


private theorem exists_maxOverlap (A B : Finset ℤ) : ∃ k, MaxOverlap A B k := by
  classical
  let F := (range (#B + 1)).filter fun i => ∃ t : ℤ, #(B ∩ (A + {t})) = i
  have mem (t : ℤ) : #(B ∩ (A + {t})) ∈ F :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (card_le_card inter_subset_left)), t,rfl⟩
  obtain ⟨k,hk,hmax⟩ := F.exists_max_image id ⟨_,mem 0⟩
  exact ⟨k,(mem_filter.mp hk).2,fun t => hmax _ (mem t)⟩

private lemma shift (B : Finset ℤ) (t : ℤ) :
    B + {t} + {-t} = B := by
  rw [add_assoc,singleton_add_singleton,add_neg_cancel,singleton_zero,add_zero]

private lemma splitMax (hm : MaxOverlap A B k) :
    ∃ t : ℤ, #((B + {t}) ∩ A) = k ∧ ∀ u : ℤ, #((B + {t}) ∩ (A + {u})) ≤ k := by
  obtain ⟨⟨t,ht⟩,hu⟩ := hm
  refine ⟨-t,?_,?_⟩
  · rw [← card_add_singleton (B ∩ (A + {t})) (-t),inter_add_singleton,shift] at ht
    exact ht
  · intro u
    rw [← card_add_singleton _ t,inter_add_singleton,add_assoc B,singleton_add_singleton,
        neg_add_cancel,singleton_zero,add_zero,add_assoc,singleton_add_singleton]
    exact hu _

private theorem noCollision (hm : ∀ t : ℤ, #(B ∩ (A + {t})) ≤ 1) :
    #(A + B) = #A * #B := by
  apply card_add_iff.mpr
  rintro ⟨a,b⟩ ⟨ha,hb⟩ ⟨c,d⟩ ⟨hc,hd⟩ e
  change a + b = c + d at e
  have eq : b = d := by
    apply card_le_one.mp (hm (b-c)) b (mem_inter.mpr ⟨hb,?_⟩) d (mem_inter.mpr ⟨hd,?_⟩)
    · exact mem_add.mpr ⟨c,hc,_,mem_singleton_self _,by omega⟩
    · exact mem_add.mpr ⟨a,ha,_,mem_singleton_self _,by omega⟩
  exact Prod.ext (show a = c by omega) eq

private lemma chooseStep (n : ℕ) : (n+1).choose 2 = n + n.choose 2 := by
  exact (Nat.choose_succ_succ n 1).trans (by rw [Nat.choose_one_right])

private lemma twice (n : ℕ) : 2 * n.choose 2 + n = n * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [chooseStep]
    simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one]
    omega

private lemma exactCount (h : IsB3 A) (hc : C ⊆ A) :
    #(A + C) + C.card.choose 2 = #A * #C := by
  have hi := inside h hc
  rw [Nat.mul_assoc] at hi
  have := twice #C
  omega

private lemma baseline (h : IsB3 A) (B : Finset ℤ) :
    #A * #B ≤ #(A + B) + B.card.choose 2 := by
  induction B using Finset.induction_on with
  | empty => simp
  | @insert x B hx ih =>
    have hi := otherShifts h hx
    have hu := card_union_add_card_inter (A + {x}) (A + B)
    rw [← insertSum,card_add_singleton] at hu
    rw [card_insert_of_notMem hx,chooseStep,Nat.mul_add,Nat.mul_one]
    omega

private lemma cross (h : IsB3 A) (hc : C ⊆ A) (hd : ∀ x ∈ D, x ∉ A) :
    #((A + D) ∩ (A + C)) ≤ #D := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert x D hx ih =>
    specialize ih (fun y hy => hd y (mem_insert_of_mem hy))
    rw [insertSum,union_inter_distrib_right,card_insert_of_notMem hx,add_comm D.card 1]
    exact (card_union_le _ _).trans (Nat.add_le_add (outside h hc (hd x (mem_insert_self _ _))) ih)

private lemma arithmetic (n k r : ℕ) (hk : 1 ≤ k) :
    n * (k+r) + r * (k-1) + k.choose 2 + r.choose 2 + r =
      n*k + n*r + (k+r).choose 2 := by
  have e : (k+r)*(k+r) = k*k + r*r + 2*(r*k) := by ring
  have := twice k
  have := twice r
  have := twice (k+r)
  have f : r * k = r * (k-1) + r := by rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hk]
  rw [Nat.mul_add]
  omega


-- The remainder can carry an additional gap s.
private lemma combine (h : IsB3 A) (hc : C ⊆ A) (hd : ∀ x ∈ D, x ∉ A)
    (hk : 1 ≤ #C) {s : ℕ} (hl : #A * #D + s ≤ #(A + D) + D.card.choose 2) :
    #A * (#C + #D) + #D * (#C-1) + s ≤ #(A + (C ∪ D)) + (#C + #D).choose 2 := by
  have he := arithmetic #A #C #D hk
  have hi := exactCount h hc
  have hx := cross h hc hd
  have hu := card_union_add_card_inter (A + D) (A + C)
  rw [union_comm,← add_union] at hu
  omega

private lemma transfer (h : IsB3 A) (hm : MaxOverlap A B k) (hk : 1 ≤ k)
    (s : ℕ) (H : ∀ D : Finset ℤ, #D = #B - k →
      (∀ t : ℤ, #(D ∩ (A + {t})) ≤ k) → #A * #D + s ≤ #(A + D) + D.card.choose 2) :
    #A * #B + (#B-k)*(k-1) + s ≤ #(A + B) + B.card.choose 2 := by
  obtain ⟨t,ht,hu⟩ := splitMax hm
  let E := B + {t}
  let C := E ∩ A
  let D := E \ C
  have hc : C ⊆ A := inter_subset_right
  have hs : C ⊆ E := inter_subset_left
  have hd : ∀ x ∈ D, x ∉ A := by
    intro x hx ha
    obtain ⟨hb,hn⟩ := mem_sdiff.mp hx
    exact hn (mem_inter.mpr ⟨hb,ha⟩)
  have he : #C + #D = #B := by
    rw [add_comm,card_sdiff_add_card_eq_card hs,card_add_singleton]
  change #C = k at ht
  have hd' : #D = #B - k := by omega
  have cap (u : ℤ) : #(D ∩ (A + {u})) ≤ k :=
    (card_le_card (inter_subset_inter sdiff_subset (Subset.refl _))).trans (hu u)
  have hf := combine h hc hd (by omega) (H D hd' cap)
  rw [he,show C ∪ D = E from union_sdiff_of_subset hs,ht,hd'] at hf
  unfold E at hf
  rwa [← add_assoc,card_add_singleton] at hf

private theorem overlap_bound (h : IsB3 A) (hm : MaxOverlap A B k) (hk : 1 ≤ k) :
    #A * #B + (#B-k)*(k-1) ≤ #(A + B) + B.card.choose 2 := by
  exact transfer h hm hk 0 (fun D _ _ => baseline h D)

private lemma gapIdentity (m k : ℕ) (hk : 2 ≤ k) (hl : k < m) :
    (m-k)*(k-1) = m-2 + (m-k-1)*(k-2) := by
  let i := m-k-1
  let j := k-2
  have e : (i+1)*(j+1) = i+j+1+i*j := by ring
  rw [show m-k = i+1 by unfold i; omega,show k-1 = j+1 by unfold j; omega,e]
  rw [Nat.add_sub_cancel]
  unfold i j
  omega

private theorem below_half (h : IsB3 A) (hm : MaxOverlap A B k) (hk : 2 ≤ k)
    (hsmall : 2*k < #B) :
    #A * #B + (#B-k)*(k-1) + (#B-k-2) ≤ #(A + B) + B.card.choose 2 := by
  apply transfer h hm (by omega)
  intro D hd cap
  obtain ⟨j,hj⟩ := exists_maxOverlap A D
  obtain ⟨t,ht⟩ := hj.1
  have hjk := cap t
  by_cases hj' : 2 ≤ j
  · have := overlap_bound h hj (by omega)
    have := gapIdentity #D j hj' (by omega)
    omega
  · rw [noCollision (A := A) (B := D) (fun u => (hj.2 u).trans (by omega))]
    have := twice #D
    have := Nat.mul_le_mul_right #D (show 3 ≤ #D by omega)
    omega


private lemma sparseSubset (h : IsB3 A) (hc : C ⊆ A) (hy : y ≠ 0) :
    #(C ∩ (A + {y})) ≤ 1 := by
  have hs := sparse h hy.symm
  rw [singleton_zero,add_zero] at hs
  exact (card_le_card (inter_subset_inter hc (Subset.refl _))).trans hs

-- Two pieces, one in A and one in A+t. In the tied case C must miss A+t.
private lemma twoPieces (h : IsB3 A) (hc : C ⊆ A) (hd : D ⊆ A + {x})
    (ho : ∀ z ∈ D, z ∉ A) (hk : 2 ≤ #C) (hr : #D ≤ #C)
    (tie : #D = #C → Disjoint C (A + {x})) : MaxOverlap A (C ∪ D) #C := by
  have ez : (C ∪ D) ∩ A = C := by
    ext z
    simp only [mem_inter,mem_union]
    exact ⟨fun ⟨hz,ha⟩ => hz.resolve_right (fun e => ho z e ha),fun hz => ⟨.inl hz,hc hz⟩⟩
  refine ⟨⟨0,by rw [singleton_zero,add_zero,ez]⟩,?_⟩
  intro u
  by_cases hu : u = 0
  · rw [hu,singleton_zero,add_zero,ez]
  rw [union_inter_distrib_right]
  apply (card_union_le _ _).trans
  have hs := sparseSubset h hc hu
  by_cases e : x = u
  · subst u
    have hl := card_le_card (show D ∩ (A + {x}) ⊆ D from inter_subset_left)
    by_cases eq : #D = #C
    · rw [disjoint_iff_inter_eq_empty.mp (tie eq),card_empty]
      omega
    · omega
  · have hl := (card_le_card (inter_subset_inter hd (Subset.refl (A + {u})))).trans (sparse h e)
    omega

private lemma build (h : IsB3 A) {S : Finset ℤ} {a c : ℤ}
    (hc : C ⊆ A) (hs : S ⊆ C) (hk : 2 ≤ #C) (ha : a ∈ A)
    (hca : c ∈ A) (hn : c ∉ C) (hne : a ≠ c) (tie : #S = #C → a ∉ C) :
    ∃ B, #B = #C + #S ∧ MaxOverlap A B #C ∧
      #(A + B) + B.card.choose 2 = #A * #B + #S * (#C-1) := by
  let t := a-c
  let D := S + {t}
  have hd : #D = #S := card_add_singleton _ _
  have sub : D ⊆ A + {t} := add_subset_add (hs.trans hc) (Subset.refl _)
  have ho : ∀ z ∈ D, z ∉ A := by
    intro z hz hza
    obtain ⟨s,hsc,rfl⟩ := unpack hz
    have ne : c ≠ s := fun e => hn (e.symm ▸ hs hsc)
    have := pair h hca hza (hc (hs hsc)) ha (by unfold t; omega)
    omega
  have dis : Disjoint C D := disjoint_left.mpr (fun z hz hzd => ho z hzd (hc hz))
  have tie' : #D = #C → Disjoint C (A + {t}) := by
    intro eq
    apply disjoint_left.mpr
    intro z hz hzt
    obtain ⟨s,hsa,rfl⟩ := unpack hzt
    have := pair h hca (hc hz) hsa ha (by unfold t; omega)
    exact tie (by omega) ((show s+t = a by unfold t; omega) ▸ hz)
  have hm := twoPieces h hc sub ho hk (hd.le.trans (card_le_card hs)) tie'
  refine ⟨C ∪ D,by rw [card_union_of_disjoint dis,hd],hm,?_⟩
  have lower : S + {a} ⊆ (A + D) ∩ (A + C) := by
    intro z hz
    obtain ⟨s,hsc,rfl⟩ := unpack hz
    refine mem_inter.mpr ⟨?_,?_⟩
    · exact mem_add.mpr ⟨c,hca,s+t,add_mem_add hsc (mem_singleton_self _),by unfold t; omega⟩
    · exact mem_add.mpr ⟨a,ha,s,hs hsc,add_comm _ _⟩
  have lo := card_le_card lower
  rw [card_add_singleton] at lo
  have hi := cross h hc ho
  have hu := card_union_add_card_inter (A + D) (A + C)
  rw [union_comm,← add_union,show #(A + D) = #(A + S) by
    unfold D; rw [← add_assoc,card_add_singleton]] at hu
  have := exactCount h hc
  have := exactCount h (hs.trans hc)
  have := arithmetic #A #C #S (by omega)
  rw [card_union_of_disjoint dis,hd]
  omega


/-- Exact attainability, with the binomial term moved left to avoid truncated subtraction. -/
private theorem half_overlap (h : IsB3 A) (hk : 2 ≤ k) (hkm : k ≤ m) (hm : m ≤ #A) :
    (∃ B : Finset ℤ, #B = m ∧ MaxOverlap A B k ∧
      #(A + B) + m.choose 2 = #A*m + (m-k)*(k-1)) ↔ m ≤ 2*k := by
  constructor
  · rintro ⟨B,hb,ho,he⟩
    by_contra! hsmall
    have hl := below_half h ho hk (by omega)
    rw [hb] at hl
    omega
  · intro hhalf
    obtain ⟨C,hc,hsize⟩ := exists_subset_card_eq (show k ≤ #A by omega)
    by_cases eq : m = k
    · have hmax : MaxOverlap A C k := by
        refine ⟨⟨0,by rw [singleton_zero,add_zero,inter_eq_left.mpr hc,hsize]⟩,
          fun u => (card_le_card inter_subset_left).trans hsize.le⟩
      refine ⟨C,by omega,hmax,?_⟩
      rw [eq,Nat.sub_self,zero_mul,add_zero,← hsize]
      exact exactCount h hc
    obtain ⟨S,hs,hr⟩ := exists_subset_card_eq (show m-k ≤ #C by omega)
    have hdiff := card_sdiff_of_subset hc
    obtain ⟨c,hc'⟩ := card_pos.mp (show 0 < #(A \ C) by omega)
    obtain ⟨hca,hn⟩ := mem_sdiff.mp hc'
    have pick : ∃ a ∈ A, a ≠ c ∧ (#S = #C → a ∉ C) := by
      by_cases tie : #S = #C
      · obtain ⟨a,ha⟩ := card_pos.mp (show 0 < #((A \ C).erase c) by
          rw [card_erase_of_mem hc']; omega)
        obtain ⟨hne,ha'⟩ := mem_erase.mp ha
        exact ⟨a,(mem_sdiff.mp ha').1,hne,fun _ => (mem_sdiff.mp ha').2⟩
      · obtain ⟨a,ha⟩ := card_pos.mp (show 0 < #C by omega)
        exact ⟨a,hc ha,fun e => hn (e ▸ ha),fun e => (tie e).elim⟩
    obtain ⟨a,ha,hne,htie⟩ := pick
    obtain ⟨B,hb,ho,he⟩ := build h hc hs (by omega) ha hca hn hne htie
    have hbm : #B = m := by omega
    rw [hbm,hr,hsize] at he
    rw [hsize] at ho
    exact ⟨B,hbm,ho,he⟩


private lemma triangular (n : ℕ) :
    n * (n+1) / 2 + n.choose 2 = n*n := by
  have := twice n
  rw [Nat.mul_add,Nat.mul_one]
  omega

private lemma secondOverlap (h : IsB3 A) (hn : 5 ≤ #A) (hb : #B = #A)
    (he : #(A + B) = #A * (#A+1) / 2 + #A - 2) (hm : MaxOverlap A B k) :
    k + 1 = #A := by
  have ht := triangular #A
  have hk : 2 ≤ k := by
    by_contra! hsmall
    have hc := noCollision (A := A) (B := B) (fun u => (hm.2 u).trans (by omega))
    rw [hb] at hc
    have := twice #A
    have := Nat.mul_le_mul_right #A hn
    omega
  obtain ⟨t,hsize,_⟩ := splitMax hm
  let E := B + {t}
  have hs : #E = #A := (card_add_singleton B t).trans hb
  have hl : k < #A := by
    by_contra! hbig
    have eq : E ∩ A = A := eq_of_subset_of_card_le inter_subset_right (hsize.ge.trans' hbig)
    have ea := eq_of_subset_of_card_le (show A ⊆ E by
      exact eq ▸ (show E ∩ A ⊆ E from inter_subset_left)) hs.le
    have hi := exactCount h (show E ⊆ A by rw [ea])
    rw [hs] at hi
    unfold E at hi
    rw [← add_assoc,card_add_singleton] at hi
    omega
  have hu := overlap_bound h hm (by omega)
  rw [hb,gapIdentity #A k hk hl] at hu
  by_cases e : k = 2
  · have hf := below_half h hm hk (by omega)
    rw [hb,e,show 2 - 1 = (1 : ℕ) by rfl,Nat.mul_one] at hf
    omega
  · by_contra ne
    have := Nat.mul_pos (show 0 < #A-k-1 by omega) (show 0 < k-2 by omega)
    omega

private lemma replacement (h : IsB3 A) (hn : 5 ≤ #A) {b : ℤ} (hb : b ∈ A) (hx : x ∉ A) :
    #(A + insert x (A.erase b)) = #A * (#A+1) / 2 + #A - 2 ↔
      ∃ u ∈ A, ∃ v ∈ A, ∃ w ∈ A, v ≠ b ∧ x = u + v - w := by
  let C := A.erase b
  have hc : C ⊆ A := erase_subset _ _
  have hs : #C + 1 = #A := by unfold C; rw [card_erase_of_mem hb]; omega
  have hi := exactCount h hc
  have ht := triangular #A
  have he : #A * #A = #A * #C + #A := by
    exact (congrArg (fun i => #A * i) hs.symm).trans (Nat.mul_succ _ _)
  have hj : A.card.choose 2 = #C + C.card.choose 2 := by rw [← hs,chooseStep]
  have hu := card_union_add_card_inter (A + {x}) (A + C)
  rw [← insertSum,card_add_singleton] at hu
  have hl := outside h hc hx
  change #(A + insert x C) = _ ↔ _
  constructor
  · intro eq
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < #((A + {x}) ∩ (A + C)) by omega)
    obtain ⟨w,hw,ew⟩ := unpack (mem_inter.mp hz).1
    obtain ⟨u,hu',v,hv,ev⟩ := mem_add.mp (mem_inter.mp hz).2
    exact ⟨u,hu',v,hc hv,w,hw,(mem_erase.mp hv).1,by omega⟩
  · rintro ⟨u,hu',v,hv,w,hw,hne,rfl⟩
    have hp : 0 < #((A + {u+v-w}) ∩ (A + C)) := by
      refine card_pos.mpr ⟨u+v,mem_inter.mpr ⟨?_,add_mem_add hu' (mem_erase.mpr ⟨hne,hv⟩)⟩⟩
      exact mem_add.mpr ⟨w,hw,_,mem_singleton_self _,by omega⟩
    omega


/-- Classification of all partners realizing the second smallest sumset size. -/
private theorem second_size_iff (h : IsB3 A) (hn : 5 ≤ #A) (hb : #B = #A) :
    #(A + B) = #A * (#A+1) / 2 + #A - 2 ↔
      ∃ t : ℤ, ∃ b ∈ A, ∃ x ∉ A, B + {t} = insert x (A.erase b) ∧
        ∃ u ∈ A, ∃ v ∈ A, ∃ w ∈ A, v ≠ b ∧ x = u + v - w := by
  constructor
  · intro he
    obtain ⟨k,hm⟩ := exists_maxOverlap A B
    have hk := secondOverlap h hn hb he hm
    obtain ⟨t,ht,_⟩ := splitMax hm
    let E := B + {t}
    let C := E ∩ A
    have hs : #E = #A := (card_add_singleton B t).trans hb
    change #C = k at ht
    have ha : C ⊆ A := inter_subset_right
    have hc : C ⊆ E := inter_subset_left
    obtain ⟨b,eb⟩ := card_eq_one.mp (show #(A \ C) = 1 by rw [card_sdiff_of_subset ha]; omega)
    obtain ⟨x,ex⟩ := card_eq_one.mp (show #(E \ C) = 1 by rw [card_sdiff_of_subset hc]; omega)
    have hba := (mem_sdiff.mp (show b ∈ A \ C by rw [eb]; simp)).1
    obtain ⟨hxe,hxc⟩ := mem_sdiff.mp (show x ∈ E \ C by rw [ex]; simp)
    have hx : x ∉ A := fun hxa => hxc (mem_inter.mpr ⟨hxe,hxa⟩)
    have ec : A.erase b = C := by
      ext z
      rw [mem_erase]
      have iff' : z ∈ A ∧ z ∉ C ↔ z = b := by rw [← mem_sdiff,eb,mem_singleton]
      have : z ∈ C → z ∈ A := fun hz => ha hz
      tauto
    have eq : B + {t} = insert x (A.erase b) := by
      rw [ec,← singleton_union,← ex,sdiff_union_of_subset hc]
    refine ⟨t,b,hba,x,hx,eq,(replacement h hn hba hx).mp ?_⟩
    rwa [← eq,← add_assoc,card_add_singleton]
  · rintro ⟨t,b,hba,x,hx,eq,hw⟩
    have := (replacement h hn hba hx).mpr hw
    rwa [← eq,← add_assoc,card_add_singleton] at this

end B3Overlap

open Finset Pointwise in
theorem solution {A B : Finset ℤ} (h : B3Rigidity.IsB3 A) (hn : 5 ≤ #A) (hb : #B = #A) :
    #(A + B) = #A * (#A + 1) / 2 + #A - 2 ↔
      ∃ t : ℤ, ∃ b ∈ A, ∃ x ∉ A, B + {t} = insert x (A.erase b) ∧
        ∃ u ∈ A, ∃ v ∈ A, ∃ w ∈ A, v ≠ b ∧ x = u + v - w :=
  B3Overlap.second_size_iff h hn hb
