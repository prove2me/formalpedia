-- Prove2me | solution 1 for LearnFairAlloc.theorem_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:41:55.336891+00:00
-- url     : https://prove2.me/submissions/c99475ef-d862-43f0-aa02-777012353a23

import Mathlib
import Definitions.hex_67.hex_53.Def_LearnFairAlloc_Model
import Theorems.hex_e7.hex_09.Thm_LearnFairAlloc_kuhn_complete_room_exists

open ContiguousCake597.Approximate.MEM

namespace T3Aux

/-! ### Cuts -/

theorem cut_zero {d : ℕ} (M : ℕ) (y : Fin d → ℕ) : cut M y 0 = 0 := by
  unfold cut; simp

theorem cut_last {d : ℕ} (M : ℕ) (y : Fin d → ℕ) : cut M y (d + 1) = M := by
  unfold cut; rw [dif_neg (by omega), if_neg (by omega)]

theorem cut_le_of_le {d : ℕ} (M : ℕ) (y y' : Fin d → ℕ) (h : ∀ i, y i ≤ y' i) (j : ℕ) :
    cut M y j ≤ cut M y' j := by
  unfold cut; split_ifs <;> first | exact h _ | omega

theorem cut_le_succ {d : ℕ} (M : ℕ) (y y' : Fin d → ℕ) (h : ∀ i, y i ≤ y' i + 1) (j : ℕ) :
    cut M y j ≤ cut M y' j + 1 := by
  unfold cut; split_ifs <;> first | exact h _ | omega

theorem cut_mono {d : ℕ} (M : ℕ) (y : Fin d → ℕ) (hy : InDelta M y) {j j' : ℕ} (hj : j ≤ j') :
    cut M y j ≤ cut M y j' := by
  unfold cut
  split_ifs <;> first | omega | exact hy.1 (Fin.mk_le_mk.2 (by omega)) | exact hy.2 _

/-! ### Abstract cut families -/

/-- Bundle `b` at vertex `t` of a cut family `C`: items `x` with `C t b < 2x+1 < C t (b+1)`. -/
def bun (m : ℕ) (C : ℕ → ℕ → ℕ) (t b : ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun x => C t b < 2 * x.val + 1 ∧ 2 * x.val + 1 < C t (b + 1)

theorem mem_bun {m : ℕ} {C : ℕ → ℕ → ℕ} {t b : ℕ} {x : Fin m} :
    x ∈ bun m C t b ↔ C t b < 2 * x.val + 1 ∧ 2 * x.val + 1 < C t (b + 1) := by
  simp [bun]

theorem bun_disj {m d : ℕ} {C : ℕ → ℕ → ℕ}
    (hstep : ∀ t t' j, C t j ≤ C t' j + 1)
    (hjmono : ∀ t, t ≤ d → ∀ j j', j ≤ j' → C t j ≤ C t j')
    {t t' b b' : ℕ} (ht : t ≤ d) (ht' : t' ≤ d) (hb : b ≠ b') :
    Disjoint (bun m C t b) (bun m C t' b') := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  rw [mem_bun] at hx hx'
  rcases Nat.lt_or_gt_of_ne hb with h | h
  · have h1 := hjmono t' ht' (b + 1) b' (by omega)
    have h2 := hstep t t' (b + 1)
    omega
  · have h1 := hjmono t ht (b' + 1) b (by omega)
    have h2 := hstep t' t (b' + 1)
    omega

theorem bun_lose {m : ℕ} {C : ℕ → ℕ → ℕ}
    (hmono : ∀ t t' j, t ≤ t' → C t j ≤ C t' j)
    (hstep : ∀ t t' j, C t j ≤ C t' j + 1) (t0 t b : ℕ) :
    (bun m C t0 b \ bun m C t b).card ≤ 1 := by
  rw [Finset.card_le_one]
  have key : ∀ x ∈ bun m C t0 b \ bun m C t b,
      (C t0 b + 1 = 2 * x.val + 1 ∧ t0 < t) ∨ (C t0 (b + 1) = 2 * x.val + 2 ∧ t < t0) := by
    intro x hx
    rw [Finset.mem_sdiff, mem_bun, mem_bun] at hx
    have h1 := hstep t t0 b
    have h2 := hstep t0 t (b + 1)
    rcases le_total t t0 with h | h
    · have h3 := hmono t t0 b h
      have h4 := hmono t t0 (b + 1) h
      rcases Nat.lt_or_ge t t0 with h' | h'
      · omega
      · have : t = t0 := le_antisymm h h'
        subst this; omega
    · have h3 := hmono t0 t b h
      have h4 := hmono t0 t (b + 1) h
      rcases Nat.lt_or_ge t0 t with h' | h'
      · omega
      · have : t = t0 := le_antisymm h' h
        subst this; omega
  intro x hx x' hx'
  have k1 := key x hx
  have k2 := key x' hx'
  apply Fin.ext
  omega

open Classical in
/-- Basic bundle of piece `b`: items in bundle `b` at every vertex `t ≤ d`. -/
noncomputable def Bs (m d : ℕ) (C : ℕ → ℕ → ℕ) (b : ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun x => ∀ t ∈ Finset.range (d + 1), x ∈ bun m C t b

open Classical in
/-- Boundary items: items in no basic bundle. -/
noncomputable def Rs (m d : ℕ) (C : ℕ → ℕ → ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun x => ∀ b ∈ Finset.range (d + 1), x ∉ Bs m d C b

theorem Bs_sub {m d : ℕ} {C : ℕ → ℕ → ℕ} {t b : ℕ} (ht : t ≤ d) :
    Bs m d C b ⊆ bun m C t b := by
  intro x hx
  simp only [Bs, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  exact hx t (Finset.mem_range.2 (by omega))

theorem Rs_card {m d : ℕ} {C : ℕ → ℕ → ℕ}
    (hmono : ∀ t t' j, t ≤ t' → C t j ≤ C t' j)
    (hstep : ∀ t t' j, C t j ≤ C t' j + 1)
    (hzero : ∀ t, C t 0 = 0) (hlast : C 0 (d + 1) = 2 * m) :
    (Rs m d C).card ≤ d := by
  classical
  have hex : ∀ x ∈ Rs m d C, ∃ j, j ∈ Finset.Icc 1 d ∧ (C 0 j = 2 * x.val ∨ C 0 j = 2 * x.val + 1) := by
    intro x hx
    by_contra hne
    push Not at hne
    simp only [Rs, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    let S := (Finset.range (d + 1)).filter fun j => C 0 j < 2 * x.val + 1
    have hS : S.Nonempty := ⟨0, by simp [S, hzero]⟩
    set b0 := S.max' hS with hb0
    have hb0S : b0 ∈ S := S.max'_mem hS
    simp only [S, Finset.mem_filter, Finset.mem_range] at hb0S
    have hright : 2 * x.val + 2 ≤ C 0 (b0 + 1) := by
      rcases Nat.lt_or_ge (b0 + 1) (d + 1) with h | h
      · have hnot : ¬ C 0 (b0 + 1) < 2 * x.val + 1 := by
          intro hlt
          have : b0 + 1 ≤ b0 := S.le_max' _ (by simp [S, hlt]; omega)
          omega
        have := hne (b0 + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
        omega
      · have : b0 + 1 = d + 1 := by omega
        rw [this, hlast]; omega
    apply hx b0 (Finset.mem_range.2 hb0S.1)
    simp only [Bs, Finset.mem_filter, Finset.mem_univ, true_and]
    intro t _
    rw [mem_bun]
    constructor
    · rcases Nat.eq_zero_or_pos b0 with h | h
      · rw [h, hzero]; omega
      · have := hne b0 (Finset.mem_Icc.2 ⟨h, by omega⟩)
        have := hstep t 0 b0
        omega
    · have := hmono 0 t (b0 + 1) (Nat.zero_le _)
      omega
  choose! f hf using hex
  calc (Rs m d C).card ≤ (Finset.Icc 1 d).card := by
        apply Finset.card_le_card_of_injOn f (fun x hx => (hf x hx).1)
        intro x hx x' hx' hxx
        have h1 := (hf x hx).2
        have h2 := (hf x' hx').2
        rw [hxx] at h1
        apply Fin.ext
        omega
    _ = d := by simp

/-! ### The allocation from a fully labelled simplex -/

theorem assemble {n m d : ℕ} (C : ℕ → ℕ → ℕ)
    (hmono : ∀ t t' j, t ≤ t' → C t j ≤ C t' j)
    (hstep : ∀ t t' j, C t j ≤ C t' j + 1)
    (hjmono : ∀ t, t ≤ d → ∀ j j', j ≤ j' → C t j ≤ C t j')
    (hzero : ∀ t, C t 0 = 0) (hlast : C 0 (d + 1) = 2 * m)
    (hnd : n = d + 1)
    (v : Fin n → Finset (Fin m) → ℝ) (hv : ∀ i, LearnFairAlloc.IsMonotoneGoodsValuation (v i))
    (φ σ : Fin n → ℕ) (hφ : ∀ a, φ a ≤ d) (hσ : ∀ a, σ a ≤ d)
    (hσinj : Function.Injective σ)
    (hpref : ∀ a, ∀ b ≤ d, v a (bun m C (φ a) b) ≤ v a (bun m C (φ a) (σ a))) :
    ∃ A : Fin n → Finset (Fin m), LearnFairAlloc.IsAllocation A ∧
      LearnFairAlloc.IsAlmostContiguous A ∧ LearnFairAlloc.IsEF1 v A := by
  classical
  subst hnd
  -- σ is onto the pieces
  have hσsurj : ∀ b ≤ d, ∃ a, σ a = b := by
    let σ' : Fin (d + 1) → Fin (d + 1) := fun a => ⟨σ a, by have := hσ a; omega⟩
    have hinj : Function.Injective σ' := by
      intro a a' h
      exact hσinj (congrArg Fin.val h)
    have hsurj := Finite.surjective_of_injective hinj
    intro b hb
    obtain ⟨a, ha⟩ := hsurj ⟨b, by omega⟩
    exact ⟨a, congrArg Fin.val ha⟩
  set D : Fin (d + 1) → Finset (Fin m) := fun a => bun m C (φ a) (σ a) with hD
  have hDdisj : ∀ a a', a ≠ a' → Disjoint (D a) (D a') := by
    intro a a' h
    exact bun_disj hstep hjmono (hφ a) (hφ a') (fun h' => h (hσinj h'))
  set Rset := Rs m d C with hRset
  set Lf := Rset \ Finset.univ.biUnion D with hLf
  set Z := Finset.univ.filter fun a => D a ⊆ Bs m d C (σ a) with hZ
  -- counting
  have hcount : Lf.card ≤ Z.card := by
    have hnZ : ∀ a ∉ Z, ∃ x, x ∈ D a ∧ x ∈ Rset := by
      intro a ha
      simp only [hZ, Finset.mem_filter, Finset.mem_univ, true_and, Finset.not_subset] at ha
      obtain ⟨x, hxD, hxB⟩ := ha
      refine ⟨x, hxD, ?_⟩
      simp only [hRset, Rs, Finset.mem_filter, Finset.mem_univ, true_and]
      intro b hb hxb
      by_cases hbσ : b = σ a
      · exact hxB (hbσ ▸ hxb)
      · have hb' : b ≤ d := by have := Finset.mem_range.1 hb; omega
        have h1 : x ∈ bun m C (φ a) b := Bs_sub (hφ a) hxb
        exact Finset.disjoint_left.1 (bun_disj hstep hjmono (hφ a) (hφ a) hbσ) h1 hxD
    rcases isEmpty_or_nonempty (Fin m) with hm | hm
    · simp [Finset.eq_empty_of_isEmpty Lf]
    choose! g hg using hnZ
    have hle : (Finset.univ \ Z).card ≤ (Rset \ Lf).card := by
      apply Finset.card_le_card_of_injOn g
      · intro a ha
        have ha' : a ∉ Z := by simpa using ha
        have := hg a ha'
        simp only [Finset.mem_coe, hLf, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_univ,
          true_and, not_not]
        exact ⟨this.2, fun h => h.2 ⟨a, this.1⟩⟩
      · intro a ha a' ha' h
        have ha1 : a ∉ Z := by simpa using ha
        have ha2 : a' ∉ Z := by simpa using ha'
        by_contra hne
        have h1 := (hg a ha1).1
        have h2 := (hg a' ha2).1
        rw [h] at h1
        exact Finset.disjoint_left.1 (hDdisj a a' hne) h1 h2
    have hR : Rset.card ≤ d := Rs_card hmono hstep hzero hlast
    have hLR : Lf ⊆ Rset := Finset.sdiff_subset
    have e1 : (Rset \ Lf).card = Rset.card - Lf.card := Finset.card_sdiff_of_subset hLR
    have e2 : (Finset.univ \ Z).card + Z.card = d + 1 := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Z); simpa using this
    have e3 := Finset.card_le_card hLR
    have e4 : Z.card ≤ d + 1 := by
      have := Finset.card_le_univ Z; simpa using this
    omega
  -- an injection of the leftover items into Z
  obtain ⟨e⟩ : Nonempty (↥Lf ↪ ↥Z) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hcount)
  let gx : Fin m → Fin (d + 1) := fun x => if h : x ∈ Lf then (e ⟨x, h⟩).1 else 0
  set E : Fin (d + 1) → Finset (Fin m) := fun a => Lf.filter fun x => gx x = a with hE
  have hEsub : ∀ a, E a ⊆ Lf := fun a => Finset.filter_subset _ _
  have hEone : ∀ a, ∀ x ∈ E a, ∀ x' ∈ E a, x = x' := by
    intro a x hx x' hx'
    simp only [hE, Finset.mem_filter] at hx hx'
    have h1 : gx x = gx x' := hx.2.trans hx'.2.symm
    simp only [gx, dif_pos hx.1, dif_pos hx'.1] at h1
    have := e.injective (Subtype.ext h1)
    simpa using this
  have hEZ : ∀ a, (E a).Nonempty → a ∈ Z := by
    intro a ⟨x, hx⟩
    simp only [hE, Finset.mem_filter] at hx
    have : gx x = (e ⟨x, hx.1⟩).1 := by simp [gx, dif_pos hx.1]
    rw [← hx.2, this]
    exact (e ⟨x, hx.1⟩).2
  have hELf : ∀ a a', Disjoint (D a) (E a') := by
    intro a a'
    rw [Finset.disjoint_left]
    intro x hxD hxE
    have := hEsub a' hxE
    simp only [hLf, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_univ, true_and] at this
    exact this.2 ⟨a, hxD⟩
  set F : Fin (d + 1) → Finset (Fin m) := fun a => D a ∪ E a with hF
  have hFdisj : ∀ a a', a ≠ a' → Disjoint (F a) (F a') := by
    intro a a' h
    simp only [hF, Finset.disjoint_union_left, Finset.disjoint_union_right]
    refine ⟨⟨hDdisj a a' h, (hELf a' a).symm⟩, ⟨hELf a a', ?_⟩⟩
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [hE, Finset.mem_filter] at h1 h2
    exact h (h1.2.symm.trans h2.2)
  refine ⟨F, ⟨hFdisj, ?_⟩, ?_, ?_⟩
  · -- cover
    intro x
    by_cases hxR : x ∈ Rset
    · by_cases hxU : x ∈ Finset.univ.biUnion D
      · simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hxU
        obtain ⟨a, ha⟩ := hxU
        exact ⟨a, Finset.mem_union_left _ ha⟩
      · have hxL : x ∈ Lf := Finset.mem_sdiff.2 ⟨hxR, hxU⟩
        exact ⟨gx x, Finset.mem_union_right _ (by simp [hE, hxL])⟩
    · simp only [hRset, Rs, Finset.mem_filter, Finset.mem_univ, true_and, not_forall,
        not_not] at hxR
      obtain ⟨b, hb, hxb⟩ := hxR
      obtain ⟨a, ha⟩ := hσsurj b (by have := Finset.mem_range.1 hb; omega)
      refine ⟨a, Finset.mem_union_left _ ?_⟩
      have := Bs_sub (hφ a) hxb
      simp only [hD, ha]; exact this
  · -- almost contiguous
    intro a
    refine ⟨((C (φ a) (σ a) + 1) / 2 : ℕ), ((C (φ a) (σ a + 1) / 2 : ℕ) : ℤ) - 1, ?_, ?_⟩
    · intro x hx
      apply Finset.mem_union_left
      simp only [LearnFairAlloc.itv, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      simp only [hD, mem_bun]
      omega
    · have hsub : F a \ LearnFairAlloc.itv m ((C (φ a) (σ a) + 1) / 2 : ℕ)
          (((C (φ a) (σ a + 1) / 2 : ℕ) : ℤ) - 1) ⊆ E a := by
        intro x hx
        rw [Finset.mem_sdiff] at hx
        rcases Finset.mem_union.1 hx.1 with h | h
        · exfalso; apply hx.2
          simp only [hD, mem_bun] at h
          simp only [LearnFairAlloc.itv, Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        · exact h
      exact (Finset.card_le_card hsub).trans (Finset.card_le_one.2 (hEone a))
  · -- EF1
    intro i j hij
    obtain ⟨h1, h2⟩ := hij
    by_cases hij' : i = j
    · subst hij'; exact lt_irrefl _ h1
    set S := bun m C (φ i) (σ j) with hS
    have hvmono := (hv i).2.2
    have hSF : v i S ≤ v i (F i) :=
      (hpref i (σ j) (hσ j)).trans (hvmono _ _ Finset.subset_union_left)
    have key : F j ⊆ S ∨ ∃ z ∈ F j, (F j).erase z ⊆ S := by
      by_cases hjZ : j ∈ Z
      · have hDS : D j ⊆ S := by
          have : D j ⊆ Bs m d C (σ j) := by simpa [hZ] using hjZ
          exact this.trans (Bs_sub (hφ i))
        by_cases hEe : E j = ∅
        · left; simp only [hF, hEe, Finset.union_empty]; exact hDS
        · right
          obtain ⟨z, hz⟩ := Finset.nonempty_iff_ne_empty.2 hEe
          refine ⟨z, Finset.mem_union_right _ hz, ?_⟩
          intro y hy
          rw [Finset.mem_erase] at hy
          rcases Finset.mem_union.1 hy.2 with h | h
          · exact hDS h
          · exact absurd (hEone j y h z hz) hy.1
      · have hEe : E j = ∅ := by
          by_contra hne
          exact hjZ (hEZ j (Finset.nonempty_iff_ne_empty.2 hne))
        have hFj : F j = D j := by simp [hF, hEe]
        rw [hFj]
        have hl := bun_lose (m := m) hmono hstep (φ j) (φ i) (σ j)
        by_cases hd : bun m C (φ j) (σ j) \ S = ∅
        · left; exact Finset.sdiff_eq_empty_iff_subset.1 hd
        · right
          obtain ⟨z, hz⟩ := Finset.nonempty_iff_ne_empty.2 hd
          refine ⟨z, (Finset.mem_sdiff.1 hz).1, ?_⟩
          intro y hy
          rw [Finset.mem_erase] at hy
          by_contra hyS
          have hyd : y ∈ bun m C (φ j) (σ j) \ S := Finset.mem_sdiff.2 ⟨hy.2, hyS⟩
          exact hy.1 (Finset.card_le_one.1 hl y hyd z hz)
    rcases key with hk | ⟨z, hz, hk⟩
    · exact absurd (hSF.trans' (hvmono _ _ hk)) (not_le.2 h1)
    · have hzi : z ∉ F i := fun h => Finset.disjoint_left.1 (hFdisj j i (Ne.symm hij')) hz h
      have := h2 z (Finset.mem_union_right _ hz)
      rw [Finset.erase_eq_of_notMem hzi] at this
      exact absurd ((hvmono _ _ hk).trans hSF) (not_le.2 this)

/-! ### Labelling -/

def own {d : ℕ} (y : Fin d → ℕ) : Fin (d + 1) :=
  ⟨(∑ i, y i) % (d + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩

def cb (m M : ℕ) {d : ℕ} (y : Fin d → ℕ) (b : ℕ) : Finset (Fin m) :=
  bun m (fun _ j => cut M y j) 0 b

def Good (m M : ℕ) {d : ℕ} (v : Fin (d + 1) → Finset (Fin m) → ℝ) (y : Fin d → ℕ) (b : ℕ) : Prop :=
  b ≤ d ∧ cut M y b < cut M y (b + 1) ∧ ∀ b' ≤ d, v (own y) (cb m M y b') ≤ v (own y) (cb m M y b)

open Classical in
noncomputable def lab (m M : ℕ) {d : ℕ} (v : Fin (d + 1) → Finset (Fin m) → ℝ)
    (y : Fin d → ℕ) : ℕ :=
  if h : ∃ b, Good m M v y b then h.choose else 0

theorem good_exists {m M d : ℕ} (v : Fin (d + 1) → Finset (Fin m) → ℝ)
    (hv : ∀ i, LearnFairAlloc.IsMonotoneGoodsValuation (v i)) (hM : 1 ≤ M)
    (y : Fin d → ℕ) (hy : InDelta M y) : ∃ b, Good m M v y b := by
  obtain ⟨b, hb, hmax⟩ := Finset.exists_max_image (Finset.range (d + 1))
    (fun b => v (own y) (cb m M y b)) ⟨0, by simp⟩
  have hb' : b ≤ d := by have := Finset.mem_range.1 hb; omega
  by_cases hlt : cut M y b < cut M y (b + 1)
  · exact ⟨b, hb', hlt, fun b' hb'' => hmax b' (Finset.mem_range.2 (by omega))⟩
  · have hc : cut M y (b + 1) ≤ cut M y b := not_lt.1 hlt
    have hcb : cb m M y b = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro x hx
      rw [cb, mem_bun] at hx
      omega
    have hzero : v (own y) (cb m M y b) = 0 := by rw [hcb]; exact (hv _).1
    have hex : ∃ j ≤ d, cut M y j < cut M y (j + 1) := by
      by_contra hne
      push Not at hne
      have hind : ∀ j, j ≤ d + 1 → cut M y j ≤ 0 := by
        intro j
        induction j with
        | zero => intro _; rw [cut_zero]
        | succ j ih => intro hj; have := hne j (by omega); have := ih (by omega); omega
      have := hind (d + 1) le_rfl
      rw [cut_last] at this
      omega
    obtain ⟨j, hj, hjlt⟩ := hex
    refine ⟨j, hj, hjlt, fun b' hb'' => ?_⟩
    have h1 := hmax b' (Finset.mem_range.2 (by omega))
    rw [hzero] at h1
    exact h1.trans ((hv _).2.1 _)

theorem lab_spec {m M d : ℕ} (v : Fin (d + 1) → Finset (Fin m) → ℝ)
    (hv : ∀ i, LearnFairAlloc.IsMonotoneGoodsValuation (v i)) (hM : 1 ≤ M)
    (y : Fin d → ℕ) (hy : InDelta M y) : Good m M v y (lab m M v y) := by
  have h := good_exists v hv hM y hy
  unfold lab
  rw [dif_pos h]
  exact h.choose_spec

theorem lab_boundary {m M d : ℕ} (v : Fin (d + 1) → Finset (Fin m) → ℝ)
    (hv : ∀ i, LearnFairAlloc.IsMonotoneGoodsValuation (v i)) (hM : 1 ≤ M) :
    Boundary M (lab m M v) := by
  intro y hy
  have g := lab_spec v hv hM y hy
  refine ⟨g.1, fun j _ hc heq => ?_⟩
  have := g.2.1
  rw [heq] at this
  omega

theorem vert_sum {d : ℕ} (R : Room d) (t : ℕ) (ht : t ≤ d) :
    ∑ i, R.vert t i = ∑ i, R.x i + t := by
  simp only [Room.vert, Finset.sum_add_distrib, Finset.sum_boole]
  congr 1
  have : (Finset.univ.filter fun i => (R.π.symm i).val < t) =
      (Finset.univ.filter fun j : Fin d => j.val < t).map R.π.toEmbedding := by
    ext i
    rw [Finset.mem_map_equiv]
    simp
  simp only [Nat.cast_id]
  rw [this, Finset.card_map, Fin.card_filter_val_lt]
  omega

theorem exists_alloc (n m : ℕ) (hn : 0 < n) (v : Fin n → Finset (Fin m) → ℝ)
    (hv : ∀ i, LearnFairAlloc.IsMonotoneGoodsValuation (v i)) :
    ∃ A : Fin n → Finset (Fin m), LearnFairAlloc.IsAllocation A ∧
      LearnFairAlloc.IsAlmostContiguous A ∧ LearnFairAlloc.IsEF1 v A := by
  classical
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    refine ⟨fun _ => ∅, ⟨fun _ _ _ => by simp, fun x => x.elim0⟩, fun _ => ⟨0, 0, ?_, ?_⟩, ?_⟩
    · intro x; exact x.elim0
    · simp
    · intro i j h; exact lt_irrefl _ h.1
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  have hM : 1 ≤ 2 * m := by omega
  obtain ⟨R, hRc⟩ := LearnFairAlloc.kuhn_complete_room_exists (2 * m) (lab m (2 * m) v) hM
    (lab_boundary v hv hM)
  obtain ⟨⟨_, _, hvert, _⟩, hkd, hall⟩ := hRc
  let C : ℕ → ℕ → ℕ := fun t j => cut (2 * m) (R.vert t) j
  have hvt : ∀ t, t ≤ d → InDelta (2 * m) (R.vert t) := fun t ht => hvert t (by omega)
  have hmono : ∀ t t' j, t ≤ t' → C t j ≤ C t' j := by
    intro t t' j h
    apply cut_le_of_le
    intro i; simp only [Room.vert]; split_ifs <;> omega
  have hstep : ∀ t t' j, C t j ≤ C t' j + 1 := by
    intro t t' j
    apply cut_le_succ
    intro i; simp only [Room.vert]; split_ifs <;> omega
  have hjmono : ∀ t, t ≤ d → ∀ j j', j ≤ j' → C t j ≤ C t j' :=
    fun t ht j j' h => cut_mono _ _ (hvt t ht) h
  -- owners
  let own' : Fin (d + 1) → Fin (d + 1) := fun t => own (R.vert t.val)
  have hown' : Function.Injective own' := by
    intro t t' h
    have h1 := congrArg Fin.val h
    simp only [own', own, vert_sum R _ (by omega : t.val ≤ d),
      vert_sum R _ (by omega : t'.val ≤ d)] at h1
    have h2 : t.val ≡ t'.val [MOD d + 1] := Nat.ModEq.add_left_cancel' _ h1
    apply Fin.ext
    rw [Nat.ModEq, Nat.mod_eq_of_lt t.2, Nat.mod_eq_of_lt t'.2] at h2
    exact h2
  have hbij : Function.Bijective own' := ⟨hown', Finite.surjective_of_injective hown'⟩
  let ψ := (Equiv.ofBijective own' hbij).symm
  have hψ : ∀ a, own (R.vert (ψ a).val) = a := fun a => Equiv.ofBijective_apply_symm_apply _ hbij a
  -- labels
  let L : Fin (d + 1) → Fin (d + 1) := fun t =>
    ⟨lab m (2 * m) v (R.vert t.val), by
      have := (lab_spec v hv hM _ (hvt t.val (by omega))).1; omega⟩
  have hLs : Function.Surjective L := by
    intro c
    have := hall c.val (by omega)
    simp only [Room.labels, List.mem_map, List.mem_range] at this
    obtain ⟨j, hj, hjc⟩ := this
    exact ⟨⟨j, by omega⟩, Fin.ext hjc⟩
  have hLi : Function.Injective L := Finite.injective_iff_surjective.2 hLs
  refine assemble C hmono hstep hjmono (fun t => cut_zero _ _) (cut_last _ _) rfl v hv
    (fun a => (ψ a).val) (fun a => (L (ψ a)).val) (fun a => by omega) (fun a => by omega) ?_ ?_
  · intro a a' h
    exact ψ.injective (hLi (Fin.ext h))
  · intro a b hb
    have g := (lab_spec v hv hM _ (hvt (ψ a).val (by omega))).2.2 b hb
    rw [hψ a] at g
    exact g

end T3Aux

open T3Aux in
theorem solution (n m : ℕ) (hn : 0 < n) (v : Fin n → Finset (Fin m) → ℝ)
    (hv : ∀ i, LearnFairAlloc.IsMonotoneGoodsValuation (v i)) :
    ∃ A : Fin n → Finset (Fin m), LearnFairAlloc.IsAllocation A ∧
      LearnFairAlloc.IsAlmostContiguous A ∧ LearnFairAlloc.IsEF1 v A :=
  exists_alloc n m hn v hv
