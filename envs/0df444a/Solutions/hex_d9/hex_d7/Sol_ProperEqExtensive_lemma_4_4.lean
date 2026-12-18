-- Prove2me | solution 1 for ProperEqExtensive.lemma_4_4
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T04:51:36.996805+00:00
-- url     : https://prove2.me/submissions/aee111f5-ca1d-49ea-83d5-f3796fe92236

import Theorems.hex_dc.hex_5c.Thm_ProperEqExtensive_lemma_4_3

open ProperEqExtensive Classical

private lemma aff_pure {T : TFDP} {s : Fin T.m → ℝ} (hs : s ∈ T.pure) :
    s ∈ T.seqPoly ∧ ∀ a, s a = 0 ∨ s a = 1 := by
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hs
  exact ⟨(Finset.mem_filter.mp hv).2, fun a => by simp [TFDP.toReal]⟩

private lemma aff_mono {T : TFDP} {x : Fin T.m → ℝ} (hx : x ∈ T.seqPoly)
    {a b : Fin T.m} (h : T.Anc a b) : x b ≤ x a := by
  induction h with
  | refl => exact le_rfl
  | tail _ he ih =>
    obtain ⟨j, hd, rfl⟩ := he
    apply le_trans _ ih
    rw [hx.2.1 j]
    exact Finset.single_le_sum (fun i _ => hx.2.2 i)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩)

private lemma aff_sibling {T : TFDP} {x : Fin T.m → ℝ} {a t b : Fin T.m} {j : Fin T.k}
    (hx : x ∈ T.pureThrough a) (ha : T.dec a = some j) (ht : T.dec t = some j)
    (hne : a ≠ t) (hb : T.Anc t b) : x b = 0 := by
  obtain ⟨hp, hone⟩ := Finset.mem_filter.mp hx
  obtain ⟨hx, hbit⟩ := aff_pure hp
  have hsum : x a + x t ≤ x (T.parent j) := by
    rw [hx.2.1 j]
    exact Finset.add_le_sum (fun i _ => hx.2.2 i)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩) hne
  have hu : x (T.parent j) ≤ 1 := by rcases hbit (T.parent j) with h | h <;> simp [h]
  exact le_antisymm (by linarith only [hsum, hu, hone, aff_mono hx hb]) (hx.2.2 b)

-- All actions at the decisions on the path to t, including the siblings of path actions.
private noncomputable def aff_path (T : TFDP) (t : Fin T.m) : Finset (Fin T.m) :=
  Finset.univ.filter fun a => ∃ j, T.dec a = some j ∧ T.InSub j t

private lemma aff_path_step {T : TFDP} {t : Fin T.m} {j : Fin T.k} (ht : T.dec t = some j) :
    aff_path T t = aff_path T (T.parent j) ∪ T.acts j ∧
      Disjoint (aff_path T (T.parent j)) (T.acts j) := by
  constructor
  · ext a
    simp only [aff_path, TFDP.acts, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, hk, d, hd, hdt⟩
      rcases Relation.ReflTransGen.cases_tail hdt with rfl | ⟨c, hc, l, hl, rfl⟩
      · exact .inr (hk.trans (hd.symm.trans ht))
      · obtain rfl := Option.some.inj (ht.symm.trans hl)
        exact .inl ⟨k, hk, d, hd, hc⟩
    · rintro (⟨k, hk, d, hd, hdp⟩ | ha)
      · exact ⟨k, hk, d, hd, Relation.ReflTransGen.tail hdp ⟨j, ht, rfl⟩⟩
      · exact ⟨j, ha, t, ht, Relation.ReflTransGen.refl⟩
  · rw [Finset.disjoint_left]
    intro a ha hj
    obtain ⟨k, hk, d, hd, hdp⟩ := (Finset.mem_filter.mp ha).2
    obtain rfl := Option.some.inj (hk.symm.trans (Finset.mem_filter.mp hj).2)
    apply (T.depth_lt d _ hd).not_ge
    generalize T.parent k = p at hdp ⊢
    induction hdp with
    | refl => exact le_rfl
    | tail _ he ih =>
      obtain ⟨l, hl, rfl⟩ := he
      exact ih.trans (T.depth_lt _ l hl).le

private lemma aff_coord (T : TFDP) (sel : Fin T.m → Fin T.m → ℝ)
    (hsel : ∀ a, sel a ∈ T.pureThrough a)
    (hoff : ∀ a j, T.dec a = some j → ∀ b, ¬ T.InSub j b → sel a b = sel (T.parent j) b)
    (s : Fin T.m → ℝ) (hs : s ∈ T.seqPoly) (b : Fin T.m) :
    sel T.root b + ∑ a, s a * (sel a b - sel (T.pseq a) b) = s b := by
  let Δ (a : Fin T.m) := s a * (sel a b - sel (T.pseq a) b)
  -- The partial sum up to t vanishes if the strategy has already left the path to b.
  have path (t : Fin T.m) : T.Anc t b →
      sel T.root b + ∑ a ∈ aff_path T t, Δ a = s t * sel t b := by
    induction t using (measure T.depth).wf.induction
    rename_i t ih
    intro htb
    cases ht : T.dec t with
    | none =>
      have he : aff_path T t = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro a ha
        obtain ⟨k, _, d, hd, hdt⟩ := (Finset.mem_filter.mp ha).2
        rcases Relation.ReflTransGen.cases_tail hdt with rfl | ⟨_, _, l, hl, _⟩
        · rw [ht] at hd
          contradiction
        · rw [ht] at hl
          contradiction
      rw [he, Finset.sum_empty, add_zero, (T.dec_eq_none_iff t).mp ht, hs.1, one_mul]
    | some j =>
      have hpb : T.Anc (T.parent j) b := Relation.ReflTransGen.head ⟨j, ht, rfl⟩ htb
      have hsum : ∑ a ∈ T.acts j, Δ a = s t * sel t b - s (T.parent j) * sel (T.parent j) b := by
        calc
          _ = ∑ a ∈ T.acts j, (s a * sel a b - s a * sel (T.parent j) b) := by
            refine Finset.sum_congr rfl fun a ha => ?_
            simp [Δ, TFDP.pseq, (Finset.mem_filter.mp ha).2, mul_sub]
          _ = _ := by
            rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← hs.2.1 j]
            rw [Finset.sum_eq_single_of_mem t (show t ∈ T.acts j from
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)]
            intro a ha hne
            rw [aff_sibling (hsel a) (Finset.mem_filter.mp ha).2 ht hne htb, mul_zero]
      obtain ⟨he, hd⟩ := aff_path_step ht
      rw [he, Finset.sum_union hd, ← add_assoc, ih _ (T.depth_lt t j ht) hpb, hsum,
        add_sub_cancel]
  have hzero (a : Fin T.m) (_ : a ∈ Finset.univ) (ha : a ∉ aff_path T b) : Δ a = 0 := by
    cases hd : T.dec a with
    | none => simp [Δ, TFDP.pseq, hd]
    | some j =>
      have hn : ¬ T.InSub j b := fun h =>
        ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hd, h⟩)
      simp [Δ, TFDP.pseq, hd, hoff a j hd b hn]
  change sel T.root b + ∑ a, Δ a = s b
  rw [← Finset.sum_subset (Finset.subset_univ _) hzero, path b Relation.ReflTransGen.refl,
    (Finset.mem_filter.mp (hsel b)).2, mul_one]

theorem solution (T : TFDP) (u : Fin T.m → ℝ) (ε : ℝ) (xs : Fin T.m → ℝ)
    (sel : Fin T.m → (Fin T.m → ℝ)) (hctx : T.IsSec4Ctx u ε xs sel)
    (s : Fin T.m → ℝ) (hs : s ∈ T.pure) :
    ∃ c : (Fin T.m → ℝ) → ℝ, T.IsAffineRep sel s c := by
  obtain ⟨hx, hbit⟩ := aff_pure hs
  let D (a : Fin T.m) (v : Fin T.m → ℝ) : ℝ := if sel a = v then 1 else 0
  let c (v : Fin T.m → ℝ) := D T.root v + ∑ a, s a * (D a v - D (T.pseq a) v)
  -- Group repeated selectors once, for both coordinate and constant functions.
  have group (F : (Fin T.m → ℝ) → ℝ) :
      ∑ v ∈ T.basisB sel s, c v * F v =
        F (sel T.root) + ∑ a, s a * (F (sel a) - F (sel (T.pseq a))) := by
    have pick (a : Fin T.m) (ha : s a ≠ 0) :
        ∑ v ∈ T.basisB sel s, D a v * F v = F (sel a) := by
      have hm : sel a ∈ T.basisB sel s := Finset.mem_image.mpr
        ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩
      simp [D, ite_mul, hm]
    simp only [c, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    rw [pick T.root (by rw [hx.1]; exact one_ne_zero), Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : s a = 0
    · simp [ha]
    have hp : s (T.pseq a) ≠ 0 := by
      have hanc : T.Anc (T.pseq a) a := by
        cases hd : T.dec a with
        | none => simpa [TFDP.pseq, hd] using (show T.Anc a a from Relation.ReflTransGen.refl)
        | some j =>
          have h : T.Anc (T.parent j) a := Relation.ReflTransGen.single ⟨j, hd, rfl⟩
          simpa [TFDP.pseq, hd] using h
      exact ((lt_of_le_of_ne (hx.2.2 a) (Ne.symm ha)).trans_le (aff_mono hx hanc)).ne'
    simp only [mul_assoc, sub_mul, ← Finset.mul_sum, Finset.sum_sub_distrib,
      pick a ha, pick (T.pseq a) hp]
  refine ⟨c, ?_, ?_, ?_⟩
  · funext b
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine (group (fun v => v b)).trans ?_
    exact aff_coord T sel (fun a => (hctx.2.2 a).1)
      (fun a j hd => ((lemma_4_3 T u ε xs sel hctx a).2.2.2 j hd).1) s hx b
  · simpa using group (fun _ => 1)
  · intro v _
    let d (a : Fin T.m) := s a * (D a v - D (T.pseq a) v)
    have hz : d T.root = 0 := by
      simp [d, TFDP.pseq, (T.dec_eq_none_iff T.root).mpr rfl]
    have hd (a : Fin T.m) : |d a| ≤ 1 := by
      rcases hbit a with h | h
      · simp [d, h]
      · simp only [d, h, one_mul, D]
        split_ifs <;> norm_num
    have hr : |D T.root v| ≤ 1 := by unfold D; split <;> norm_num
    let A := Finset.univ.erase T.root
    have hcard : A.card + 1 = T.m := by
      simpa [A] using Finset.card_erase_add_one (Finset.mem_univ T.root)
    change |D T.root v + ∑ a, d a| ≤ T.m
    rw [← Finset.add_sum_erase _ d (Finset.mem_univ T.root), hz, zero_add]
    calc
      _ ≤ |D T.root v| + |∑ a ∈ A, d a| := abs_add_le _ _
      _ ≤ 1 + ∑ a ∈ A, |d a| := add_le_add hr (Finset.abs_sum_le_sum_abs d A)
      _ ≤ 1 + ∑ _a ∈ A, (1 : ℝ) := add_le_add le_rfl (Finset.sum_le_sum fun a _ => hd a)
      _ = T.m := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, add_comm]
        exact_mod_cast hcard
