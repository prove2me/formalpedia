-- Prove2me | solution 1 for ProperEqExtensive.lemma_4_3
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T04:50:29.646749+00:00
-- url     : https://prove2.me/submissions/88470396-df23-4232-baef-6a679b0715c3

import Definitions.hex_49.hex_30.Def_ProperEqExtensive_Mass
open ProperEqExtensive Filter Topology
noncomputable section
open Classical

private lemma pure_data (T : TFDP) (s : Fin T.m → ℝ) (hs : s ∈ T.pure) :
    s ∈ T.seqPoly ∧ ∀ i, s i = 0 ∨ s i = 1 := by
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hs
  exact ⟨(Finset.mem_filter.mp hb).2, fun i => by simp [TFDP.toReal]⟩

private lemma lp_anc_depth (T : TFDP) {a b : Fin T.m} (h : T.Anc a b) :
    T.depth a ≤ T.depth b := by
  induction h with
  | refl => exact le_rfl
  | tail _ h ih =>
    obtain ⟨j, hd, rfl⟩ := h
    exact ih.trans (T.depth_lt _ j hd).le

private lemma lp_anc_step (T : TFDP) {a b : Fin T.m} {j : Fin T.k}
    (hd : T.dec b = some j) (h : T.Anc a b) : a = b ∨ T.Anc a (T.parent j) := by
  rcases Relation.ReflTransGen.cases_tail h with he | ⟨c, hc, k, hk, rfl⟩
  · exact .inl he.symm
  · obtain rfl := Option.some.inj (hd.symm.trans hk)
    exact .inr hc

-- Choose the action on the path to i when j occurs there, and an allowed action otherwise.
private lemma lp_choose (T : TFDP) (P : Fin T.m → Prop)
    (hup : ∀ b j, T.dec b = some j → P b → P (T.parent j))
    (hdown : ∀ j, P (T.parent j) → ∃ b, T.dec b = some j ∧ P b)
    (i : Fin T.m) (hi : P i) (j : Fin T.k) :
    ∃ a, T.dec a = some j ∧ (P (T.parent j) → P a) ∧
      ∀ b, T.Anc b i → T.dec b = some j → b = a := by
  induction i using (measure T.depth).wf.induction
  rename_i i ih
  cases hd : T.dec i with
  | none =>
    have h : ∃ a, T.dec a = some j ∧ (P (T.parent j) → P a) := by
      by_cases hp : P (T.parent j)
      · obtain ⟨a, ha, hpa⟩ := hdown j hp
        exact ⟨a, ha, fun _ => hpa⟩
      · obtain ⟨a, ha⟩ := T.actions_nonempty j
        exact ⟨a, ha, fun h => (hp h).elim⟩
    obtain ⟨a, ha, hpa⟩ := h
    refine ⟨a, ha, hpa, fun b hb hj => ?_⟩
    rcases Relation.ReflTransGen.cases_tail hb with he | ⟨_, _, k, hk, _⟩
    · rw [← he, hd] at hj
      contradiction
    · rw [hd] at hk
      contradiction
  | some k =>
    by_cases he : k = j
    · subst k
      refine ⟨i, hd, fun _ => hi, fun b hb hj => ?_⟩
      rcases lp_anc_step T hd hb with h | h
      · exact h
      · exact ((T.depth_lt b j hj).not_ge (lp_anc_depth T h)).elim
    obtain ⟨a, ha, hpa, hs⟩ := ih (T.parent k) (T.depth_lt i k hd) (hup i k hd hi)
    refine ⟨a, ha, hpa, fun b hb hj => ?_⟩
    rcases lp_anc_step T hd hb with rfl | h
    · exact (he (Option.some.inj (hd.symm.trans hj))).elim
    · exact hs b h hj

private lemma lp_reach (T : TFDP) (P : Fin T.m → Prop) (hr : P T.root)
    (hup : ∀ b j, T.dec b = some j → P b → P (T.parent j))
    (hdown : ∀ j, P (T.parent j) → ∃ b, T.dec b = some j ∧ P b)
    (i : Fin T.m) (hi : P i) :
    ∃ s ∈ T.pure, s i = 1 ∧ ∀ b, s b = 1 → P b := by
  choose a ha using lp_choose T P hup hdown i hi
  let C (b : Fin T.m) := ∀ c, T.Anc c b → ∀ j, T.dec c = some j → c = a j
  have hroot : C T.root := by
    intro c hc j hd
    have hn := (T.dec_eq_none_iff T.root).2 rfl
    rcases Relation.ReflTransGen.cases_tail hc with he | ⟨_, _, k, hk, _⟩
    · rw [← he, hn] at hd
      contradiction
    · rw [hn] at hk
      contradiction
  have hstep (b : Fin T.m) (j : Fin T.k) (hd : T.dec b = some j) :
      C b ↔ C (T.parent j) ∧ b = a j := by
    constructor
    · intro h
      exact ⟨fun c hc => h c (Relation.ReflTransGen.tail hc ⟨j, hd, rfl⟩),
        h b Relation.ReflTransGen.refl j hd⟩
    · rintro ⟨h, he⟩ c hc k hk
      rcases lp_anc_step T hd hc with rfl | h'
      · obtain rfl := Option.some.inj (hd.symm.trans hk)
        exact he
      · exact h c h' k hk
  let s := T.toReal (fun b => decide (C b))
  have hs (b) : s b = if C b then 1 else 0 := by simp [s, TFDP.toReal]
  have hs1 (b) : s b = 1 ↔ C b := by simp [hs]
  have hf : s ∈ T.seqPoly := by
    refine ⟨(hs1 _).2 hroot, fun j => ?_, fun b => ?_⟩
    · have hj : a j ∈ T.acts j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (ha j).1⟩
      rw [Finset.sum_eq_single_of_mem _ hj]
      · simp [hs, hstep _ _ (ha j).1]
      · intro b hb hne
        have hd := (Finset.mem_filter.mp hb).2
        exact (hs b).trans (if_neg fun h => hne ((hstep b j hd).mp h).2)
    · rw [hs]
      split <;> norm_num
  refine ⟨s, Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩, rfl⟩,
    (hs1 _).2 (fun c hc j => (ha j).2.2 c hc), ?_⟩
  intro b
  rw [hs1]
  induction b using (measure T.depth).wf.induction
  rename_i b ih
  intro h
  cases hd : T.dec b with
  | none => rwa [(T.dec_eq_none_iff b).1 hd]
  | some j =>
    obtain ⟨hp, he⟩ := (hstep b j hd).mp h
    rw [he]
    exact (ha j).2.1 (ih _ (T.depth_lt b j hd) hp)

-- Remove a maximal multiple of a supported pure plan. The residual has smaller support
-- and still has the same mass at i and at the root, so it needs no normalization.
private lemma lp_flow_bound (T : TFDP) (u : Fin T.m → ℝ) (i : Fin T.m) (M : ℝ)
    (hM : ∀ s ∈ T.pure, s i = 1 → ip u s ≤ M) (x : Fin T.m → ℝ)
    (hx : ∀ b, 0 ≤ x b) (hf : ∀ j, x (T.parent j) = ∑ b ∈ T.acts j, x b)
    (hi : x i = x T.root) : ip u x ≤ x i * M := by
  let supp (z : Fin T.m → ℝ) := Finset.univ.filter fun b => 0 < z b
  induction x using (measure fun z => (supp z).card).wf.induction
  rename_i x ih
  have hle (b j) (hd : T.dec b = some j) : x b ≤ x (T.parent j) := by
    rw [hf]
    exact Finset.single_le_sum (fun c _ => hx c) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩)
  by_cases hr : 0 < x T.root
  · have hdown (j) (hp : 0 < x (T.parent j)) : ∃ b, T.dec b = some j ∧ 0 < x b := by
      by_contra! h
      rw [hf] at hp
      exact hp.not_ge (Finset.sum_nonpos fun b hb => h b (Finset.mem_filter.mp hb).2)
    obtain ⟨s, hs, hsi, hsub⟩ := lp_reach T (fun b => 0 < x b) hr
      (fun b j hd h => h.trans_le (hle b j hd)) hdown i (hi.symm ▸ hr)
    obtain ⟨⟨hsr, hsf, hsn⟩, hs01⟩ := pure_data T s hs
    obtain ⟨k, hk, hmin⟩ := (Finset.univ.filter fun b => s b = 1).exists_min_image x
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsi⟩⟩
    have hsk := (Finset.mem_filter.mp hk).2
    have hpos := hsub k hsk
    let y (b) := x b - x k * s b
    have hy (b) : 0 ≤ y b := by
      apply sub_nonneg.mpr
      rcases hs01 b with hb | hb
      · simpa [hb] using hx b
      · rw [hb, mul_one]
        exact hmin b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
    have hyf (j) : y (T.parent j) = ∑ b ∈ T.acts j, y b := by
      simp only [y, Finset.sum_sub_distrib, ← Finset.mul_sum, ← hf j, ← hsf j]
    have hyi : y i = y T.root := by simp [y, hsi, hsr, hi]
    have hlt : (supp y).card < (supp x).card := by
      apply Finset.card_lt_card
      refine (Finset.ssubset_iff_of_subset ?_).2 ⟨k, ?_, ?_⟩
      · intro b hb
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2.trans_le
          (sub_le_self _ (mul_nonneg hpos.le (hsn b)))⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩
      · simp [supp, y, hsk]
    have hrec := ih y hlt hy hyf hyi
    have hip : ip u y = ip u x - x k * ip u s := by
      unfold ip
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun b _ => by dsimp [y]; ring
    rw [hip, show y i = x i - x k by simp [y, hsi]] at hrec
    linarith only [hrec, mul_le_mul_of_nonneg_left (hM s hs hsi) hpos.le]
  · have hz (b) : x b = 0 := by
      apply le_antisymm _ (hx b)
      induction b using (measure T.depth).wf.induction
      rename_i b ihb
      cases hd : T.dec b with
      | none => rw [(T.dec_eq_none_iff b).1 hd]; exact le_of_not_gt hr
      | some j => exact (hle b j hd).trans (ihb _ (T.depth_lt b j hd))
    simp [ip, hz]

private lemma best_data (T : TFDP) (u : Fin T.m → ℝ) (i : Fin T.m) :
    (∃ s ∈ T.pure, s i = 1 ∧ ip u s = T.ustar u i) ∧
    ∀ s ∈ T.pure, s i = 1 → ip u s ≤ T.ustar u i := by
  obtain ⟨t, ht, hti, _⟩ := lp_reach T (fun _ => True) trivial (fun _ _ _ _ => trivial)
    (fun j _ => (T.actions_nonempty j).imp fun _ h => ⟨h, trivial⟩) i trivial
  obtain ⟨s, hs, hmax⟩ := (T.pureThrough i).exists_max_image (ip u)
    ⟨t, Finset.mem_filter.mpr ⟨ht, hti⟩⟩
  obtain ⟨hsp, hsi⟩ := Finset.mem_filter.mp hs
  have hM : ∀ t ∈ T.pure, t i = 1 → ip u t ≤ ip u s := fun t ht hti =>
    hmax t (Finset.mem_filter.mpr ⟨ht, hti⟩)
  have he : T.ustar u i = ip u s := by
    apply IsGreatest.csSup_eq
    refine ⟨⟨s, ⟨(pure_data T s hsp).1, hsi⟩, rfl⟩, ?_⟩
    rintro _ ⟨x, ⟨⟨hr, hf, hx⟩, hi⟩, rfl⟩
    simpa only [hi, one_mul] using lp_flow_bound T u i (ip u s) hM x hx hf (hi.trans hr.symm)
  rw [he]
  exact ⟨⟨s, hsp, hsi, rfl⟩, hM⟩

private lemma splice_step (T : TFDP) (x : Fin T.m → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hf : ∀ j, x (T.parent j) = ∑ a ∈ T.acts j, x a)
    {a : Fin T.m} {j : Fin T.k} (h : T.dec a = some j) : x a ≤ x (T.parent j) := by
  rw [hf]
  exact Finset.single_le_sum (f := x) (fun b _ => hx b) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)

private lemma splice_path (T : TFDP) (x : Fin T.m → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hf : ∀ j, x (T.parent j) = ∑ a ∈ T.acts j, x a)
    {a b : Fin T.m} (h : T.Anc a b) : x b ≤ x a := by
  induction h with
  | refl => exact le_rfl
  | tail _ e ih =>
    obtain ⟨j, hj, rfl⟩ := e
    exact (splice_step T x hx hf hj).trans ih

private lemma splice_depth (T : TFDP) {j : Fin T.k} {a : Fin T.m} (h : T.InSub j a) :
    T.depth (T.parent j) < T.depth a ∧ a ≠ T.root := by
  obtain ⟨b, hb, hab⟩ := h
  have hn : ∀ (c : Fin T.m) (k : Fin T.k), T.dec c = some k → c ≠ T.root := by
    intro c k hc he
    rw [(T.dec_eq_none_iff c).mpr he] at hc
    contradiction
  induction hab with
  | refl => exact ⟨T.depth_lt _ _ hb, hn _ _ hb⟩
  | tail _ e ih =>
    obtain ⟨k, hk, rfl⟩ := e
    exact ⟨ih.1.trans (T.depth_lt _ _ hk), hn _ _ hk⟩

private lemma splice_child (T : TFDP) {j k : Fin T.k} {a : Fin T.m} (ha : a ∈ T.acts k) :
    T.InSub j a ↔ k = j ∨ T.InSub j (T.parent k) := by
  have hd := (Finset.mem_filter.mp ha).2
  constructor
  · rintro ⟨b, hb, hab⟩
    cases hab with
    | refl => exact Or.inl (Option.some.inj (hd.symm.trans hb))
    | tail hp e =>
      obtain ⟨l, hl, he⟩ := e
      have : l = k := Option.some.inj (hl.symm.trans hd)
      subst l
      rw [he]
      exact Or.inr ⟨b, hb, hp⟩
  · rintro (rfl | ⟨b, hb, hp⟩)
    · exact ⟨a, hd, .refl⟩
    · exact ⟨b, hb, Relation.ReflTransGen.tail hp ⟨k, hd, rfl⟩⟩

private def splice_at (T : TFDP) (j : Fin T.k) (s t : Fin T.m → ℝ) (a : Fin T.m) :=
  if T.InSub j a then t a else s a

private lemma splice_pure (T : TFDP) (j : Fin T.k) (s t : Fin T.m → ℝ)
    (hs : s ∈ T.pure) (ht : t ∈ T.pure) (he : s (T.parent j) = t (T.parent j)) :
    splice_at T j s t ∈ T.pure := by
  obtain ⟨⟨hsr, hsf, hsn⟩, hsb⟩ := pure_data T s hs
  obtain ⟨⟨_, htf, htn⟩, htb⟩ := pure_data T t ht
  let w := splice_at T j s t
  have hw : w ∈ T.seqPoly := by
    refine ⟨?_, ?_, ?_⟩
    · have hr : ¬ T.InSub j T.root := fun h => (splice_depth T h).2 rfl
      simpa [w, splice_at, hr] using hsr
    · intro k
      by_cases h : k = j ∨ T.InSub j (T.parent k)
      · calc
          w (T.parent k) = t (T.parent k) := by
            unfold w splice_at
            split
            · rfl
            · obtain rfl | h' := h
              · exact he
              · contradiction
          _ = _ := (htf k).trans (Finset.sum_congr rfl (fun a ha =>
            (if_pos ((splice_child T ha).mpr h)).symm))
      · have hn : ¬ T.InSub j (T.parent k) := fun hp => h (.inr hp)
        calc
          w (T.parent k) = s (T.parent k) := if_neg hn
          _ = _ := (hsf k).trans (Finset.sum_congr rfl (fun a ha =>
            (if_neg (mt (splice_child T ha).mp h)).symm))
    · intro a
      unfold w splice_at
      split <;> [exact htn a; exact hsn a]
  let b := fun a => decide (w a = 1)
  have hb : T.toReal b = w := by
    funext a
    have h : w a = 0 ∨ w a = 1 := by
      unfold w splice_at
      split <;> [exact htb a; exact hsb a]
    rcases h with h | h <;> simp [TFDP.toReal, b, h]
  exact Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb.symm ▸ hw⟩, hb⟩

private lemma splice_unique (T : TFDP) {s : Fin T.m → ℝ} (hs : s ∈ T.pure)
    {j : Fin T.k} {a b : Fin T.m} (ha : a ∈ T.acts j) (hb : b ∈ T.acts j)
    (hsa : s a = 1) (hsb : s b = 1) : a = b := by
  obtain ⟨⟨_, hf, hn⟩, hbit⟩ := pure_data T s hs
  by_contra hne
  have hle := Finset.single_le_sum (f := s) (fun c _ => hn c) (Finset.mem_erase.mpr ⟨hne, ha⟩)
  have he := Finset.sum_erase_add (T.acts j) s hb
  rw [← hf] at he
  rcases hbit (T.parent j) with h | h <;> linarith

private lemma splice_parent (T : TFDP) {s : Fin T.m → ℝ} (hs : s ∈ T.pure)
    {j : Fin T.k} {a : Fin T.m} (ha : a ∈ T.acts j) (hsa : s a = 1) :
    s (T.parent j) = 1 := by
  obtain ⟨⟨_, hf, hn⟩, hbit⟩ := pure_data T s hs
  have hle := splice_step T s hn hf (Finset.mem_filter.mp ha).2
  exact (hbit _).resolve_left (by intro h; linarith)

private def mass_path (T : TFDP) (i : Fin T.m) (j : Fin T.k) :=
  (T.acts j).filter fun a => ∀ b, T.dec b = some j → T.Anc b i → a = b

private lemma mass_free (T : TFDP) {j : Fin T.k} {i : Fin T.m} (h : ¬ T.InSub j i) :
    mass_path T i j = T.acts j := by
  exact Finset.filter_true_of_mem fun _ _ b hb he => (h ⟨b, hb, he⟩).elim

private lemma mass_root (T : TFDP) : mass_path T T.root = T.acts := by
  funext j
  exact mass_free T (fun h => (splice_depth T h).2 rfl)

private lemma mass_parent (T : TFDP) (j : Fin T.k) :
    mass_path T (T.parent j) j = T.acts j :=
  mass_free T (fun h => (lt_irrefl _) (splice_depth T h).1)

private lemma mass_step (T : TFDP) {i : Fin T.m} {j : Fin T.k} (hi : i ∈ T.acts j)
    (k : Fin T.k) : mass_path T i k =
      if k = j then {i} else mass_path T (T.parent j) k := by
  have hd := (Finset.mem_filter.mp hi).2
  have back : ∀ b, T.Anc b i → b = i ∨ T.Anc b (T.parent j) := by
    intro b h
    cases h with
    | refl => exact .inl rfl
    | tail h e =>
      obtain ⟨l, hl, he⟩ := e
      have : l = j := Option.some.inj (hl.symm.trans hd)
      subst l
      exact .inr (he.symm ▸ h)
  ext a
  split
  · subst k
    rw [mass_path, Finset.mem_filter, Finset.mem_singleton]
    refine ⟨fun h => h.2 i hd .refl, ?_⟩
    rintro rfl
    refine ⟨hi, fun b hb he => ?_⟩
    rcases back b he with e | e
    · exact e.symm
    · exact ((lt_irrefl _) (splice_depth T (j := j) ⟨b, hb, e⟩).1).elim
  · rename_i hne
    simp only [mass_path, Finset.mem_filter]
    refine and_congr_right fun _ => ⟨fun h b hb he => h b hb (.tail he ⟨j, hd, rfl⟩), ?_⟩
    intro h b hb he
    rcases back b he with rfl | e
    · exact (hne (Option.some.inj (hb.symm.trans hd))).elim
    · exact h b hb e

private def mass_real (T : TFDP) (f : Fin T.k → Fin T.m) (i : Fin T.m) : ℝ :=
  if f ∈ Fintype.piFinset (mass_path T i) then 1 else 0

private lemma mass_real_step (T : TFDP) {f : Fin T.k → Fin T.m}
    (hf : f ∈ Fintype.piFinset T.acts) {j : Fin T.k} {i : Fin T.m} (hi : i ∈ T.acts j) :
    mass_real T f i = if f j = i then mass_real T f (T.parent j) else 0 := by
  have iff : f ∈ Fintype.piFinset (mass_path T i) ↔
      f j = i ∧ f ∈ Fintype.piFinset (mass_path T (T.parent j)) := by
    simp only [Fintype.mem_piFinset]
    constructor
    · intro h
      refine ⟨by simpa [mass_step T hi] using h j, fun k => ?_⟩
      by_cases e : k = j
      · subst k; rw [mass_parent]; exact Fintype.mem_piFinset.mp hf j
      · simpa [mass_step T hi, e] using h k
    · rintro ⟨e, h⟩ k
      rw [mass_step T hi]
      split
      · subst k; exact Finset.mem_singleton.mpr e
      · exact h k
  simp only [mass_real, iff, ite_and]

private lemma mass_pure (T : TFDP) {f : Fin T.k → Fin T.m}
    (hf : f ∈ Fintype.piFinset T.acts) : mass_real T f ∈ T.pure := by
  let b := fun i => decide (f ∈ Fintype.piFinset (mass_path T i))
  have hb : T.toReal b = mass_real T f := by funext i; simp [TFDP.toReal, b, mass_real]
  refine Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hb⟩
  rw [hb]
  refine ⟨by simp [mass_real, mass_root, hf], fun j => ?_, fun i => ?_⟩
  · have h := Fintype.mem_piFinset.mp hf j
    rw [Finset.sum_eq_single_of_mem (f j) h, mass_real_step T hf h, if_pos rfl]
    intro i hi hne
    rw [mass_real_step T hf hi, if_neg (Ne.symm hne)]
  · unfold mass_real; split <;> norm_num

private def mass_fiber (T : TFDP) (s : Fin T.m → ℝ) (j : Fin T.k) :=
  (T.acts j).filter fun a => s (T.parent j) = 1 → s a = 1

private lemma mass_fiber_eq (T : TFDP) {s : Fin T.m → ℝ} (hs : s ∈ T.pure)
    {f : Fin T.k → Fin T.m} (hf : f ∈ Fintype.piFinset T.acts) :
    mass_real T f = s ↔ f ∈ Fintype.piFinset (mass_fiber T s) := by
  obtain ⟨⟨hr, hflow, hn⟩, hbit⟩ := pure_data T s hs
  constructor
  · rintro rfl
    refine Fintype.mem_piFinset.mpr fun j => ?_
    have h := Fintype.mem_piFinset.mp hf j
    refine Finset.mem_filter.mpr ⟨h, fun he => ?_⟩
    rw [mass_real_step T hf h, if_pos rfl, he]
  · intro h
    funext i
    induction i using (measure T.depth).wf.induction with
    | h i ih =>
      cases hd : T.dec i with
      | none =>
        rw [(T.dec_eq_none_iff _).mp hd, hr]
        simp [mass_real, mass_root, hf]
      | some j =>
        have hi : i ∈ T.acts j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩
        obtain ⟨ha, he⟩ := Finset.mem_filter.mp (Fintype.mem_piFinset.mp h j)
        rw [mass_real_step T hf hi, ih _ (T.depth_lt _ _ hd)]
        rcases hbit (T.parent j) with hp | hp
        · have hle := splice_step T s hn hflow hd
          simp [hp, le_antisymm (hle.trans_eq hp) (hn i)]
        · split
          · rename_i e; exact hp.trans (e ▸ he hp : s i = 1).symm
          · rename_i e
            exact ((hbit i).resolve_right (fun hu => e (splice_unique T hs ha hi (he hp) hu))).symm

private lemma mass_norm (T : TFDP) (xs : Fin T.m → ℝ) (hx : xs ∈ T.seqPoly)
    (hp : ∀ i, 0 < xs i) (j : Fin T.k) :
    (∑ a ∈ T.acts j, xs a / xs (T.parent j)) = 1 := by
  rw [← Finset.sum_div, ← hx.2.1, div_self (hp _).ne']

private lemma mass_marginal (T : TFDP) (xs : Fin T.m → ℝ) (hx : xs ∈ T.seqPoly)
    (hp : ∀ i, 0 < xs i) (i : Fin T.m) :
    (∏ j, ∑ a ∈ mass_path T i j, xs a / xs (T.parent j)) = xs i := by
  induction i using (measure T.depth).wf.induction with
  | h i ih =>
    cases hd : T.dec i with
    | none => simp [(T.dec_eq_none_iff _).mp hd, mass_root, hx.1, mass_norm T xs hx hp]
    | some j =>
      have hi : i ∈ T.acts j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩
      have h := ih (T.parent j) (T.depth_lt _ _ hd)
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), mass_parent,
        mass_norm T xs hx hp, one_mul] at h
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), mass_step T hi, if_pos rfl,
        Finset.sum_singleton]
      refine Eq.trans ?_ (div_mul_cancel₀ (xs i) (hp (T.parent j)).ne')
      congr 1
      refine Eq.trans (Finset.prod_congr rfl ?_) h
      intro k hk
      rw [mass_step T hi, if_neg (Finset.mem_erase.mp hk).1]

private lemma mass_strategy (T : TFDP) (xs : Fin T.m → ℝ) (hx : xs ∈ T.seqPoly)
    (hp : ∀ i, 0 < xs i) (s : Fin T.m → ℝ) (hs : s ∈ T.pure) :
    (∏ j, ∑ a ∈ mass_fiber T s j, xs a / xs (T.parent j)) = T.behav xs s := by
  let D := Finset.univ.filter (fun a => a ≠ T.root ∧ s a = 1)
  have hd : ∀ a ∈ D, T.dec a ∈ Finset.univ.image (@some (Fin T.k)) := by
    intro a ha
    cases e : T.dec a with
    | none => exact ((Finset.mem_filter.mp ha).2.1 ((T.dec_eq_none_iff _).mp e)).elim
    | some j => exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
  unfold TFDP.behav
  rw [← Finset.prod_fiberwise_of_maps_to hd, Finset.prod_image (by
    intro a _ b _ e; exact Option.some.inj e)]
  refine Finset.prod_congr rfl fun j _ => ?_
  have eq : (D.filter fun a => T.dec a = some j) = ((T.acts j).filter fun a => s a = 1) := by
    ext a
    simp only [D, TFDP.acts, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨?_, h.2⟩, h.1⟩⟩
    intro e
    cases ((T.dec_eq_none_iff _).mpr e).symm.trans h.1
  rw [eq]
  by_cases h : s (T.parent j) = 1
  · obtain ⟨⟨_, hf, _⟩, hb⟩ := pure_data T s hs
    obtain ⟨a, ha, he⟩ : ∃ a ∈ T.acts j, s a = 1 := by
      by_contra! he
      have hz := Finset.sum_eq_zero (s := T.acts j) (f := s)
        (fun b h => (hb b).resolve_right (he b h))
      rw [← hf, h] at hz
      exact one_ne_zero hz
    have hu : ((T.acts j).filter fun b => s b = 1) = {a} := by
      ext b
      rw [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun g => splice_unique T hs g.1 ha g.2 he, by rintro rfl; exact ⟨ha, he⟩⟩
    simp [mass_fiber, h, hu, TFDP.pseq, (Finset.mem_filter.mp ha).2]
  · have hz : ((T.acts j).filter fun a => s a = 1) = ∅ := by
      exact Finset.filter_false_of_mem fun a ha e => h (splice_parent T hs ha e)
    simp [mass_fiber, h, hz, mass_norm T xs hx hp]

private lemma behavior_mass (T : TFDP) (xs : Fin T.m → ℝ) (hx : xs ∈ T.seqPoly)
    (hp : ∀ i, 0 < xs i) (i : Fin T.m) :
    (∑ s ∈ T.pureThrough i, T.behav xs s) = xs i := by
  let P := Fintype.piFinset (mass_path T i)
  have sub : ∀ f ∈ P, f ∈ Fintype.piFinset T.acts := fun f hf =>
    Fintype.mem_piFinset.mpr fun j => (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hf j)).1
  have maps : ∀ f ∈ P, mass_real T f ∈ T.pureThrough i := fun f hf =>
    Finset.mem_filter.mpr ⟨mass_pure T (sub f hf), if_pos hf⟩
  rw [← mass_marginal T xs hx hp i, Finset.prod_univ_sum,
    ← Finset.sum_fiberwise_of_maps_to maps]
  refine Finset.sum_congr rfl fun s hs => ?_
  obtain ⟨hs, hi⟩ := Finset.mem_filter.mp hs
  rw [← mass_strategy T xs hx hp s hs, Finset.prod_univ_sum]
  have eq : (P.filter fun f => mass_real T f = s) = Fintype.piFinset (mass_fiber T s) := by
    ext f
    rw [Finset.mem_filter]
    refine ⟨fun h => (mass_fiber_eq T hs (sub f h.1)).mp h.2, fun h => ?_⟩
    have hf : f ∈ Fintype.piFinset T.acts := Fintype.mem_piFinset.mpr fun j =>
      (Finset.mem_filter.mp (Fintype.mem_piFinset.mp h j)).1
    have e := (mass_fiber_eq T hs hf).mpr h
    refine ⟨?_, e⟩
    rw [← e] at hi
    by_contra hn
    rw [mass_real, if_neg hn] at hi
    exact zero_ne_one hi
  rw [eq]

private lemma gap_path_one (T : TFDP) {s : Fin T.m → ℝ} (hs : s ∈ T.pure)
    {a i : Fin T.m} (hi : s i = 1) (h : T.Anc a i) : s a = 1 := by
  obtain ⟨⟨_, hf, hn⟩, hbit⟩ := pure_data T s hs
  have hle := splice_path T s hn hf h
  exact (hbit a).resolve_left (by intro he; linarith)

private lemma gap_loss (T : TFDP) (u : Fin T.m → ℝ) (i : Fin T.m) (s : Fin T.m → ℝ)
    (hs : s ∈ T.pure) (hi : s i = 1) (hlt : ip u s < T.ustar u i) :
    ∃ j, ¬ T.InSub j i ∧ ∃ a ∈ T.acts j, s a = 1 ∧ T.ustar u a < T.ustar u (T.parent j) := by
  by_contra! hgood
  let d := fun j => T.depth (T.parent j)
  have build : ∀ S : Finset (Fin T.k),
      (∀ j ∈ S, ∀ k, d k < d j → k ∈ S) →
      ∃ t ∈ T.pure, t i = 1 ∧ ip u t = T.ustar u i ∧
        ∀ j ∈ S, ∀ a ∈ T.acts j, s a = t a := by
    intro S
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      intro hclosed
      rcases S.eq_empty_or_nonempty with rfl | hS
      · obtain ⟨t, ht, hti, htu⟩ := (best_data T u i).1
        exact ⟨t, ht, hti, htu, by simp⟩
      obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image S d hS
      obtain ⟨t, ht, hti, htu, hagree⟩ := ih (S.erase j) (Finset.erase_ssubset hj) (by
        intro k hk l hlt
        have hk' := (Finset.mem_erase.mp hk).2
        exact Finset.mem_erase.mpr ⟨ne_of_apply_ne d (hlt.trans_le (hmax k hk')).ne,
          hclosed k hk' l hlt⟩)
      obtain ⟨⟨hsr, hsf, hsn⟩, hsb⟩ := pure_data T s hs
      obtain ⟨⟨htr, htf, htn⟩, htb⟩ := pure_data T t ht
      have hp : s (T.parent j) = t (T.parent j) := by
        cases hd : T.dec (T.parent j) with
        | none => rw [(T.dec_eq_none_iff _).mp hd, hsr, htr]
        | some k =>
          have hlt : d k < d j := T.depth_lt _ _ hd
          exact hagree k (Finset.mem_erase.mpr ⟨ne_of_apply_ne d hlt.ne, hclosed j hj k hlt⟩)
            _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩)
      have agree : ∀ (v : Fin T.m → ℝ), v ∈ T.pure → ∀ a ∈ T.acts j, s a = 1 → v a = 1 →
          ∀ b ∈ T.acts j, s b = v b := by
        intro v hv a ha hsa hva b hb
        by_cases h : b = a
        · rw [h, hsa, hva]
        have h1 := (hsb b).resolve_right (fun e => h (splice_unique T hs hb ha e hsa))
        have h2 := ((pure_data T v hv).2 b).resolve_right (fun e => h (splice_unique T hv hb ha e hva))
        exact h1.trans h2.symm
      by_cases ok : ∀ a ∈ T.acts j, s a = t a
      · refine ⟨t, ht, hti, htu, ?_⟩
        intro k hk
        by_cases he : k = j
        · rwa [he]
        exact hagree k (Finset.mem_erase.mpr ⟨he, hk⟩)
      have hout : ¬ T.InSub j i := by
        rintro ⟨b, hb, hbi⟩
        exact ok (agree t ht b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
          (gap_path_one T hs hi hbi) (gap_path_one T ht hti hbi))
      have hsp : s (T.parent j) = 1 := by
        apply (hsb _).resolve_left
        intro hz
        apply ok
        intro a ha
        have hd := (Finset.mem_filter.mp ha).2
        have h1 := splice_step T s hsn hsf hd
        have h2 := splice_step T t htn htf hd
        linarith only [h1, h2, hz, hp, hsn a, htn a]
      obtain ⟨a, ha, hsa⟩ : ∃ a ∈ T.acts j, s a = 1 := by
        by_contra! hn
        have hz := Finset.sum_eq_zero (s := T.acts j) (f := s)
          (fun b hb => (hsb b).resolve_right (hn b hb))
        rw [← hsf, hsp] at hz
        exact one_ne_zero hz
      obtain ⟨v, hv, hva, hvu⟩ := (best_data T u a).1
      have hvp := splice_parent T hv ha hva
      have htp := hp.symm.trans hsp
      have hw := splice_pure T j t v ht hv (htp.trans hvp.symm)
      have hr := splice_pure T j v t hv ht (hvp.trans htp.symm)
      have hwi : splice_at T j t v i = 1 := (if_neg hout).trans hti
      have hrp : splice_at T j v t (T.parent j) = 1 := by
        unfold splice_at
        split <;> assumption
      refine ⟨_, hw, hwi, ?_, ?_⟩
      · have hadd : ip u (splice_at T j t v) + ip u (splice_at T j v t) = ip u t + ip u v := by
          unfold ip
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro b _
          unfold splice_at
          split <;> ring
        apply le_antisymm ((best_data T u i).2 _ hw hwi)
        linarith only [hadd, htu, hvu, (best_data T u (T.parent j)).2 _ hr hrp,
          hgood j hout a ha hsa]
      · intro k hk b hb
        unfold splice_at
        by_cases he : k = j
        · subst k
          rw [if_pos ((splice_child T hb).mpr (.inl rfl))]
          exact agree v hv a ha hsa hva b hb
        · have hn : ¬ T.InSub j (T.parent k) := fun h =>
            (splice_depth T h).1.not_ge (hmax k hk)
          rw [if_neg (mt (splice_child T hb).mp (not_or.mpr ⟨he, hn⟩))]
          exact hagree k (Finset.mem_erase.mpr ⟨he, hk⟩) b hb
  obtain ⟨t, ht, _, htu, hagree⟩ := build Finset.univ (by simp)
  have he : s = t := by
    funext a
    cases hd : T.dec a with
    | none => rw [(T.dec_eq_none_iff a).mp hd, (pure_data T s hs).1.1, (pure_data T t ht).1.1]
    | some j => exact hagree j (Finset.mem_univ _) a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩)
  exact hlt.ne (he ▸ htu)

private lemma gap_product (T : TFDP) (xs : Fin T.m → ℝ) (hx : xs ∈ T.seqPoly)
    (hp : ∀ i, 0 < xs i) (S : Finset (Fin T.m)) (i : Fin T.m)
    (hS : ∀ b, b ≠ T.root → T.Anc b i → b ∈ S) :
    (∏ b ∈ S, xs b / xs (T.pseq b)) ≤ xs i := by
  induction S using Finset.strongInductionOn generalizing i with
  | _ S ih =>
    cases hd : T.dec i with
    | none =>
      rw [(T.dec_eq_none_iff _).mp hd, hx.1]
      refine Finset.prod_le_one (fun b _ => (div_pos (hp b) (hp _)).le) ?_
      intro b _
      apply (div_le_one (hp _)).mpr
      unfold TFDP.pseq
      cases hb : T.dec b with
      | none => exact le_rfl
      | some j => exact splice_step T xs hx.2.2 hx.2.1 hb
    | some j =>
      have hi : i ∈ S := hS i (by
        intro he
        rw [(T.dec_eq_none_iff _).mpr he] at hd
        contradiction) .refl
      have hparent := ih (S.erase i) (Finset.erase_ssubset hi) (T.parent j) (by
        intro b hb h
        refine Finset.mem_erase.mpr ⟨?_, hS b hb (Relation.ReflTransGen.tail h ⟨j, hd, rfl⟩)⟩
        rintro rfl
        exact (lt_irrefl _ (splice_depth T ⟨_, hd, h⟩).1))
      rw [← Finset.mul_prod_erase S _ hi]
      have he : T.pseq i = T.parent j := by simp [TFDP.pseq, hd]
      rw [he]
      exact (mul_le_mul_of_nonneg_left hparent (div_pos (hp i) (hp _)).le).trans_eq
        (div_mul_cancel₀ _ (hp _).ne')

private lemma behavior_gap (T : TFDP) (u : Fin T.m → ℝ) (ε : ℝ) (xs : Fin T.m → ℝ)
    (hx : T.IsSeqProperBR u (T.epsHat ε) xs) (i : Fin T.m) (s : Fin T.m → ℝ)
    (hs : s ∈ T.pureThrough i) (hlt : ip u s < T.ustar u i) :
    T.behav xs s ≤ T.epsHat ε * xs i := by
  obtain ⟨hsp, hi⟩ := Finset.mem_filter.mp hs
  obtain ⟨j, hout, a, ha, hsa, hloss⟩ := gap_loss T u i s hsp hi hlt
  have hd := (Finset.mem_filter.mp ha).2
  let S := Finset.univ.filter (fun b => b ≠ T.root ∧ s b = 1)
  have ham : a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (splice_depth T
    (show T.InSub j a from ⟨a, hd, .refl⟩)).2, hsa⟩
  have hrest := gap_product T xs hx.1 hx.2.1 (S.erase a) i (by
    intro b hb hbi
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hb, gap_path_one T hsp hi hbi⟩⟩
    rintro rfl
    exact hout ⟨_, hd, hbi⟩)
  have hratio : xs a / xs (T.pseq a) ≤ T.epsHat ε := by
    rw [show T.pseq a = T.parent j by simp [TFDP.pseq, hd]]
    exact (div_le_iff₀ (hx.2.1 _)).mpr (hx.2.2 _ _ hloss)
  change (∏ b ∈ S, xs b / xs (T.pseq b)) ≤ _
  rw [← Finset.mul_prod_erase S _ ham]
  exact mul_le_mul hratio hrest
    (Finset.prod_nonneg fun b _ => (div_pos (hx.2.1 b) (hx.2.1 _)).le)
    ((div_pos (hx.2.1 a) (hx.2.1 _)).le.trans hratio)

private lemma prob_swap (T : TFDP) (xs : Fin T.m → ℝ) (j : Fin T.k) (s t : Fin T.m → ℝ) :
    T.behav xs (splice_at T j s t) * T.behav xs (splice_at T j t s) =
    T.behav xs s * T.behav xs t := by
  unfold TFDP.behav
  simp only [Finset.prod_filter, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : T.InSub j i
  · simp only [splice_at, if_pos hi, mul_comm]
  · simp only [splice_at, if_neg hi]

private lemma behavior_pos (T : TFDP) (xs : Fin T.m → ℝ) (hp : ∀ i, 0 < xs i)
    (s : Fin T.m → ℝ) : 0 < T.behav xs s :=
  Finset.prod_pos fun i _ => div_pos (hp i) (hp _)

private lemma consistent_choice (T : TFDP) (u : Fin T.m → ℝ) (ε : ℝ) (xs : Fin T.m → ℝ)
    (sel : Fin T.m → (Fin T.m → ℝ)) (hctx : T.IsSec4Ctx u ε xs sel)
    (σ : Fin T.m) (j : Fin T.k) (hj : T.dec σ = some j) :
    (∀ τ, ¬ T.InSub j τ → sel σ τ = sel (T.parent j) τ) ∧
    (sel (T.parent j) σ = 1 → sel σ = sel (T.parent j)) := by
  have mem (i) := Finset.mem_filter.mp (hctx.2.2 i).1
  have through : sel σ (T.parent j) = 1 := splice_parent T (mem σ).1
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩) (mem σ).2
  have top (i) (s) (hs : s ∈ T.pureThrough i) : T.behav xs s ≤ T.behav xs (sel i) := by
    rcases eq_or_ne s (sel i) with rfl | h
    · exact le_rfl
    · exact ((hctx.2.2 i).2 s hs h).le
  let s := sel σ
  let t := sel (T.parent j)
  have eq : s (T.parent j) = t (T.parent j) := through.trans (mem _).2.symm
  have alt : splice_at T j t s ∈ T.pureThrough σ := by
    refine Finset.mem_filter.mpr ⟨splice_pure T j t s (mem _).1 (mem _).1 eq.symm, ?_⟩
    exact (if_pos (show T.InSub j σ from ⟨σ,hj,.refl⟩)).trans (mem σ).2
  have alt' : splice_at T j s t ∈ T.pureThrough (T.parent j) := by
    refine Finset.mem_filter.mpr ⟨splice_pure T j s t (mem _).1 (mem _).1 eq, ?_⟩
    unfold splice_at
    split
    · exact (mem _).2
    · exact through
  constructor
  · have hsame : splice_at T j t s = s := by
      by_contra hne
      have lt := (hctx.2.2 σ).2 _ alt hne
      have hle := top _ _ alt'
      have bad := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hle lt
        (behavior_pos T xs hctx.2.1.2.1 _).le (behavior_pos T xs hctx.2.1.2.1 _)
      rw [prob_swap, mul_comm] at bad
      exact (lt_irrefl _ bad)
    intro τ hout
    exact (congrFun hsame τ).symm.trans (if_neg hout)
  · intro ht
    by_contra hne
    have lt := (hctx.2.2 σ).2 t (Finset.mem_filter.mpr ⟨(mem _).1, ht⟩) (Ne.symm hne)
    exact lt.not_ge (top (T.parent j) s (Finset.mem_filter.mpr ⟨(mem _).1, through⟩))

theorem solution (T : TFDP) (u : Fin T.m → ℝ) (ε : ℝ) (xs : Fin T.m → ℝ)
    (sel : Fin T.m → (Fin T.m → ℝ)) (hctx : T.IsSec4Ctx u ε xs sel) (σ : Fin T.m) :
    (T.behav xs (sel σ) ≤ xs σ ∧ xs σ / T.nPure ≤ T.behav xs (sel σ)) ∧
    (∀ s ∈ T.pureThrough σ, ip u s < T.ustar u σ → T.behav xs s ≤ T.epsHat ε * xs σ) ∧
    (T.epsHat ε < 1 / (T.nPure : ℝ) ^ 2 → ip u (sel σ) = T.ustar u σ) ∧
    ∀ j, T.dec σ = some j →
      (∀ τ, ¬ T.InSub j τ → sel σ τ = sel (T.parent j) τ) ∧
      (sel (T.parent j) σ = 1 → sel σ = sel (T.parent j)) := by
  have hp := hctx.2.1.2.1
  have hmem := (hctx.2.2 σ).1
  have hs := Finset.mem_filter.mp hmem
  have hn : (1 : ℝ) ≤ T.nPure := by
    exact_mod_cast (show 1 ≤ T.nPure from Finset.card_pos.mpr ⟨_,hs.1⟩)
  have hsum := behavior_mass T xs hctx.2.1.1 hp σ
  have hlo : xs σ / T.nPure ≤ T.behav xs (sel σ) := by
    apply (div_le_iff₀ (by linarith : 0 < (T.nPure : ℝ))).mpr
    rw [← hsum, mul_comm]
    calc
      _ ≤ ∑ _s ∈ T.pureThrough σ, T.behav xs (sel σ) := by
        refine Finset.sum_le_sum fun s h => ?_
        rcases eq_or_ne s (sel σ) with e|e
        · exact le_of_eq (congrArg _ e)
        · exact ((hctx.2.2 σ).2 s h e).le
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _)))
          (behavior_pos T xs hp _).le
  have hgap := behavior_gap T u ε xs hctx.2.1 σ
  refine ⟨⟨?_, hlo⟩, hgap, ?_, consistent_choice T u ε xs sel hctx σ⟩
  · exact (Finset.single_le_sum (f := T.behav xs) (fun _ _ => (behavior_pos T xs hp _).le) hmem).trans_eq hsum
  intro he
  refine le_antisymm ((best_data T u σ).2 _ hs.1 hs.2) (le_of_not_gt fun hlt => ?_)
  have hle : 1 / (T.nPure : ℝ)^2 ≤ 1 / (T.nPure : ℝ) :=
    one_div_le_one_div_of_le (by linarith) (by nlinarith)
  have hlt' := mul_lt_mul_of_pos_right (he.trans_le hle) (hp σ)
  rw [one_div, inv_mul_eq_div] at hlt'
  exact hlt'.not_ge (hlo.trans (hgap _ hmem hlt))
