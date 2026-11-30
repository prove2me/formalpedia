-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.compressed_size
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T06:18:51.494074+00:00
-- url     : https://prove2.me/submissions/2c9d99b4-4d9c-4efd-aff0-501052a1cadd

import Mathlib
import Definitions.hex_7b.hex_d0.Def_DirectedGlobalMincut_Sampling_Compression

namespace CS
open DirectedGlobalMincut.Sampling BasicPackArb.Main

section HL
variable {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m))

def st (x y : Fin n) : Prop := ∃ a ∈ T, G.tail a = x ∧ G.head a = y

structure TF : Prop where
  sub : T ⊆ G.arcs
  root : ∀ a ∈ T, G.head a ≠ r
  par : ∀ v, v ≠ r → ∃! a, a ∈ T ∧ G.head a = v
  reach : ∀ v, Relation.ReflTransGen (st G T) r v

theorem tf_of {G : Graph n m} {r : Fin n} {T : Finset (Fin m)} (hT : IsTree G r T) : TF G r T := by
  obtain ⟨A, hv, hr, ha⟩ := hT
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← ha]; exact A.arcs_subset
  · intro a h; rw [← ha] at h; rw [← hr]; exact A.root_inDeg a h
  · intro v hv'; rw [← ha]; exact A.inDeg_one v (by rw [hv]; exact Finset.mem_univ _) (by rw [hr]; exact hv')
  · intro v
    have := A.reach v (by rw [hv]; exact Finset.mem_univ _)
    rw [hr, ha] at this; exact this

variable {G r T}

theorem in_unique (h : TF G r T) {a b : Fin m} (ha : a ∈ T) (hb : b ∈ T)
    (hab : G.head a = G.head b) : a = b := by
  obtain ⟨c, _, hc⟩ := h.par (G.head a) (h.root a ha)
  exact (hc a ⟨ha, rfl⟩).trans (hc b ⟨hb, hab.symm⟩).symm

theorem st_in (h : TF G r T) {y y' u : Fin n} (h1 : st G T y u) (h2 : st G T y' u) : y = y' := by
  obtain ⟨a, ha, rfl, rfl⟩ := h1
  obtain ⟨b, hb, rfl, hab⟩ := h2
  rw [in_unique h ha hb hab.symm]

theorem acyc (h : TF G r T) (v : Fin n) : ¬ Relation.TransGen (st G T) v v := by
  have key : ∀ x, Relation.ReflTransGen (st G T) r x → ¬ Relation.TransGen (st G T) x x := by
    intro x hx
    induction hx with
    | refl =>
      intro hc
      obtain ⟨b, _, a, ha, _, hh⟩ := Relation.TransGen.tail'_iff.1 hc
      exact h.root a ha hh
    | tail _ hyx ih =>
      intro hc
      obtain ⟨b, hb1, hb2⟩ := Relation.TransGen.tail'_iff.1 hc
      have := st_in h hb2 hyx
      subst this
      exact ih (Relation.TransGen.head'_iff.2 ⟨_, hyx, hb1⟩)
  exact key v (h.reach v)

theorem rtg_antisymm (h : TF G r T) {a b : Fin n} (h1 : Relation.ReflTransGen (st G T) a b)
    (h2 : Relation.ReflTransGen (st G T) b a) : a = b := by
  rcases Relation.ReflTransGen.cases_head h1 with rfl | ⟨c, hac, hcb⟩
  · rfl
  · exact absurd (Relation.TransGen.head'_iff.2 ⟨c, hac, hcb.trans h2⟩) (acyc h a)

theorem comparable (h : TF G r T) {a u : Fin n} (h1 : Relation.ReflTransGen (st G T) a u) :
    ∀ b, Relation.ReflTransGen (st G T) b u →
      Relation.ReflTransGen (st G T) a b ∨ Relation.ReflTransGen (st G T) b a := by
  induction h1 with
  | refl => intro b hb; exact Or.inr hb
  | @tail y u hay hyu ih =>
    intro b hb
    rcases Relation.ReflTransGen.cases_tail hb with rfl | ⟨y', hby', hy'u⟩
    · exact Or.inl (hay.tail hyu)
    · have := st_in h hy'u hyu
      subst this
      exact ih b hby'

noncomputable def sub (v : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun u => Relation.ReflTransGen (st G T) v u)

theorem mem_sub {v u : Fin n} : u ∈ sub (G := G) (T := T) v ↔ Relation.ReflTransGen (st G T) v u := by
  unfold sub; simp

theorem size_eq (v : Fin n) : subtreeSize G T v = (sub (G := G) (T := T) v).card := by
  unfold subtreeSize sub
  congr 1

theorem sub_child (h : TF G r T) {e : Fin m} (he : e ∈ T) :
    sub (G := G) (T := T) (G.head e) ⊆ (sub (G := G) (T := T) (G.tail e)).erase (G.tail e) := by
  intro u hu
  rw [mem_sub] at hu
  rw [Finset.mem_erase, mem_sub]
  refine ⟨?_, Relation.ReflTransGen.head ⟨e, he, rfl, rfl⟩ hu⟩
  rintro rfl
  exact acyc h _ (Relation.TransGen.head'_iff.2 ⟨_, ⟨e, he, rfl, rfl⟩, hu⟩)

theorem card_child (h : TF G r T) {e : Fin m} (he : e ∈ T) :
    (sub (G := G) (T := T) (G.head e)).card + 1 ≤ (sub (G := G) (T := T) (G.tail e)).card := by
  have h1 := Finset.card_le_card (sub_child h he)
  have h2 : G.tail e ∈ sub (G := G) (T := T) (G.tail e) := mem_sub.2 Relation.ReflTransGen.refl
  rw [Finset.card_erase_of_mem h2] at h1
  have := Finset.card_pos.2 ⟨_, h2⟩
  omega

theorem mem_heavy {e : Fin m} : e ∈ heavyEdges G T ↔
    e ∈ T ∧ (sub (G := G) (T := T) (G.tail e)).card < 2 * (sub (G := G) (T := T) (G.head e)).card := by
  unfold heavyEdges
  rw [Finset.mem_filter, size_eq, size_eq]

theorem heavy_unique (h : TF G r T) {e1 e2 : Fin m} (h1 : e1 ∈ heavyEdges G T)
    (h2 : e2 ∈ heavyEdges G T) (ht : G.tail e1 = G.tail e2) : e1 = e2 := by
  by_contra hne
  rw [mem_heavy] at h1 h2
  have hc : G.head e1 ≠ G.head e2 := fun hh => hne (in_unique h h1.1 h2.1 hh)
  have hdisj : Disjoint (sub (G := G) (T := T) (G.head e1)) (sub (G := G) (T := T) (G.head e2)) := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    rw [mem_sub] at hu1 hu2
    have hback : ∀ {x y : Fin m}, x ∈ T → y ∈ T → G.tail x = G.tail y → G.head x ≠ G.head y →
        Relation.ReflTransGen (st G T) (G.head x) (G.head y) → False := by
      intro x y hx hy hxy hne' hr
      rcases Relation.ReflTransGen.cases_tail hr with heq | ⟨c, hc1, hc2⟩
      · exact hne' heq.symm
      · have := st_in h hc2 ⟨y, hy, rfl, rfl⟩
        subst this
        rw [← hxy] at hc1
        exact acyc h _ (Relation.TransGen.head'_iff.2 ⟨_, ⟨x, hx, rfl, rfl⟩, hc1⟩)
    rcases comparable h hu1 _ hu2 with hr | hr
    · exact hback h1.1 h2.1 ht hc hr
    · exact hback h2.1 h1.1 ht.symm (Ne.symm hc) hr
  have hu := Finset.card_union_of_disjoint hdisj
  have hsub : sub (G := G) (T := T) (G.head e1) ∪ sub (G := G) (T := T) (G.head e2) ⊆
      (sub (G := G) (T := T) (G.tail e1)).erase (G.tail e1) := by
    apply Finset.union_subset (sub_child h h1.1)
    rw [ht]; exact sub_child h h2.1
  have := Finset.card_le_card hsub
  have h3 : G.tail e1 ∈ sub (G := G) (T := T) (G.tail e1) := mem_sub.2 Relation.ReflTransGen.refl
  rw [Finset.card_erase_of_mem h3] at this
  rw [ht] at h1 this
  omega

def hs (x y : Fin n) : Prop := ∃ e ∈ heavyEdges G T, G.tail e = x ∧ G.head e = y

theorem hs_st {x y : Fin n} (hh : hs (G := G) (T := T) x y) : st G T x y := by
  obtain ⟨e, he, h1, h2⟩ := hh
  exact ⟨e, (Finset.mem_filter.1 he).1, h1, h2⟩

theorem hr_rt {x y : Fin n} (hh : Relation.ReflTransGen (hs (G := G) (T := T)) x y) :
    Relation.ReflTransGen (st G T) x y := Relation.ReflTransGen.mono (fun _ _ h => hs_st h) _ _ hh

theorem chain_sub : ∀ (fuel : ℕ) (v : Fin n) (e : Fin m), e ∈ heavyChain G T fuel v →
    e ∈ heavyEdges G T ∧ Relation.ReflTransGen (hs (G := G) (T := T)) v (G.tail e) := by
  intro fuel
  induction fuel with
  | zero => intro v e he; simp [heavyChain] at he
  | succ k ih =>
    intro v e he
    simp only [heavyChain] at he
    split at he
    · simp at he
    · rename_i e0 he0
      have hm : e0 ∈ (heavyEdges G T).filter (fun e => G.tail e = v) := by
        rw [← Finset.mem_sort (· ≤ ·)]; exact List.mem_of_mem_head? he0
      rw [Finset.mem_filter] at hm
      rcases List.mem_cons.1 he with rfl | he
      · exact ⟨hm.1, by rw [hm.2]⟩
      · obtain ⟨h1, h2⟩ := ih _ e he
        exact ⟨h1, Relation.ReflTransGen.head ⟨e0, hm.1, hm.2, rfl⟩ h2⟩

theorem chain_nodup (h : TF G r T) : ∀ (fuel : ℕ) (v : Fin n), (heavyChain G T fuel v).Nodup := by
  intro fuel
  induction fuel with
  | zero => intro v; simp [heavyChain]
  | succ k ih =>
    intro v
    simp only [heavyChain]
    split
    · simp
    · rename_i e0 he0
      have hm : e0 ∈ (heavyEdges G T).filter (fun e => G.tail e = v) := by
        rw [← Finset.mem_sort (· ≤ ·)]; exact List.mem_of_mem_head? he0
      rw [Finset.mem_filter] at hm
      refine List.nodup_cons.2 ⟨?_, ih _⟩
      intro hin
      obtain ⟨_, h2⟩ := chain_sub k _ e0 hin
      exact acyc h _ (Relation.TransGen.head'_iff.2 ⟨_, hs_st ⟨e0, hm.1, rfl, rfl⟩, hr_rt h2⟩)

theorem chain_complete (h : TF G r T) : ∀ (fuel : ℕ) (v : Fin n),
    (sub (G := G) (T := T) v).card ≤ fuel → ∀ e, e ∈ heavyEdges G T →
    Relation.ReflTransGen (hs (G := G) (T := T)) v (G.tail e) → e ∈ heavyChain G T fuel v := by
  intro fuel
  induction fuel with
  | zero =>
    intro v hv
    have : v ∈ sub (G := G) (T := T) v := mem_sub.2 Relation.ReflTransGen.refl
    have := Finset.card_pos.2 ⟨_, this⟩
    omega
  | succ k ih =>
    intro v hv e he hp
    simp only [heavyChain]
    split
    · rename_i hnone
      exfalso
      have hex : ∃ e' ∈ heavyEdges G T, G.tail e' = v := by
        rcases Relation.ReflTransGen.cases_head hp with heq | ⟨c, ⟨e', he', h1, _⟩, _⟩
        · exact ⟨e, he, heq.symm⟩
        · exact ⟨e', he', h1⟩
      obtain ⟨e', he', h1⟩ := hex
      have : e' ∈ ((heavyEdges G T).filter (fun e => G.tail e = v)).sort (· ≤ ·) := by
        rw [Finset.mem_sort, Finset.mem_filter]; exact ⟨he', h1⟩
      rw [List.head?_eq_none_iff] at hnone
      rw [hnone] at this; simp at this
    · rename_i e0 he0
      have hm : e0 ∈ (heavyEdges G T).filter (fun e => G.tail e = v) := by
        rw [← Finset.mem_sort (· ≤ ·)]; exact List.mem_of_mem_head? he0
      rw [Finset.mem_filter] at hm
      rcases Relation.ReflTransGen.cases_head hp with heq | ⟨c, ⟨e', he', h1, h2⟩, hc⟩
      · have : e = e0 := heavy_unique h he hm.1 (by rw [hm.2, heq])
        subst this; exact List.mem_cons_self
      · have : e' = e0 := heavy_unique h he' hm.1 (by rw [hm.2, h1])
        subst this
        apply List.mem_cons_of_mem
        have hc0 := card_child h (Finset.mem_filter.1 hm.1).1
        rw [hm.2] at hc0
        exact ih _ (by omega) e he (by rw [← h2] at hc; exact hc)

def Top (v : Fin n) : Prop := v = r ∨ ∃ e ∈ T \ heavyEdges G T, G.head e = v

theorem top_exists (h : TF G r T) (x : Fin n) :
    ∃ t, Top (G := G) (r := r) (T := T) t ∧ Relation.ReflTransGen (hs (G := G) (T := T)) t x := by
  induction h.reach x with
  | refl => exact ⟨r, Or.inl rfl, Relation.ReflTransGen.refl⟩
  | @tail y x _ hyx ih =>
    obtain ⟨a, ha, h1, h2⟩ := hyx
    by_cases hh : a ∈ heavyEdges G T
    · obtain ⟨t, ht, hp⟩ := ih
      exact ⟨t, ht, hp.tail ⟨a, hh, h1, h2⟩⟩
    · exact ⟨x, Or.inr ⟨a, Finset.mem_sdiff.2 ⟨ha, hh⟩, h2⟩, Relation.ReflTransGen.refl⟩

theorem pass (h : TF G r T) {a x : Fin n} (hp : Relation.ReflTransGen (hs (G := G) (T := T)) a x) :
    ∀ b, Relation.ReflTransGen (st G T) a b → Relation.ReflTransGen (st G T) b x →
      b = a ∨ ∃ e ∈ heavyEdges G T, G.head e = b := by
  induction hp with
  | refl => intro b h1 h2; exact Or.inl (rtg_antisymm h h1 h2).symm
  | @tail y x _ hyx ih =>
    intro b h1 h2
    obtain ⟨e, he, het, heh⟩ := hyx
    rcases Relation.ReflTransGen.cases_tail h2 with rfl | ⟨y', hby', hy'⟩
    · exact Or.inr ⟨e, he, heh⟩
    · have := st_in h hy' ⟨e, (Finset.mem_filter.1 he).1, het, heh⟩
      subst this
      exact ih b h1 hby'

theorem top_unique (h : TF G r T) {t1 t2 x : Fin n} (ht1 : Top (G := G) (r := r) (T := T) t1)
    (ht2 : Top (G := G) (r := r) (T := T) t2)
    (h1 : Relation.ReflTransGen (hs (G := G) (T := T)) t1 x)
    (h2 : Relation.ReflTransGen (hs (G := G) (T := T)) t2 x) : t1 = t2 := by
  have key : ∀ {s1 s2 : Fin n}, Top (G := G) (r := r) (T := T) s2 →
      Relation.ReflTransGen (hs (G := G) (T := T)) s1 x →
      Relation.ReflTransGen (st G T) s1 s2 → Relation.ReflTransGen (st G T) s2 x → s2 = s1 := by
    intro s1 s2 hs2 hp hr1 hr2
    rcases pass h hp s2 hr1 hr2 with heq | ⟨e, he, hh⟩
    · exact heq
    · exfalso
      have heT := (Finset.mem_filter.1 he).1
      rcases hs2 with rfl | ⟨l, hl, hlh⟩
      · exact h.root e heT hh
      · rw [Finset.mem_sdiff] at hl
        have := in_unique h heT hl.1 (by rw [hh, hlh])
        subst this; exact hl.2 he
  rcases comparable h (hr_rt h1) _ (hr_rt h2) with hr | hr
  · exact (key ht2 h1 hr (hr_rt h2)).symm
  · exact key ht1 h2 hr (hr_rt h1)

theorem pieceEdges_pos {v : Fin n} (ht : Top (G := G) (r := r) (T := T) v) :
    pieceEdges G r T (.inl v) = heavyChain G T n v := by
  unfold Top at ht; simp only [pieceEdges]; rw [if_pos ht]

theorem pieceEdges_neg {v : Fin n} (ht : ¬ Top (G := G) (r := r) (T := T) v) :
    pieceEdges G r T (.inl v) = [] := by
  unfold Top at ht; simp only [pieceEdges]; rw [if_neg ht]

theorem piece_sub (key : PieceKey n m) (f : Fin m) (hf : f ∈ pieceEdges G r T key) : f ∈ T := by
  cases key with
  | inl v =>
    by_cases ht : Top (G := G) (r := r) (T := T) v
    · rw [pieceEdges_pos ht] at hf
      exact (Finset.mem_filter.1 (chain_sub n v f hf).1).1
    · rw [pieceEdges_neg ht] at hf; simp at hf
  | inr e =>
    simp only [pieceEdges] at hf
    split_ifs at hf with hh
    · rw [List.mem_singleton] at hf; subst hf; exact (Finset.mem_sdiff.1 hh).1
    · simp at hf

theorem piece_nodup (h : TF G r T) (key : PieceKey n m) : (pieceEdges G r T key).Nodup := by
  cases key with
  | inl v =>
    by_cases ht : Top (G := G) (r := r) (T := T) v
    · rw [pieceEdges_pos ht]; exact chain_nodup h n v
    · rw [pieceEdges_neg ht]; simp
  | inr e =>
    simp only [pieceEdges]; split_ifs <;> simp

theorem piece_exists (h : TF G r T) (f : Fin m) (hf : f ∈ T) : ∃ key, f ∈ pieceEdges G r T key := by
  by_cases hh : f ∈ heavyEdges G T
  · obtain ⟨t, ht, hp⟩ := top_exists h (G.tail f)
    refine ⟨.inl t, ?_⟩
    rw [pieceEdges_pos ht]
    apply chain_complete h n t _ f hh hp
    calc (sub (G := G) (T := T) t).card ≤ (Finset.univ : Finset (Fin n)).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = n := by simp
  · refine ⟨.inr f, ?_⟩
    simp only [pieceEdges]
    rw [if_pos (Finset.mem_sdiff.2 ⟨hf, hh⟩)]; simp

theorem piece_unique (h : TF G r T) (f : Fin m) (k1 k2 : PieceKey n m)
    (h1 : f ∈ pieceEdges G r T k1) (h2 : f ∈ pieceEdges G r T k2) : k1 = k2 := by
  cases k1 with
  | inl t1 =>
    by_cases ht1 : Top (G := G) (r := r) (T := T) t1
    swap; · rw [pieceEdges_neg ht1] at h1; simp at h1
    rw [pieceEdges_pos ht1] at h1
    obtain ⟨hh1, hp1⟩ := chain_sub n t1 f h1
    cases k2 with
    | inl t2 =>
      by_cases ht2 : Top (G := G) (r := r) (T := T) t2
      swap; · rw [pieceEdges_neg ht2] at h2; simp at h2
      rw [pieceEdges_pos ht2] at h2
      obtain ⟨_, hp2⟩ := chain_sub n t2 f h2
      rw [top_unique h ht1 ht2 hp1 hp2]
    | inr e2 =>
      simp only [pieceEdges] at h2
      split_ifs at h2 with he2
      · rw [List.mem_singleton] at h2; subst h2
        exact absurd hh1 (Finset.mem_sdiff.1 he2).2
      · simp at h2
  | inr e1 =>
    simp only [pieceEdges] at h1
    split_ifs at h1 with he1
    swap; · simp at h1
    rw [List.mem_singleton] at h1; subst h1
    cases k2 with
    | inl t2 =>
      by_cases ht2 : Top (G := G) (r := r) (T := T) t2
      · rw [pieceEdges_pos ht2] at h2
        exact absurd (chain_sub n t2 f h2).1 (Finset.mem_sdiff.1 he1).2
      · rw [pieceEdges_neg ht2] at h2; simp at h2
    | inr e2 =>
      simp only [pieceEdges] at h2
      split_ifs at h2 with he2
      · rw [List.mem_singleton] at h2; rw [h2]
      · simp at h2

end HL

section Path
variable {n m : ℕ} {G : Graph n m} {r : Fin n} {T : Finset (Fin m)}

theorem undir_symm' {T' : Finset (Fin m)} {u v : Fin n}
    (h : UndirectedReach G T' u v) : UndirectedReach G T' v u := by
  unfold UndirectedReach at *
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail y z _ hyz ih =>
    obtain ⟨e, he, h'⟩ := hyz
    exact Relation.ReflTransGen.head ⟨e, he, h'.symm⟩ ih

theorem ureach_sub (h : TF G r T) {f : Fin m} (hf : f ∈ T) {u v : Fin n}
    (huv : UndirectedReach G (T.erase f) u v) :
    (Relation.ReflTransGen (st G T) (G.head f) u ↔ Relation.ReflTransGen (st G T) (G.head f) v) := by
  have step : ∀ {e : Fin m}, e ∈ T → e ≠ f →
      (Relation.ReflTransGen (st G T) (G.head f) (G.tail e) ↔
        Relation.ReflTransGen (st G T) (G.head f) (G.head e)) := by
    intro e he hne
    constructor
    · intro hs; exact hs.tail ⟨e, he, rfl, rfl⟩
    · intro hs
      rcases Relation.ReflTransGen.cases_tail hs with h1 | ⟨z, hz, a, ha, haz, hae⟩
      · exact absurd (in_unique h he hf h1) hne
      · have : a = e := in_unique h ha he hae
        subst this
        rw [haz]; exact hz
  induction huv with
  | refl => exact Iff.rfl
  | @tail s t _ hst ih =>
    obtain ⟨e, he, hst⟩ := hst
    have hne : e ≠ f := Finset.ne_of_mem_erase he
    have heT : e ∈ T := Finset.mem_of_mem_erase he
    have := step heT hne
    rcases hst with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · subst h1; subst h2; exact ih.trans this
    · subst h1; subst h2; exact ih.trans this.symm

theorem st_ureach {T' : Finset (Fin m)} {x y : Fin n}
    (hxy : Relation.ReflTransGen (st G T') x y) : UndirectedReach G T' x y := by
  unfold UndirectedReach
  exact Relation.ReflTransGen.mono (fun a b ⟨e, he, h1, h2⟩ => ⟨e, he, Or.inl ⟨h1, h2⟩⟩) _ _ hxy

theorem avoid_out {f : Fin m} (hf : f ∈ T) : ∀ y, Relation.ReflTransGen (st G T) r y →
    ¬ Relation.ReflTransGen (st G T) (G.head f) y → Relation.ReflTransGen (st G (T.erase f)) r y := by
  intro y hy
  induction hy with
  | refl => intro _; exact Relation.ReflTransGen.refl
  | @tail z y _ hzy ih =>
    intro hn
    obtain ⟨a, ha, h1, h2⟩ := hzy
    have hz : ¬ Relation.ReflTransGen (st G T) (G.head f) z := fun hc => hn (hc.tail ⟨a, ha, h1, h2⟩)
    refine (ih hz).tail ⟨a, Finset.mem_erase.2 ⟨?_, ha⟩, h1, h2⟩
    rintro rfl; exact hn (by rw [h2])

theorem avoid_in (h : TF G r T) {f : Fin m} (hf : f ∈ T) : ∀ y, Relation.ReflTransGen (st G T) (G.head f) y →
    Relation.ReflTransGen (st G (T.erase f)) (G.head f) y := by
  intro y hy
  induction hy with
  | refl => exact Relation.ReflTransGen.refl
  | @tail z y hz hzy ih =>
    obtain ⟨a, ha, h1, h2⟩ := hzy
    refine ih.tail ⟨a, Finset.mem_erase.2 ⟨?_, ha⟩, h1, h2⟩
    rintro rfl
    rw [← h1] at hz
    exact acyc h _ (Relation.TransGen.head'_iff.2 ⟨_, ⟨a, ha, rfl, rfl⟩, hz⟩)

theorem path_iff (h : TF G r T) (e f : Fin m) :
    f ∈ pathEdges G T e ↔ f ∈ T ∧ ¬ (Relation.ReflTransGen (st G T) (G.head f) (G.tail e) ↔
      Relation.ReflTransGen (st G T) (G.head f) (G.head e)) := by
  classical
  unfold pathEdges
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨hf, hn⟩
    refine ⟨hf, fun hiff => hn ?_⟩
    by_cases hu : Relation.ReflTransGen (st G T) (G.head f) (G.tail e)
    · have hv := hiff.1 hu
      exact Relation.ReflTransGen.trans (undir_symm' (st_ureach (avoid_in h hf _ hu)))
        (st_ureach (avoid_in h hf _ hv))
    · have hv : ¬ _ := fun hc => hu (hiff.2 hc)
      exact Relation.ReflTransGen.trans
        (undir_symm' (st_ureach (avoid_out hf _ (h.reach _) hu)))
        (st_ureach (avoid_out hf _ (h.reach _) hv))
  · rintro ⟨hf, hn⟩
    exact ⟨hf, fun hr => hn (ureach_sub h hf hr)⟩

noncomputable def anc (x : Fin n) : Finset (Fin m) := by
  classical
  exact T.filter (fun f => Relation.ReflTransGen (st G T) (G.head f) x)

theorem mem_anc {x : Fin n} {f : Fin m} :
    f ∈ anc (G := G) (T := T) x ↔ f ∈ T ∧ Relation.ReflTransGen (st G T) (G.head f) x := by
  unfold anc; simp

noncomputable def lights (x : Fin n) : Finset (Fin m) := by
  classical
  exact (anc (G := G) (T := T) x).filter (fun f => f ∉ heavyEdges G T)

theorem mem_lights {x : Fin n} {f : Fin m} :
    f ∈ lights (G := G) (T := T) x ↔ f ∈ T ∧ Relation.ReflTransGen (st G T) (G.head f) x ∧
      f ∉ heavyEdges G T := by
  unfold lights; rw [Finset.mem_filter, mem_anc, and_assoc]

theorem anc_root (h : TF G r T) : anc (G := G) (T := T) r = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro f hf
  rw [mem_anc] at hf
  rcases Relation.ReflTransGen.cases_tail hf.2 with h1 | ⟨z, _, a, ha, _, har⟩
  · exact h.root f hf.1 h1.symm
  · exact h.root a ha har

theorem anc_step (h : TF G r T) {a : Fin m} (ha : a ∈ T) (f : Fin m) :
    f ∈ anc (G := G) (T := T) (G.head a) ↔ f = a ∨ f ∈ anc (G := G) (T := T) (G.tail a) := by
  rw [mem_anc, mem_anc]
  constructor
  · rintro ⟨hf, hr⟩
    rcases Relation.ReflTransGen.cases_tail hr with h1 | ⟨z, hz, hzs⟩
    · exact Or.inl (in_unique h hf ha h1.symm)
    · have := st_in h hzs ⟨a, ha, rfl, rfl⟩
      subst this
      exact Or.inr ⟨hf, hz⟩
  · rintro (rfl | ⟨hf, hr⟩)
    · exact ⟨ha, Relation.ReflTransGen.refl⟩
    · exact ⟨hf, hr.tail ⟨a, ha, rfl, rfl⟩⟩

theorem not_anc_self (h : TF G r T) {a : Fin m} (ha : a ∈ T) :
    a ∉ anc (G := G) (T := T) (G.tail a) := by
  rw [mem_anc]
  rintro ⟨_, hr⟩
  exact acyc h _ (Relation.TransGen.head'_iff.2 ⟨_, ⟨a, ha, rfl, rfl⟩, hr⟩)

theorem light_bound (h : TF G r T) (x : Fin n) :
    2 ^ (lights (G := G) (T := T) x).card * (sub (G := G) (T := T) x).card ≤ n := by
  classical
  induction h.reach x with
  | refl =>
    have : lights (G := G) (T := T) r = ∅ := by
      unfold lights; rw [anc_root h]; rfl
    rw [this]
    simpa using (Finset.card_le_univ (sub (G := G) (T := T) r)).trans (by simp)
  | @tail y x _ hyx ih =>
    obtain ⟨a, ha, h1, h2⟩ := hyx
    subst h1; subst h2
    have hcc := card_child h ha
    by_cases hh : a ∈ heavyEdges G T
    · have : lights (G := G) (T := T) (G.head a) = lights (G := G) (T := T) (G.tail a) := by
        ext f
        unfold lights
        rw [Finset.mem_filter, Finset.mem_filter, anc_step h ha]
        constructor
        · rintro ⟨rfl | hf, hn⟩
          · exact absurd hh hn
          · exact ⟨hf, hn⟩
        · rintro ⟨hf, hn⟩; exact ⟨Or.inr hf, hn⟩
      rw [this]
      calc _ ≤ 2 ^ (lights (G := G) (T := T) (G.tail a)).card * (sub (G := G) (T := T) (G.tail a)).card :=
            Nat.mul_le_mul_left _ (by omega)
        _ ≤ n := ih
    · have : lights (G := G) (T := T) (G.head a) = insert a (lights (G := G) (T := T) (G.tail a)) := by
        ext f
        unfold lights
        rw [Finset.mem_insert, Finset.mem_filter, Finset.mem_filter, anc_step h ha]
        constructor
        · rintro ⟨rfl | hf, hn⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hf, hn⟩
        · rintro (rfl | ⟨hf, hn⟩)
          · exact ⟨Or.inl rfl, hh⟩
          · exact ⟨Or.inr hf, hn⟩
      have hnot : a ∉ lights (G := G) (T := T) (G.tail a) := by
        unfold lights; rw [Finset.mem_filter]; exact fun hc => not_anc_self h ha hc.1
      rw [this, Finset.card_insert_of_notMem hnot, pow_succ]
      have hl : 2 * (sub (G := G) (T := T) (G.head a)).card ≤ (sub (G := G) (T := T) (G.tail a)).card := by
        rw [mem_heavy] at hh; push Not at hh; exact hh ha
      calc 2 ^ (lights (G := G) (T := T) (G.tail a)).card * 2 * (sub (G := G) (T := T) (G.head a)).card
          = 2 ^ (lights (G := G) (T := T) (G.tail a)).card * (2 * (sub (G := G) (T := T) (G.head a)).card) := by ring
        _ ≤ 2 ^ (lights (G := G) (T := T) (G.tail a)).card * (sub (G := G) (T := T) (G.tail a)).card :=
            Nat.mul_le_mul_left _ hl
        _ ≤ n := ih

theorem lights_log (h : TF G r T) (x : Fin n) :
    (lights (G := G) (T := T) x).card ≤ Nat.log 2 n := by
  apply Nat.le_log_of_pow_le (by norm_num)
  have h1 := light_bound h x
  have h2 : 1 ≤ (sub (G := G) (T := T) x).card :=
    Finset.card_pos.2 ⟨x, mem_sub.2 Relation.ReflTransGen.refl⟩
  calc 2 ^ _ = 2 ^ (lights (G := G) (T := T) x).card * 1 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h2
    _ ≤ n := h1

theorem chain_cons (k : ℕ) (v : Fin n) : heavyChain G T (k + 1) v = [] ∨
    ∃ e0, e0 ∈ heavyEdges G T ∧ G.tail e0 = v ∧ heavyChain G T (k + 1) v = e0 :: heavyChain G T k (G.head e0) := by
  simp only [heavyChain]
  split
  · exact Or.inl rfl
  · rename_i e0 he0
    have hm : e0 ∈ (heavyEdges G T).filter (fun e => G.tail e = v) := by
      rw [← Finset.mem_sort (· ≤ ·)]; exact List.mem_of_mem_head? he0
    rw [Finset.mem_filter] at hm
    exact Or.inr ⟨e0, hm.1, hm.2, rfl⟩

theorem chain_order (h : TF G r T) : ∀ (fuel : ℕ) (v : Fin n) (i j : ℕ) (hi : i < (heavyChain G T fuel v).length)
    (hj : j < (heavyChain G T fuel v).length), i ≤ j →
    Relation.ReflTransGen (st G T) (G.head (heavyChain G T fuel v)[i]) (G.head (heavyChain G T fuel v)[j]) := by
  intro fuel
  induction fuel with
  | zero => intro v i j hi; simp [heavyChain] at hi
  | succ k ih =>
    intro v i j hi hj hij
    rcases chain_cons (G := G) (T := T) k v with hc | ⟨e0, hh0, ht0, hc⟩
    · simp only [hc, List.length_nil] at hi; omega
    · have hi' : i < (e0 :: heavyChain G T k (G.head e0)).length := by rw [← hc]; exact hi
      have hj' : j < (e0 :: heavyChain G T k (G.head e0)).length := by rw [← hc]; exact hj
      have key : Relation.ReflTransGen (st G T) (G.head (e0 :: heavyChain G T k (G.head e0))[i])
          (G.head (e0 :: heavyChain G T k (G.head e0))[j]) := by
        simp only [List.length_cons] at hi' hj'
        rcases Nat.eq_zero_or_pos i with rfl | hip
        · rcases Nat.eq_zero_or_pos j with rfl | hjp
          · exact Relation.ReflTransGen.refl
          · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
            simp only [List.getElem_cons_zero, List.getElem_cons_succ]
            have hmem := List.getElem_mem (l := heavyChain G T k (G.head e0)) (n := j') (by omega)
            obtain ⟨hh, hp⟩ := chain_sub k _ _ hmem
            exact (hr_rt hp).tail (hs_st ⟨_, hh, rfl, rfl⟩)
        · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
          obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
          simp only [List.getElem_cons_succ]
          exact ih _ i' j' (by omega) (by omega) (by omega)
      have e1 : (heavyChain G T (k + 1) v)[i] = (e0 :: heavyChain G T k (G.head e0))[i] := by
        simp only [hc]
      have e2 : (heavyChain G T (k + 1) v)[j] = (e0 :: heavyChain G T k (G.head e0))[j] := by
        simp only [hc]
      rw [e1, e2]; exact key

theorem piece_order (h : TF G r T) (key : PieceKey n m) (i j : ℕ) (hi : i < (pieceEdges G r T key).length)
    (hj : j < (pieceEdges G r T key).length) (hij : i ≤ j) :
    Relation.ReflTransGen (st G T) (G.head (pieceEdges G r T key)[i]) (G.head (pieceEdges G r T key)[j]) := by
  cases key with
  | inl v =>
    by_cases ht : Top (G := G) (r := r) (T := T) v
    · have e := pieceEdges_pos (G := G) (r := r) (T := T) ht
      have := chain_order h n v i j (by rw [← e]; exact hi) (by rw [← e]; exact hj) hij
      simp only [e]; exact this
    · have e := pieceEdges_neg (G := G) (r := r) (T := T) ht
      simp only [e, List.length_nil] at hi; omega
  | inr e =>
    have hl : (pieceEdges G r T (.inr e)).length ≤ 1 := by
      simp only [pieceEdges]; split_ifs <;> simp
    have : i = j := by omega
    subst this; exact Relation.ReflTransGen.refl

theorem key_meets (h : TF G r T) (x : Fin n) (key : PieceKey n m) (f : Fin m)
    (hf : f ∈ pieceEdges G r T key) (hfa : f ∈ anc (G := G) (T := T) x) :
    key = .inl r ∨ (∃ l ∈ lights (G := G) (T := T) x, key = .inr l) ∨
      (∃ l ∈ lights (G := G) (T := T) x, key = .inl (G.head l)) := by
  rw [mem_anc] at hfa
  cases key with
  | inl t =>
    by_cases ht : Top (G := G) (r := r) (T := T) t
    · rw [pieceEdges_pos ht] at hf
      obtain ⟨_, hp⟩ := chain_sub n t f hf
      have htx : Relation.ReflTransGen (st G T) t x :=
        ((hr_rt hp).tail ⟨f, hfa.1, rfl, rfl⟩).trans hfa.2
      rcases ht with rfl | ⟨l, hl, hlh⟩
      · exact Or.inl rfl
      · rw [Finset.mem_sdiff] at hl
        refine Or.inr (Or.inr ⟨l, mem_lights.2 ⟨hl.1, by rw [hlh]; exact htx, hl.2⟩, by rw [hlh]⟩)
    · rw [pieceEdges_neg ht] at hf; simp at hf
  | inr e =>
    simp only [pieceEdges] at hf
    split_ifs at hf with he
    · rw [List.mem_singleton] at hf; subst hf
      exact Or.inr (Or.inl ⟨f, mem_lights.2 ⟨hfa.1, hfa.2, (Finset.mem_sdiff.1 he).2⟩, rfl⟩)
    · simp at hf

end Path

end CS

namespace CS
open DirectedGlobalMincut.Sampling BasicPackArb.Main MenuPricing

theorem seg_eq (a b h : ℕ) : segTree a b h =
    if 2 ≤ b - a then (a, b, h) :: (segTree a ((a + b) / 2) (h + 1) ++ segTree ((a + b) / 2) b (h + 1))
    else [(a, b, h)] := by
  rw [segTree]

theorem seg_root (a b h : ℕ) : (a, b, h) ∈ segTree a b h := by
  rw [seg_eq]; split_ifs <;> simp

theorem seg_bounds : ∀ (d a b h0 : ℕ), b - a = d → a < b → ∀ x ∈ segTree a b h0,
    a ≤ x.1 ∧ x.1 < x.2.1 ∧ x.2.1 ≤ b ∧ h0 ≤ x.2.2 := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro a b h0 hd hab x hx
    rw [seg_eq] at hx
    split_ifs at hx with h2
    · simp only [List.mem_cons, List.mem_append] at hx
      rcases hx with rfl | hx | hx
      · simp; omega
      · have := ih ((a + b) / 2 - a) (by omega) a ((a + b) / 2) (h0 + 1) rfl (by omega) x hx
        omega
      · have := ih (b - (a + b) / 2) (by omega) ((a + b) / 2) b (h0 + 1) rfl (by omega) x hx
        omega
    · simp only [List.mem_singleton] at hx
      subst hx; simp; omega

theorem seg_top : ∀ (d a b h0 : ℕ), b - a = d → a < b → ∀ x ∈ segTree a b h0,
    x.2.2 = h0 → x = (a, b, h0) := by
  intro d a b h0 hd hab x hx hx0
  rw [seg_eq] at hx
  split_ifs at hx with h2
  · simp only [List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | hx | hx
    · rfl
    · have := seg_bounds _ a ((a + b) / 2) (h0 + 1) rfl (by omega) x hx; omega
    · have := seg_bounds _ ((a + b) / 2) b (h0 + 1) rfl (by omega) x hx; omega
  · simpa using hx

theorem seg_disj : ∀ (d a b h0 : ℕ), b - a = d → a < b → ∀ x ∈ segTree a b h0,
    ∀ y ∈ segTree a b h0, x.2.2 = y.2.2 → x.1 < y.2.1 → y.1 < x.2.1 → x = y := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro a b h0 hd hab x hx y hy h1 h2 h3
    rw [seg_eq] at hx hy
    split_ifs at hx hy with hc
    · simp only [List.mem_cons, List.mem_append] at hx hy
      have bL := seg_bounds _ a ((a + b) / 2) (h0 + 1) rfl (by omega)
      have bR := seg_bounds _ ((a + b) / 2) b (h0 + 1) rfl (by omega)
      rcases hx with rfl | hx | hx <;> rcases hy with rfl | hy | hy
      · rfl
      · have := bL y hy; simp at h1; omega
      · have := bR y hy; simp at h1; omega
      · have := bL x hx; simp at h1; omega
      · exact ih _ (by omega) a _ _ rfl (by omega) x hx y hy h1 h2 h3
      · have := bL x hx; have := bR y hy; omega
      · have := bR x hx; simp at h1; omega
      · have := bR x hx; have := bL y hy; omega
      · exact ih _ (by omega) _ b _ rfl (by omega) x hx y hy h1 h2 h3
    · simp only [List.mem_singleton] at hx hy
      rw [hx, hy]

theorem seg_parent : ∀ (d a b h0 : ℕ), b - a = d → a < b → ∀ x ∈ segTree a b h0,
    h0 < x.2.2 → ∃ p ∈ segTree a b h0, p.2.2 + 1 = x.2.2 ∧ p.1 ≤ x.1 ∧ x.2.1 ≤ p.2.1 ∧
      (x.1 = p.1 ∨ x.2.1 = p.2.1) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro a b h0 hd hab x hx hlt
    have hx' := hx
    rw [seg_eq] at hx
    split_ifs at hx with hc
    · have memL : ∀ z ∈ segTree a ((a + b) / 2) (h0 + 1), z ∈ segTree a b h0 := by
        intro z hz; rw [seg_eq, if_pos hc]; simp [hz]
      have memR : ∀ z ∈ segTree ((a + b) / 2) b (h0 + 1), z ∈ segTree a b h0 := by
        intro z hz; rw [seg_eq, if_pos hc]; simp [hz]
      simp only [List.mem_cons, List.mem_append] at hx
      rcases hx with rfl | hx | hx
      · simp at hlt
      · by_cases hq : x.2.2 = h0 + 1
        · have := seg_top _ a ((a + b) / 2) (h0 + 1) rfl (by omega) x hx hq
          subst this
          exact ⟨(a, b, h0), seg_root _ _ _, rfl, le_refl _, by simp; omega, Or.inl rfl⟩
        · have hb := seg_bounds _ a ((a + b) / 2) (h0 + 1) rfl (by omega) x hx
          obtain ⟨p, hp, h1⟩ := ih _ (by omega) a ((a + b) / 2) (h0 + 1) rfl (by omega) x hx (by omega)
          exact ⟨p, memL p hp, h1⟩
      · by_cases hq : x.2.2 = h0 + 1
        · have := seg_top _ ((a + b) / 2) b (h0 + 1) rfl (by omega) x hx hq
          subst this
          exact ⟨(a, b, h0), seg_root _ _ _, rfl, by simp; omega, le_refl _, Or.inr rfl⟩
        · have hb := seg_bounds _ ((a + b) / 2) b (h0 + 1) rfl (by omega) x hx
          obtain ⟨p, hp, h1⟩ := ih _ (by omega) ((a + b) / 2) b (h0 + 1) rfl (by omega) x hx (by omega)
          exact ⟨p, memR p hp, h1⟩
    · simp only [List.mem_singleton] at hx
      subst hx; simp at hlt

theorem seg_depth : ∀ (d a b h0 : ℕ), b - a = d → a < b → ∀ x ∈ segTree a b h0,
    2 ^ (x.2.2 - h0) < 2 * (b - a) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro a b h0 hd hab x hx
    rw [seg_eq] at hx
    split_ifs at hx with hc
    · simp only [List.mem_cons, List.mem_append] at hx
      have key : ∀ c, 2 * c ≤ d + 1 → 1 ≤ c → ∀ j : ℕ, 2 ^ j < 2 * c →
          2 ^ (j + 1) < 2 * (b - a) := by
        intro c hc1 _ j hj
        rw [pow_succ]
        rcases Nat.eq_zero_or_pos j with rfl | hjp
        · simp; omega
        · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
          rw [pow_succ] at hj ⊢
          omega
      rcases hx with rfl | hx | hx
      · simp; omega
      · have hb := seg_bounds _ a ((a + b) / 2) (h0 + 1) rfl (by omega) x hx
        have := ih _ (by omega) a ((a + b) / 2) (h0 + 1) rfl (by omega) x hx
        have e : x.2.2 - h0 = (x.2.2 - (h0 + 1)) + 1 := by omega
        rw [e]
        exact key ((a + b) / 2 - a) (by omega) (by omega) _ this
      · have hb := seg_bounds _ ((a + b) / 2) b (h0 + 1) rfl (by omega) x hx
        have := ih _ (by omega) ((a + b) / 2) b (h0 + 1) rfl (by omega) x hx
        have e : x.2.2 - h0 = (x.2.2 - (h0 + 1)) + 1 := by omega
        rw [e]
        exact key (b - (a + b) / 2) (by omega) (by omega) _ this
    · simp only [List.mem_singleton] at hx
      subst hx; simp; omega

theorem seg_length : ∀ (d a b h0 : ℕ), b - a = d → a < b →
    (segTree a b h0).length + 1 ≤ 2 * (b - a) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro a b h0 hd hab
    rw [seg_eq]
    split_ifs with hc
    · have h1 := ih _ (by omega) a ((a + b) / 2) (h0 + 1) rfl (by omega)
      have h2 := ih _ (by omega) ((a + b) / 2) b (h0 + 1) rfl (by omega)
      simp only [List.length_cons, List.length_append]
      omega
    · simp; omega

theorem mem_segInt {A : Type} {es : List A} {z : ℕ × ℕ × ℕ} :
    z ∈ segmentIntervals es ↔ es ≠ [] ∧ z ∈ segTree 0 es.length 0 := by
  unfold segmentIntervals; cases es <;> simp

theorem segInt_length {A : Type} (es : List A) : (segmentIntervals es).length ≤ 2 * es.length := by
  unfold segmentIntervals
  cases es with
  | nil => simp
  | cons x xs =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    have := seg_length _ 0 (x :: xs).length 0 rfl (by simp)
    omega

theorem edge_mem {A : Type} (es : List A) (p : ℕ × ℕ × ℕ) (i : ℕ) (h1 : p.1 ≤ i) (h2 : i < p.2.1)
    (hi : i < es.length) : es[i] ∈ intervalEdges es p := by
  unfold intervalEdges
  have hlen : i - p.1 < ((es.drop p.1).take (p.2.1 - p.1)).length := by
    simp; omega
  have : ((es.drop p.1).take (p.2.1 - p.1))[i - p.1] = es[i] := by
    simp [List.getElem_take, List.getElem_drop]
    congr 1; omega
  rw [← this]; exact List.getElem_mem hlen

theorem edge_of_mem {A : Type} (es : List A) (p : ℕ × ℕ × ℕ) (x : A) (hx : x ∈ intervalEdges es p) :
    ∃ i, ∃ h : i < es.length, p.1 ≤ i ∧ i < p.2.1 ∧ es[i] = x := by
  unfold intervalEdges at hx
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hx
  simp only [List.length_take, List.length_drop] at hk
  refine ⟨p.1 + k, by omega, by omega, by omega, ?_⟩
  simp [List.getElem_take, List.getElem_drop]

section Cover
variable {A : Type} [DecidableEq A] (es : List A) (F : Finset A)

def Good (i : ℕ) : Prop := ∃ h : i < es.length, es[i] ∈ F

theorem sub_iff {z : ℕ × ℕ × ℕ} (hz : z.2.1 ≤ es.length) :
    (intervalEdges es z).toFinset ⊆ F ↔ ∀ i, z.1 ≤ i → i < z.2.1 → Good es F i := by
  constructor
  · intro h i h1 h2
    exact ⟨by omega, h (List.mem_toFinset.2 (edge_mem es z i h1 h2 (by omega)))⟩
  · intro h x hx
    obtain ⟨i, hi, h1, h2, rfl⟩ := edge_of_mem es z x (List.mem_toFinset.1 hx)
    obtain ⟨_, hg⟩ := h i h1 h2
    exact hg

theorem segInt_bounds {z : ℕ × ℕ × ℕ} (h : z ∈ segmentIntervals es) :
    z.1 < z.2.1 ∧ z.2.1 ≤ es.length := by
  rw [mem_segInt] at h
  have hl : 0 < es.length := List.length_pos_iff.2 h.1
  have := seg_bounds _ 0 es.length 0 rfl hl z h.2
  omega

theorem segInt_disj {x y : ℕ × ℕ × ℕ} (hx : x ∈ segmentIntervals es) (hy : y ∈ segmentIntervals es)
    (h1 : x.2.2 = y.2.2) (h2 : x.1 < y.2.1) (h3 : y.1 < x.2.1) : x = y := by
  rw [mem_segInt] at hx hy
  exact seg_disj _ 0 es.length 0 rfl (List.length_pos_iff.2 hx.1) x hx.2 y hy.2 h1 h2 h3

theorem segInt_depth {x : ℕ × ℕ × ℕ} (hx : x ∈ segmentIntervals es) :
    x.2.2 ≤ Nat.log 2 es.length + 1 := by
  rw [mem_segInt] at hx
  have hl : 0 < es.length := List.length_pos_iff.2 hx.1
  have := seg_depth _ 0 es.length 0 rfl hl x hx.2
  simp only [Nat.sub_zero] at this
  have h2 : 2 ^ x.2.2 ≤ es.length * 2 := by omega
  have := Nat.le_log_of_pow_le (by norm_num) h2
  rwa [Nat.log_mul_base (by norm_num) (by omega)] at this

def Zs (β : ℕ) (s : Bool) (d : ℕ) : Finset (ℕ × ℕ × ℕ) := by
  classical
  exact (segmentIntervals es).toFinset.filter (fun z => z.2.2 = d + 1 ∧
    ∃ p ∈ segmentIntervals es, p.2.2 = d ∧ p.1 ≤ β ∧ β < p.2.1 ∧ p.1 ≤ z.1 ∧ z.2.1 ≤ p.2.1 ∧
      (s = true → z.1 = p.1) ∧ (s = false → z.2.1 = p.2.1))

theorem Zs_card (β : ℕ) (s : Bool) (d : ℕ) : (Zs es β s d).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro z hz z' hz'
  simp only [Zs, Finset.mem_filter, List.mem_toFinset] at hz hz'
  obtain ⟨hzm, hzd, p, hp, hpd, hp1, hp2, hp3, hp4, hs1, hs2⟩ := hz
  obtain ⟨hzm', hzd', p', hp', hpd', hp1', hp2', hp3', hp4', hs1', hs2'⟩ := hz'
  have hpp : p = p' := segInt_disj es hp hp' (by omega) (by omega) (by omega)
  subst hpp
  have bz := segInt_bounds es hzm
  have bz' := segInt_bounds es hzm'
  cases s
  · have e1 := hs2 rfl; have e2 := hs2' rfl
    exact segInt_disj es hzm hzm' (by omega) (by omega) (by omega)
  · have e1 := hs1 rfl; have e2 := hs1' rfl
    exact segInt_disj es hzm hzm' (by omega) (by omega) (by omega)

def R0 : Finset (ℕ × ℕ × ℕ) := by
  classical
  exact (segmentIntervals es).toFinset.filter (fun z => z.2.2 = 0)

theorem R0_card : (R0 es).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro z hz z' hz'
  simp only [R0, Finset.mem_filter, List.mem_toFinset] at hz hz'
  have h1 := mem_segInt.1 hz.1
  have h2 := mem_segInt.1 hz'.1
  have hl : 0 < es.length := List.length_pos_iff.2 h1.1
  rw [seg_top _ 0 es.length 0 rfl hl z h1.2 hz.2, seg_top _ 0 es.length 0 rfl hl z' h2.2 hz'.2]

theorem cover_card
    (hconv : ∀ i j k, i ≤ j → j ≤ k → Good es F i → Good es F k → Good es F j) :
    (intervalCover es F).card ≤ 4 * Nat.log 2 es.length + 9 := by
  classical
  by_cases hne : ∃ i, Good es F i
  swap
  · have : intervalCover es F = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro z hz
      simp only [intervalCover, Finset.mem_filter, List.mem_toFinset] at hz
      have bz := segInt_bounds es hz.1
      exact hne ⟨z.1, ((sub_iff es F bz.2).1 hz.2.1) z.1 (le_refl _) bz.1⟩
    rw [this]; simp
  let Gs : Finset ℕ := (Finset.range es.length).filter (fun i => Good es F i)
  have hGs : Gs.Nonempty := by
    obtain ⟨i, hi⟩ := hne
    exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_range.2 hi.1, hi⟩⟩
  have memGs : ∀ i, i ∈ Gs ↔ Good es F i := by
    intro i
    simp only [Gs, Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
  set lo := Gs.min' hGs with hlo
  set hi := Gs.max' hGs + 1 with hhi
  have glo : Good es F lo := (memGs _).1 (Finset.min'_mem _ _)
  have ghi : Good es F (hi - 1) := by
    rw [hhi, Nat.add_sub_cancel]; exact (memGs _).1 (Finset.max'_mem _ _)
  have lo_le : ∀ i, Good es F i → lo ≤ i := fun i h => Finset.min'_le _ _ ((memGs _).2 h)
  have le_hi : ∀ i, Good es F i → i < hi := fun i h => by
    have := Finset.le_max' _ _ ((memGs _).2 h); omega
  let L := Nat.log 2 es.length
  have hsub : intervalCover es F ⊆ R0 es ∪ (Finset.range (L + 2)).biUnion (fun d =>
      Zs es (lo - 1) true d ∪ Zs es (lo - 1) false d ∪ Zs es hi true d ∪ Zs es hi false d) := by
    intro z hz
    have hz' := hz
    simp only [intervalCover, Finset.mem_filter, List.mem_toFinset] at hz'
    obtain ⟨hzm, hzF, hpar⟩ := hz'
    have bz := segInt_bounds es hzm
    have gz := (sub_iff es F bz.2).1 hzF
    rcases Nat.eq_zero_or_pos z.2.2 with h0 | h0
    · apply Finset.mem_union_left
      simp only [R0, Finset.mem_filter, List.mem_toFinset]; exact ⟨hzm, h0⟩
    apply Finset.mem_union_right
    have hzT := mem_segInt.1 hzm
    obtain ⟨p, hpT, hpd, hp1, hp2, hside⟩ :=
      seg_parent _ 0 es.length 0 rfl (List.length_pos_iff.2 hzT.1) z hzT.2 h0
    have hp : p ∈ segmentIntervals es := mem_segInt.2 ⟨hzT.1, hpT⟩
    have bp := segInt_bounds es hp
    have hnot := hpar p hp ⟨hpd.symm, hp1, hp2⟩
    rw [sub_iff es F bp.2] at hnot
    push Not at hnot
    obtain ⟨i, hi1, hi2, hig⟩ := hnot
    have hdp := segInt_depth es hp
    rw [Finset.mem_biUnion]
    refine ⟨p.2.2, Finset.mem_range.2 (by omega), ?_⟩
    have gz1 := gz z.1 (le_refl _) bz.1
    have gz2 := gz (z.2.1 - 1) (by omega) (by omega)
    have mkZ : ∀ β, p.1 ≤ β → β < p.2.1 →
        z ∈ Zs es β true p.2.2 ∪ Zs es β false p.2.2 := by
      intro β hb1 hb2
      rcases hside with hs | hs
      · apply Finset.mem_union_left
        simp only [Zs, Finset.mem_filter, List.mem_toFinset]
        exact ⟨hzm, hpd.symm, p, hp, rfl, hb1, hb2, hp1, hp2, fun _ => hs, fun h => by simp at h⟩
      · apply Finset.mem_union_right
        simp only [Zs, Finset.mem_filter, List.mem_toFinset]
        exact ⟨hzm, hpd.symm, p, hp, rfl, hb1, hb2, hp1, hp2, fun h => by simp at h, fun _ => hs⟩
    by_cases hiz : i < z.1
    · have hilo : i < lo := by
        by_contra hc
        exact hig (hconv lo i z.1 (by omega) (by omega) glo gz1)
      have := mkZ (lo - 1) (by omega) (by have := lo_le _ gz1; omega)
      rw [Finset.union_assoc, Finset.union_assoc]
      rcases Finset.mem_union.1 this with h | h
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ h)
    · have hiz2 : z.2.1 ≤ i := by
        by_contra hc
        exact hig (gz i (by omega) (by omega))
      have hihi : hi ≤ i := by
        by_contra hc
        exact hig (hconv (z.2.1 - 1) i (hi - 1) (by omega) (by omega) gz2 ghi)
      have := mkZ hi (by have := le_hi _ gz2; omega) (by omega)
      rcases Finset.mem_union.1 this with h | h
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
      · exact Finset.mem_union_right _ h
  calc (intervalCover es F).card
      ≤ (R0 es ∪ (Finset.range (L + 2)).biUnion (fun d =>
          Zs es (lo - 1) true d ∪ Zs es (lo - 1) false d ∪ Zs es hi true d ∪ Zs es hi false d)).card :=
        Finset.card_le_card hsub
    _ ≤ (R0 es).card + ((Finset.range (L + 2)).biUnion (fun d =>
          Zs es (lo - 1) true d ∪ Zs es (lo - 1) false d ∪ Zs es hi true d ∪ Zs es hi false d)).card :=
        Finset.card_union_le _ _
    _ ≤ 1 + ∑ d ∈ Finset.range (L + 2), 4 := by
        gcongr
        · exact R0_card es
        · refine (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun d _ => ?_)
          refine (Finset.card_union_le _ _).trans ?_
          refine (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
            (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _).trans ?_
          have := Zs_card es (lo - 1) true d
          have := Zs_card es (lo - 1) false d
          have := Zs_card es hi true d
          have := Zs_card es hi false d
          omega
    _ = 4 * L + 9 := by simp; ring

end Cover

end CS

namespace CS
open DirectedGlobalMincut.Sampling BasicPackArb.Main MenuPricing

section Main
variable {n m : ℕ} {G : Graph n m} {r : Fin n} {T : Finset (Fin m)}

theorem mem_positions {key : PieceKey n m} {z : ℕ × ℕ × ℕ} :
    (key, z) ∈ segmentPositions G r T ↔ z ∈ segmentIntervals (pieceEdges G r T key) := by
  unfold segmentPositions
  simp

theorem T_card (h : TF G r T) : T.card ≤ n := by
  calc T.card ≤ (Finset.univ : Finset (Fin n)).card := by
        apply Finset.card_le_card_of_injOn G.head
        · intro a _; simp
        · intro a ha b hb hab; exact in_unique h ha hb hab
    _ = n := by simp

theorem piece_len (h : TF G r T) (key : PieceKey n m) : (pieceEdges G r T key).length ≤ n := by
  rw [← List.toFinset_card_of_nodup (piece_nodup h key)]
  refine (Finset.card_le_card ?_).trans (T_card h)
  intro f hf; exact piece_sub key f (List.mem_toFinset.1 hf)

theorem sum_len (h : TF G r T) : ∑ key, (pieceEdges G r T key).length ≤ n := by
  classical
  have e : ∑ key, (pieceEdges G r T key).length =
      (Finset.univ.biUnion (fun key => (pieceEdges G r T key).toFinset)).card := by
    rw [Finset.card_biUnion]
    · apply Finset.sum_congr rfl; intro key _
      rw [List.toFinset_card_of_nodup (piece_nodup h key)]
    · intro k1 _ k2 _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro f h1 h2
      exact hne (piece_unique h f k1 k2 (List.mem_toFinset.1 h1) (List.mem_toFinset.1 h2))
  rw [e]
  refine (Finset.card_le_card ?_).trans (T_card h)
  intro f hf
  obtain ⟨key, _, hk⟩ := Finset.mem_biUnion.1 hf
  exact piece_sub key f (List.mem_toFinset.1 hk)

theorem positions_card (h : TF G r T) : (segmentPositions G r T).card ≤ 2 * n := by
  classical
  unfold segmentPositions
  refine (Finset.card_biUnion_le).trans ?_
  calc ∑ key, (((segmentIntervals (pieceEdges G r T key)).map (key, ·)).toFinset).card
      ≤ ∑ key, 2 * (pieceEdges G r T key).length := by
        apply Finset.sum_le_sum; intro key _
        refine (List.toFinset_card_le _).trans ?_
        rw [List.length_map]; exact segInt_length _
    _ = 2 * ∑ key, (pieceEdges G r T key).length := by rw [Finset.mul_sum]
    _ ≤ 2 * n := Nat.mul_le_mul_left _ (sum_len h)

theorem node_card (h : TF G r T) : Fintype.card (CompressedNode G r T) ≤ 3 * n + m := by
  classical
  simp only [CompressedNode, SegmentNode, Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
  have h1 : Fintype.card {v : Fin n // v ≠ r} ≤ n := by
    simpa using Fintype.card_subtype_le (fun v : Fin n => v ≠ r)
  have h2 := positions_card h
  omega

noncomputable def keysOf (x : Fin n) : Finset (PieceKey n m) := by
  classical
  exact {Sum.inl r} ∪ (lights (G := G) (T := T) x).image Sum.inr ∪
    (lights (G := G) (T := T) x).image (fun l => Sum.inl (G.head l))

theorem keysOf_card (h : TF G r T) (x : Fin n) :
    (keysOf (G := G) (r := r) (T := T) x).card ≤ 2 * Nat.log 2 n + 1 := by
  classical
  unfold keysOf
  refine (Finset.card_union_le _ _).trans ?_
  have h1 := Finset.card_union_le ({Sum.inl r} : Finset (PieceKey n m))
    ((lights (G := G) (T := T) x).image Sum.inr)
  have h2 := Finset.card_image_le (s := lights (G := G) (T := T) x) (f := (Sum.inr : Fin m → PieceKey n m))
  have h3 := Finset.card_image_le (s := lights (G := G) (T := T) x)
    (f := (fun l => (Sum.inl (G.head l) : PieceKey n m)))
  have h4 := lights_log h x
  simp only [Finset.card_singleton] at h1
  omega

theorem mem_keysOf (h : TF G r T) (x : Fin n) (key : PieceKey n m) (f : Fin m)
    (hf : f ∈ pieceEdges G r T key) (hfa : f ∈ anc (G := G) (T := T) x) :
    key ∈ keysOf (G := G) (r := r) (T := T) x := by
  classical
  unfold keysOf
  rcases key_meets h x key f hf hfa with rfl | ⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩
  · simp
  · simp only [Finset.mem_union, Finset.mem_image]; exact Or.inl (Or.inr ⟨l, hl, rfl⟩)
  · simp only [Finset.mem_union, Finset.mem_image]; exact Or.inr ⟨l, hl, rfl⟩

theorem piece_conv (h : TF G r T) (e : Fin m) (key : PieceKey n m) :
    ∀ i j k, i ≤ j → j ≤ k → Good (pieceEdges G r T key) (pathEdges G T e) i →
      Good (pieceEdges G r T key) (pathEdges G T e) k → Good (pieceEdges G r T key) (pathEdges G T e) j := by
  intro i j k hij hjk ⟨hi, gi⟩ ⟨hk, gk⟩
  have hj : j < (pieceEdges G r T key).length := by omega
  refine ⟨hj, ?_⟩
  rw [path_iff h] at gi gk ⊢
  refine ⟨piece_sub key _ (List.getElem_mem hj), ?_⟩
  have down : ∀ a b (ha : a < (pieceEdges G r T key).length) (hb : b < (pieceEdges G r T key).length),
      a ≤ b → ∀ y, Relation.ReflTransGen (st G T) (G.head (pieceEdges G r T key)[b]) y →
        Relation.ReflTransGen (st G T) (G.head (pieceEdges G r T key)[a]) y :=
    fun a b ha hb hab y hy => (piece_order h key a b ha hb hab).trans hy
  intro hiff
  by_cases hP : Relation.ReflTransGen (st G T) (G.head (pieceEdges G r T key)[k]) (G.tail e)
  · have pj := down j k hj hk hjk _ hP
    have qj := hiff.1 pj
    exact gi.2 ⟨fun _ => down i j hi hj hij _ qj, fun _ => down i j hi hj hij _ pj⟩
  · have qk : Relation.ReflTransGen (st G T) (G.head (pieceEdges G r T key)[k]) (G.head e) := by
      by_contra hq; exact gk.2 ⟨fun hp => absurd hp hP, fun hq' => absurd hq' hq⟩
    have qj := down j k hj hk hjk _ qk
    have pj := hiff.2 qj
    exact gi.2 ⟨fun _ => down i j hi hj hij _ qj, fun _ => down i j hi hj hij _ pj⟩

theorem cover_piece (h : TF G r T) (e : Fin m) (key : PieceKey n m) :
    (intervalCover (pieceEdges G r T key) (pathEdges G T e)).card ≤ 4 * Nat.log 2 n + 9 := by
  have := cover_card (pieceEdges G r T key) (pathEdges G T e) (piece_conv h e key)
  have hl := Nat.log_mono_right (b := 2) (piece_len h key)
  omega

theorem cover_empty (h : TF G r T) (e : Fin m) (key : PieceKey n m)
    (hk : key ∉ keysOf (G := G) (r := r) (T := T) (G.tail e) ∪ keysOf (G := G) (r := r) (T := T) (G.head e)) :
    intervalCover (pieceEdges G r T key) (pathEdges G T e) = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro z hz
  simp only [intervalCover, Finset.mem_filter, List.mem_toFinset] at hz
  have bz := segInt_bounds _ hz.1
  obtain ⟨hi, gi⟩ := ((sub_iff _ _ bz.2).1 hz.2.1) z.1 (le_refl _) bz.1
  have hmem := List.getElem_mem hi
  have gi' := gi
  rw [path_iff h] at gi'
  apply hk
  rw [Finset.mem_union]
  by_cases hu : Relation.ReflTransGen (st G T) (G.head (pieceEdges G r T key)[z.1]) (G.tail e)
  · exact Or.inl (mem_keysOf h _ key _ hmem (mem_anc.2 ⟨gi'.1, hu⟩))
  · have hv : Relation.ReflTransGen (st G T) (G.head (pieceEdges G r T key)[z.1]) (G.head e) := by
      by_contra hc; exact gi'.2 ⟨fun a => absurd a hu, fun a => absurd a hc⟩
    exact Or.inr (mem_keysOf h _ key _ hmem (mem_anc.2 ⟨gi'.1, hv⟩))

theorem covers_sum (h : TF G r T) (e : Fin m) :
    ∑ key, (intervalCover (pieceEdges G r T key) (pathEdges G T e)).card ≤
      (4 * Nat.log 2 n + 2) * (4 * Nat.log 2 n + 9) := by
  classical
  have hK : (keysOf (G := G) (r := r) (T := T) (G.tail e) ∪ keysOf (G := G) (r := r) (T := T) (G.head e)).card
      ≤ 4 * Nat.log 2 n + 2 := by
    have := Finset.card_union_le (keysOf (G := G) (r := r) (T := T) (G.tail e))
      (keysOf (G := G) (r := r) (T := T) (G.head e))
    have := keysOf_card h (G.tail e); have := keysOf_card h (G.head e)
    omega
  set K := keysOf (G := G) (r := r) (T := T) (G.tail e) ∪ keysOf (G := G) (r := r) (T := T) (G.head e)
  rw [← Finset.sum_subset (Finset.subset_univ K)]
  · calc ∑ key ∈ K, (intervalCover (pieceEdges G r T key) (pathEdges G T e)).card
        ≤ ∑ key ∈ K, (4 * Nat.log 2 n + 9) := Finset.sum_le_sum (fun key _ => cover_piece h e key)
      _ = K.card * (4 * Nat.log 2 n + 9) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ hK
  · intro key _ hk
    rw [cover_empty h e key hk]; rfl

theorem y_out (h : TF G r T) (e : Fin m) :
    (Finset.univ.filter (fun p : SegmentNode G r T =>
      p.val.2 ∈ intervalCover (pieceEdges G r T p.val.1) (pathEdges G T e))).card ≤
      (4 * Nat.log 2 n + 2) * (4 * Nat.log 2 n + 9) := by
  classical
  refine le_trans ?_ (covers_sum h e)
  calc (Finset.univ.filter (fun p : SegmentNode G r T =>
        p.val.2 ∈ intervalCover (pieceEdges G r T p.val.1) (pathEdges G T e))).card
      = ((Finset.univ.filter (fun p : SegmentNode G r T =>
        p.val.2 ∈ intervalCover (pieceEdges G r T p.val.1) (pathEdges G T e))).image Subtype.val).card :=
        (Finset.card_image_of_injective _ Subtype.val_injective).symm
    _ ≤ (Finset.univ.biUnion (fun key =>
          (intervalCover (pieceEdges G r T key) (pathEdges G T e)).image (key, ·))).card := by
        apply Finset.card_le_card
        intro x hx
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
        rw [Finset.mem_filter] at hp
        rw [Finset.mem_biUnion]
        exact ⟨p.val.1, Finset.mem_univ _, Finset.mem_image.2 ⟨p.val.2, hp.2, rfl⟩⟩
    _ ≤ ∑ key, ((intervalCover (pieceEdges G r T key) (pathEdges G T e)).image (key, ·)).card :=
        Finset.card_biUnion_le
    _ ≤ _ := Finset.sum_le_sum (fun key _ => Finset.card_image_le)

open Classical in
theorem parent_unique (q : SegmentNode G r T) :
    (Finset.univ.filter (fun p : SegmentNode G r T =>
      p.val.1 = q.val.1 ∧ intervalChild p.val.2 q.val.2)).card ≤ 1 := by
  classical
  rw [Finset.card_le_one]
  intro p hp p' hp'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hp'
  obtain ⟨hk, hd, h1, h2⟩ := hp
  obtain ⟨hk', hd', h1', h2'⟩ := hp'
  have mp := mem_positions.1 (show (p.val.1, p.val.2) ∈ segmentPositions G r T from p.2)
  have mp' := mem_positions.1 (show (p'.val.1, p'.val.2) ∈ segmentPositions G r T from p'.2)
  have mq := mem_positions.1 (show (q.val.1, q.val.2) ∈ segmentPositions G r T from q.2)
  rw [hk] at mp; rw [hk'] at mp'
  have bq := segInt_bounds _ mq
  have bp := segInt_bounds _ mp
  have bp' := segInt_bounds _ mp'
  have := segInt_disj _ mp mp' (by omega) (by omega) (by omega)
  apply Subtype.ext
  rw [Prod.ext_iff]
  exact ⟨hk.trans hk'.symm, this⟩

open Classical in
theorem arcs_eq (q : Fin m → ℝ) : (compressedNetwork G r T q).graph.arcs =
    Finset.univ.filter (fun a : CompressedNode G r T × CompressedNode G r T => compressedAdj G r T a.1 a.2) := by
  unfold compressedNetwork; congr

theorem iteF {α : Type} (i : Decidable False) (a b : α) : @ite α False i a b = b := by
  cases i with
  | isFalse _ => rfl
  | isTrue h => exact h.elim

theorem sum_ite_le {α : Type} [Fintype α] (A B : α → Prop) {iA : DecidablePred A} [DecidablePred B]
    (h : ∀ x, A x → B x) : (∑ x, @ite ℕ (A x) (iA x) 1 0) ≤ (Finset.univ.filter B).card := by
  rw [Finset.card_filter]
  apply Finset.sum_le_sum
  intro x _
  by_cases ha : A x
  · rw [if_pos ha, if_pos (h x ha)]
  · rw [if_neg ha]; exact Nat.zero_le _

theorem zsum {α : Type} [Fintype α] (A : α → Prop) {iA : DecidablePred A} (h : ∀ x, ¬ A x) :
    (∑ x, @ite ℕ (A x) (iA x) 1 0) = 0 :=
  Finset.sum_eq_zero (fun x _ => if_neg (h x))

theorem arc_card (hT : IsTree G r T) (q : Fin m → ℝ) :
    (compressedNetwork G r T q).graph.arcs.card ≤ 128 * (m + n) * (Nat.log 2 n + 1) ^ 2 := by
  classical
  have h := tf_of hT
  rw [arcs_eq, Finset.card_filter, Fintype.sum_prod_type]
  simp only [Fintype.sum_sum_type]
  have z1 : ∀ (a : {v : Fin n // v ≠ r}) b, ¬ compressedAdj G r T (.inl a) (.inl b) := fun a b hx => False.elim hx
  have z2 : ∀ (a : {v : Fin n // v ≠ r}) (b : SegmentNode G r T), ¬ compressedAdj G r T (.inl a) (.inr (.inr b)) :=
    fun a b hx => False.elim hx
  have z3 : ∀ (a : Fin m) (b : {v : Fin n // v ≠ r}), ¬ compressedAdj G r T (.inr (.inl a)) (.inl b) :=
    fun a b hx => False.elim hx
  have z4 : ∀ (a : Fin m) (b : Fin m), ¬ compressedAdj G r T (.inr (.inl a)) (.inr (.inl b)) :=
    fun a b hx => False.elim hx
  have z5 : ∀ (a : SegmentNode G r T) (b : {v : Fin n // v ≠ r}), ¬ compressedAdj G r T (.inr (.inr a)) (.inl b) :=
    fun a b hx => False.elim hx
  have z6 : ∀ (a : SegmentNode G r T) (b : Fin m), ¬ compressedAdj G r T (.inr (.inr a)) (.inr (.inl b)) :=
    fun a b hx => False.elim hx
  simp only [zsum _ (z1 _), zsum _ (z2 _), zsum _ (z3 _), zsum _ (z4 _), zsum _ (z5 _), zsum _ (z6 _),
    Finset.sum_const_zero, zero_add, add_zero]
  have T1 : (∑ v : {v : Fin n // v ≠ r}, ∑ e : Fin m,
      (if compressedAdj G r T (.inl v) (.inr (.inl e)) then 1 else 0 : ℕ)) ≤ m := by
    rw [Finset.sum_comm]
    calc _ ≤ ∑ e : Fin m, 1 := by
          apply Finset.sum_le_sum; intro e _
          refine (sum_ite_le _ (fun v : {v : Fin n // v ≠ r} => G.head e = v.val) (fun v hv => hv.2)).trans ?_
          rw [Finset.card_le_one]
          intro a ha b hb
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          exact Subtype.ext (ha.symm.trans hb)
      _ = m := by simp
  have T2 : (∑ e : Fin m, ∑ p : SegmentNode G r T,
      (if compressedAdj G r T (.inr (.inl e)) (.inr (.inr p)) then 1 else 0 : ℕ))
      ≤ m * ((4 * Nat.log 2 n + 2) * (4 * Nat.log 2 n + 9)) := by
    calc _ ≤ ∑ e : Fin m, ((4 * Nat.log 2 n + 2) * (4 * Nat.log 2 n + 9)) := by
          apply Finset.sum_le_sum; intro e _
          refine (sum_ite_le _ (fun p : SegmentNode G r T =>
            p.val.2 ∈ intervalCover (pieceEdges G r T p.val.1) (pathEdges G T e)) (fun p hp => hp.2)).trans ?_
          convert y_out h e using 2
      _ = _ := by simp
  have T3 : (∑ p : SegmentNode G r T, ∑ q : SegmentNode G r T,
      (if compressedAdj G r T (.inr (.inr p)) (.inr (.inr q)) then 1 else 0 : ℕ)) ≤ 2 * n := by
    rw [Finset.sum_comm]
    calc _ ≤ ∑ q : SegmentNode G r T, 1 := by
          apply Finset.sum_le_sum; intro q _
          refine (sum_ite_le _ (fun p : SegmentNode G r T =>
            p.val.1 = q.val.1 ∧ intervalChild p.val.2 q.val.2) (fun p hp => hp)).trans ?_
          convert parent_unique q using 2
      _ = (segmentPositions G r T).card := by simp
      _ ≤ 2 * n := positions_card h
  have hB : (4 * Nat.log 2 n + 2) * (4 * Nat.log 2 n + 9) ≤ 44 * (Nat.log 2 n + 1) ^ 2 := by
    nlinarith [Nat.zero_le (Nat.log 2 n)]
  have hL : 1 ≤ (Nat.log 2 n + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  calc _ ≤ m + (m * ((4 * Nat.log 2 n + 2) * (4 * Nat.log 2 n + 9)) + 2 * n) :=
        add_le_add T1 (add_le_add T2 T3)
    _ ≤ 128 * (m + n) * (Nat.log 2 n + 1) ^ 2 := by
        have := Nat.mul_le_mul_left m hB
        nlinarith

theorem compressed_size_main (hT : IsTree G r T) (q : Fin m → ℝ) :
    Fintype.card (CompressedNode G r T) ≤ 3 * n + m ∧
    (compressedNetwork G r T q).graph.arcs.card ≤ 128 * (m + n) * (Nat.log 2 n + 1) ^ 2 :=
  ⟨node_card (tf_of hT), arc_card hT q⟩

end Main

end CS

open DirectedGlobalMincut.Sampling in
theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m))
    (hT : IsTree G r T) (q : Fin m → ℝ) :
    Fintype.card (CompressedNode G r T) ≤ 3 * n + m ∧
    (compressedNetwork G r T q).graph.arcs.card ≤ 128 * (m + n) * (Nat.log 2 n + 1) ^ 2 :=
  CS.compressed_size_main hT q

