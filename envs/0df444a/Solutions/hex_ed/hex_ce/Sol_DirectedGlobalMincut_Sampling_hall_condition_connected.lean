-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.hall_condition_connected
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:03:44.026002+00:00
-- url     : https://prove2.me/submissions/2c01bfd4-6006-48e1-a98f-4a862d517c8e

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts

open Classical
open DirectedGlobalMincut.Sampling BasicPackArb.Main

namespace HU

variable {n m : ℕ}

def Rel (G : Graph n m) (T : Finset (Fin m)) (x y : Fin n) : Prop :=
  ∃ a ∈ T, G.tail a = x ∧ G.head a = y

structure TP (G : Graph n m) (r : Fin n) (T : Finset (Fin m)) : Prop where
  sub : T ⊆ G.arcs
  noroot : ∀ a ∈ T, G.head a ≠ r
  uniq : ∀ v, v ≠ r → ∃! a, a ∈ T ∧ G.head a = v
  reach : ∀ v, Relation.ReflTransGen (Rel G T) r v

lemma tp_of {G : Graph n m} {r : Fin n} {T : Finset (Fin m)} (h : IsTree G r T) : TP G r T := by
  obtain ⟨A, hv, hr, ha⟩ := h
  subst hr ha
  refine ⟨A.arcs_subset, A.root_inDeg, fun v hv' => A.inDeg_one v (by simp [hv]) hv', fun v => ?_⟩
  exact A.reach v (by simp [hv])

variable {G : Graph n m} {r : Fin n} {T : Finset (Fin m)}

lemma TP.eq_of_head (h : TP G r T) {a b : Fin m} (ha : a ∈ T) (hb : b ∈ T)
    (hab : G.head a = G.head b) : a = b := by
  obtain ⟨c, _, hc⟩ := h.uniq (G.head a) (h.noroot a ha)
  exact (hc a ⟨ha, rfl⟩).trans (hc b ⟨hb, hab.symm⟩).symm

lemma TP.not_cyc (h : TP G r T) (x : Fin n) : ¬ Relation.TransGen (Rel G T) x x := by
  have key : ∀ x, Relation.TransGen (Rel G T) x x →
      x ≠ r ∧ ∃ a ∈ T, G.head a = x ∧ Relation.TransGen (Rel G T) (G.tail a) (G.tail a) := by
    intro x hx
    obtain ⟨y, hxy, a, ha, hay, hax⟩ := Relation.TransGen.tail'_iff.1 hx
    refine ⟨fun hxr => h.noroot a ha (hax.trans hxr), a, ha, hax, ?_⟩
    rw [hay]
    exact Relation.TransGen.head' ⟨a, ha, hay, hax⟩ hxy
  have : ∀ u, Relation.ReflTransGen (Rel G T) r u → ¬ Relation.TransGen (Rel G T) u u := by
    intro u hu
    induction hu with
    | refl => intro hc; exact (key r hc).1 rfl
    | @tail s t _ hst ih =>
      obtain ⟨a, ha, has, hat⟩ := hst
      intro hc
      obtain ⟨_, b, hb, hbt, hcb⟩ := key t hc
      have : a = b := h.eq_of_head ha hb (hat.trans hbt.symm)
      subst this
      rw [has] at hcb
      exact ih hcb
  exact this x (h.reach x)

lemma TP.antisymm (h : TP G r T) {x y : Fin n} (hxy : Relation.ReflTransGen (Rel G T) x y)
    (hyx : Relation.ReflTransGen (Rel G T) y x) : x = y := by
  by_contra hne
  rcases Relation.ReflTransGen.cases_head hxy with h1 | ⟨c, hxc, hcy⟩
  · exact hne h1
  · exact h.not_cyc x (Relation.TransGen.head' hxc (hcy.trans hyx))

def Sub (G : Graph n m) (T : Finset (Fin m)) (c u : Fin n) : Prop :=
  Relation.ReflTransGen (Rel G T) c u

lemma TP.not_sub_root (h : TP G r T) {c : Fin n} (hc : c ≠ r) : ¬ Sub G T c r := by
  intro hs
  rcases Relation.ReflTransGen.cases_tail hs with h1 | ⟨z, _, a, ha, _, har⟩
  · exact hc h1.symm
  · exact h.noroot a ha har

lemma TP.sub_step_iff (h : TP G r T) {f e : Fin m} (hf : f ∈ T) (he : e ∈ T) (hne : e ≠ f) :
    Sub G T (G.head f) (G.tail e) ↔ Sub G T (G.head f) (G.head e) := by
  constructor
  · intro hs; exact hs.tail ⟨e, he, rfl, rfl⟩
  · intro hs
    rcases Relation.ReflTransGen.cases_tail hs with h1 | ⟨z, hz, a, ha, haz, hae⟩
    · exact absurd (h.eq_of_head he hf h1) hne
    · have : a = e := h.eq_of_head ha he hae
      subst this
      rw [haz]; exact hz

lemma TP.ureach_sub (h : TP G r T) {f : Fin m} (hf : f ∈ T) {u v : Fin n}
    (huv : UndirectedReach G (T.erase f) u v) :
    (Sub G T (G.head f) u ↔ Sub G T (G.head f) v) := by
  induction huv with
  | refl => exact Iff.rfl
  | @tail s t _ hst ih =>
    obtain ⟨e, he, hst⟩ := hst
    have hne : e ≠ f := Finset.ne_of_mem_erase he
    have heT : e ∈ T := Finset.mem_of_mem_erase he
    have := h.sub_step_iff hf heT hne
    rcases hst with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [ih, ← h1, ← h2]; exact this
    · rw [ih, ← h1, ← h2]; exact this.symm

lemma TP.mem_path (h : TP G r T) {f e : Fin m} (hf : f ∈ T)
    (hsep : ¬ (Sub G T (G.head f) (G.tail e) ↔ Sub G T (G.head f) (G.head e))) :
    f ∈ pathEdges G T e := by
  classical
  unfold pathEdges
  rw [Finset.mem_filter]
  exact ⟨hf, fun hr => hsep (h.ureach_sub hf hr)⟩

lemma TP.card (h : TP G r T) : T.card = (Finset.univ.erase r).card := by
  apply Finset.card_bij (fun a _ => G.head a)
  · intro a ha; simp [h.noroot a ha]
  · intro a ha b hb hab; exact h.eq_of_head ha hb hab
  · intro v hv
    obtain ⟨a, ⟨ha, hav⟩, _⟩ := h.uniq v (Finset.ne_of_mem_erase hv)
    exact ⟨a, ha, hav⟩



lemma ureach_mono {A B : Finset (Fin m)} (hAB : A ⊆ B) {u v : Fin n}
    (h : UndirectedReach G A u v) : UndirectedReach G B u v := by
  unfold UndirectedReach at *
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih =>
    obtain ⟨e, he, h⟩ := hst
    exact ih.tail ⟨e, hAB he, h⟩

lemma ureach_symm {A : Finset (Fin m)} {u v : Fin n}
    (h : UndirectedReach G A u v) : UndirectedReach G A v u := by
  unfold UndirectedReach at *
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih =>
    obtain ⟨e, he, h⟩ := hst
    exact Relation.ReflTransGen.head ⟨e, he, h.symm⟩ ih

lemma ureach_trans {A : Finset (Fin m)} {u v w : Fin n}
    (h1 : UndirectedReach G A u v) (h2 : UndirectedReach G A v w) : UndirectedReach G A u w :=
  Relation.ReflTransGen.trans h1 h2


def IsTop (G : Graph n m) (r : Fin n) (T F : Finset (Fin m)) (z x : Fin n) : Prop :=
  (z = r ∨ ∃ f ∈ F, f ∈ T ∧ G.head f = z) ∧ Sub G T z x ∧
    ∀ f ∈ F, f ∈ T → Sub G T (G.head f) x → Sub G T (G.head f) z

lemma TP.top_unique (h : TP G r T) {F : Finset (Fin m)} {x z1 z2 : Fin n}
    (h1 : IsTop G r T F z1 x) (h2 : IsTop G r T F z2 x) : z1 = z2 := by
  have a : ∀ {z1 z2}, IsTop G r T F z1 x → IsTop G r T F z2 x → Sub G T z1 z2 := by
    intro z1 z2 h1 h2
    rcases h1.1 with rfl | ⟨f, hf, hfT, rfl⟩
    · exact h.reach z2
    · exact h2.2.2 f hf hfT h1.2.1
  exact h.antisymm (a h1 h2) (a h2 h1)

lemma TP.top_step (h : TP G r T) {F : Finset (Fin m)} {z s t : Fin n} {a : Fin m}
    (ha : a ∈ T) (haF : a ∉ F) (has : G.tail a = s) (hat : G.head a = t)
    (hz : IsTop G r T F z s) : IsTop G r T F z t := by
  refine ⟨hz.1, hz.2.1.tail ⟨a, ha, has, hat⟩, ?_⟩
  intro f hf hfT hs
  rcases Relation.ReflTransGen.cases_tail hs with h1 | ⟨w, hw, b, hb, hbw, hbt⟩
  · have : f = a := h.eq_of_head hfT ha (h1.symm.trans hat.symm)
    subst this; exact absurd hf haF
  · have : b = a := h.eq_of_head hb ha (hbt.trans hat.symm)
    subst this
    rw [has] at hbw
    rw [← hbw] at hw
    exact hz.2.2 f hf hfT hw

lemma TP.top_exists (h : TP G r T) (F : Finset (Fin m)) (x : Fin n) :
    ∃ z, IsTop G r T F z x ∧ UndirectedReach G (T \ F) x z := by
  classical
  have hx := h.reach x
  induction hx with
  | refl =>
    exact ⟨r, ⟨Or.inl rfl, Relation.ReflTransGen.refl, fun f _ _ hs => hs⟩,
      Relation.ReflTransGen.refl⟩
  | @tail s t _ hst ih =>
    obtain ⟨z, hz, hreach⟩ := ih
    obtain ⟨a, ha, has, hat⟩ := hst
    by_cases haF : a ∈ F
    · exact ⟨t, ⟨Or.inr ⟨a, haF, ha, hat⟩, Relation.ReflTransGen.refl, fun f _ _ hs => hs⟩,
        Relation.ReflTransGen.refl⟩
    · refine ⟨z, h.top_step ha haF has hat hz, ?_⟩
      have : UndirectedReach G (T \ F) t s :=
        Relation.ReflTransGen.single ⟨a, Finset.mem_sdiff.2 ⟨ha, haF⟩, Or.inr ⟨has, hat⟩⟩
      exact ureach_trans this hreach

lemma TP.self_top (h : TP G r T) {F : Finset (Fin m)} {z : Fin n}
    (hz : z = r ∨ ∃ f ∈ F, f ∈ T ∧ G.head f = z) : IsTop G r T F z z :=
  ⟨hz, Relation.ReflTransGen.refl, fun _ _ _ hs => hs⟩

lemma TP.top_of_reach (h : TP G r T) {F : Finset (Fin m)} {u v z : Fin n}
    (huv : UndirectedReach G (T \ F) u v) (hz : IsTop G r T F z u) : IsTop G r T F z v := by
  induction huv with
  | refl => exact hz
  | @tail s t _ hst ih =>
    obtain ⟨e, he, hst⟩ := hst
    rw [Finset.mem_sdiff] at he
    rcases hst with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h.top_step he.1 he.2 h1 h2 ih
    · obtain ⟨z', hz', _⟩ := h.top_exists F t
      have := h.top_step he.1 he.2 h1 h2 hz'
      rw [h.top_unique ih this]; exact hz'

theorem comp_count (hT : IsTree G r T) (F : Finset (Fin m)) (hF : F ⊆ T) :
    (Finset.univ.image (fun v => Finset.univ.filter (fun u => UndirectedReach G (T \ F) v u))).card
      = F.card + 1 := by
  classical
  have h := tp_of hT
  choose top htop hreach using h.top_exists F
  let C : Fin n → Finset (Fin n) := fun v => Finset.univ.filter (fun u => UndirectedReach G (T \ F) v u)
  have key : ∀ v w, C v = C w ↔ top v = top w := by
    intro v w
    constructor
    · intro hc
      have : w ∈ C v := by rw [hc]; simp [C]; exact Relation.ReflTransGen.refl
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact h.top_unique (h.top_of_reach this (htop v)) (htop w)
    · intro ht
      have hvw : UndirectedReach G (T \ F) v w :=
        ureach_trans (hreach v) (by rw [ht]; exact ureach_symm (hreach w))
      ext u
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hu => ureach_trans (ureach_symm hvw) hu, fun hu => ureach_trans hvw hu⟩
  let Z : Finset (Fin n) := insert r (F.image G.head)
  have himg : Finset.univ.image C = Z.image C := by
    ext c
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨v, rfl⟩
      refine ⟨top v, ?_, ?_⟩
      · rcases (htop v).1 with h1 | ⟨f, hf, _, h2⟩
        · rw [h1]; exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨f, hf, h2⟩)
      · rw [key]
        exact h.top_unique (htop (top v)) (h.self_top (htop v).1)
    · rintro ⟨z, _, rfl⟩; exact ⟨z, rfl⟩
  have hZ : ∀ z ∈ Z, z = r ∨ ∃ f ∈ F, f ∈ T ∧ G.head f = z := by
    intro z hz
    rcases Finset.mem_insert.1 hz with h1 | h1
    · exact Or.inl h1
    · obtain ⟨f, hf, h2⟩ := Finset.mem_image.1 h1
      exact Or.inr ⟨f, hf, hF hf, h2⟩
  rw [himg, Finset.card_image_of_injOn]
  · rw [Finset.card_insert_of_notMem, Finset.card_image_of_injOn]
    · intro a ha b hb hab
      exact h.eq_of_head (hF ha) (hF hb) hab
    · intro hr
      obtain ⟨f, hf, h2⟩ := Finset.mem_image.1 hr
      exact h.noroot f (hF hf) h2
  · intro z1 hz1 z2 hz2 hc
    have := (key z1 z2).1 hc
    have e1 := h.top_unique (htop z1) (h.self_top (hZ z1 hz1))
    have e2 := h.top_unique (htop z2) (h.self_top (hZ z2 hz2))
    rw [← e1, ← e2, this]

/-- Every vertex is joined in `T \ F` to its lowest ancestor that is the root or the head of an
arc of `F ∩ T`. -/
lemma TP.top (h : TP G r T) (F : Finset (Fin m)) (x : Fin n) :
    ∃ z, (z = r ∨ ∃ f ∈ F, f ∈ T ∧ G.head f = z) ∧ Sub G T z x ∧
      UndirectedReach G (T \ F) x z ∧
      ∀ f ∈ F, f ∈ T → Sub G T (G.head f) x → Sub G T (G.head f) z := by
  classical
  have hx := h.reach x
  induction hx with
  | refl =>
    refine ⟨r, Or.inl rfl, Relation.ReflTransGen.refl, Relation.ReflTransGen.refl, ?_⟩
    intro f _ _ hs; exact hs
  | @tail s t _ hst ih =>
    obtain ⟨z, hz, hzs, hreach, hlow⟩ := ih
    obtain ⟨a, ha, has, hat⟩ := hst
    by_cases haF : a ∈ F
    · refine ⟨t, Or.inr ⟨a, haF, ha, hat⟩, Relation.ReflTransGen.refl,
        Relation.ReflTransGen.refl, ?_⟩
      intro f _ _ hs; exact hs
    · refine ⟨z, hz, hzs.tail ⟨a, ha, has, hat⟩, ?_, ?_⟩
      · have : UndirectedReach G (T \ F) t s :=
          Relation.ReflTransGen.single ⟨a, Finset.mem_sdiff.2 ⟨ha, haF⟩, Or.inr ⟨has, hat⟩⟩
        exact ureach_trans this hreach
      · intro f hf hfT hs
        rcases Relation.ReflTransGen.cases_tail hs with h1 | ⟨w, hw, b, hb, hbw, hbt⟩
        · have : f = a := h.eq_of_head hfT ha (h1.symm.trans hat.symm)
          subst this; exact absurd hf haF
        · have : b = a := h.eq_of_head hb ha (hbt.trans hat.symm)
          subst this
          rw [has] at hbw
          rw [← hbw] at hw
          exact hlow f hf hfT hw

lemma TP.sub_of_top (h : TP G r T) (F : Finset (Fin m)) {u v z z' : Fin n}
    (hsep : ∀ f ∈ F, f ∈ T → (Sub G T (G.head f) u ↔ Sub G T (G.head f) v))
    (hz : z = r ∨ ∃ f ∈ F, f ∈ T ∧ G.head f = z) (hzu : Sub G T z u)
    (hlow : ∀ f ∈ F, f ∈ T → Sub G T (G.head f) v → Sub G T (G.head f) z') :
    Sub G T z z' := by
  rcases hz with rfl | ⟨f, hf, hfT, rfl⟩
  · exact h.reach z'
  · exact hlow f hf hfT ((hsep f hf hfT).1 hzu)

lemma TP.connect (h : TP G r T) (F : Finset (Fin m)) {u v : Fin n}
    (hsep : ∀ f ∈ F, f ∈ T → (Sub G T (G.head f) u ↔ Sub G T (G.head f) v)) :
    UndirectedReach G (T \ F) u v := by
  obtain ⟨z, hz, hzu, hru, hlu⟩ := h.top F u
  obtain ⟨z', hz', hzv, hrv, hlv⟩ := h.top F v
  have h1 := h.sub_of_top F hsep hz hzu hlv
  have hsep' : ∀ f ∈ F, f ∈ T → (Sub G T (G.head f) v ↔ Sub G T (G.head f) u) :=
    fun f hf hfT => (hsep f hf hfT).symm
  have h2 := h.sub_of_top F hsep' hz' hzv hlu
  have : z = z' := h.antisymm h1 h2
  subst this
  exact ureach_trans hru (ureach_symm hrv)

theorem cut_neighbors (hT : IsTree G r T) (F : Finset (Fin m)) (e : Fin m) :
    (∃ f ∈ F, f ∈ pathEdges G T e) ↔ ¬ UndirectedReach G (T \ F) (G.tail e) (G.head e) := by
  classical
  have h := tp_of hT
  constructor
  · rintro ⟨f, hf, hfp⟩ hr
    unfold pathEdges at hfp
    rw [Finset.mem_filter] at hfp
    apply hfp.2
    refine ureach_mono ?_ hr
    intro a ha
    rw [Finset.mem_sdiff] at ha
    exact Finset.mem_erase.2 ⟨fun hfa => ha.2 (hfa ▸ hf), ha.1⟩
  · intro hn
    by_contra hall
    push Not at hall
    apply hn
    apply h.connect F
    intro f hf hfT
    have hnp := hall f hf
    unfold pathEdges at hnp
    rw [Finset.mem_filter] at hnp
    push Not at hnp
    exact h.ureach_sub hfT (hnp hfT)


theorem hall_connected (hT : IsTree G r T) (R : Finset (Fin m))
    (hR : ∀ u v, UndirectedReach G R u v) (F : Finset (Fin m)) (hF : F ⊆ T) :
    F.card ≤ (R.filter (fun e => ∃ f ∈ F, f ∈ pathEdges G T e)).card := by
  classical
  have h := tp_of hT
  let Z : Finset (Fin n) := insert r (F.image G.head)
  have hZ : ∀ z ∈ Z, z = r ∨ ∃ f ∈ F, f ∈ T ∧ G.head f = z := by
    intro z hz
    rcases Finset.mem_insert.1 hz with h1 | h1
    · exact Or.inl h1
    · obtain ⟨f, hf, h2⟩ := Finset.mem_image.1 h1
      exact Or.inr ⟨f, hf, hF hf, h2⟩
  have hZcard : Z.card = F.card + 1 := by
    rw [Finset.card_insert_of_notMem, Finset.card_image_of_injOn]
    · intro a ha b hb hab
      exact h.eq_of_head (hF ha) (hF hb) hab
    · intro hr
      obtain ⟨f, hf, h2⟩ := Finset.mem_image.1 hr
      exact h.noroot f (hF hf) h2
  choose top htop hreach using h.top_exists F
  have htopZ : ∀ v, top v ∈ Z := by
    intro v
    rcases (htop v).1 with h1 | ⟨f, hf, _, h2⟩
    · rw [h1]; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨f, hf, h2⟩)
  let V' := {z : Fin n // z ∈ Z}
  let τ : Fin n → V' := fun v => ⟨top v, htopZ v⟩
  have hτself : ∀ a : V', τ a.1 = a := by
    intro a
    apply Subtype.ext
    exact h.top_unique (htop a.1) (h.self_top (hZ a.1 a.2))
  let rel : V' → V' → Prop := fun a b => ∃ e ∈ R, τ (G.tail e) = a ∧ τ (G.head e) = b
  let H : SimpleGraph V' := SimpleGraph.fromRel rel
  -- crossing arcs meet F
  have hcross : ∀ e, τ (G.tail e) ≠ τ (G.head e) → ∃ f ∈ F, f ∈ pathEdges G T e := by
    intro e hne
    rw [cut_neighbors hT F e]
    intro hr
    apply hne
    apply Subtype.ext
    exact h.top_unique (h.top_of_reach hr (htop (G.tail e))) (htop (G.head e))
  -- connectivity of the quotient graph
  have hstep : ∀ x y, (∃ e ∈ R, (G.tail e = x ∧ G.head e = y) ∨ (G.tail e = y ∧ G.head e = x)) →
      H.Reachable (τ x) (τ y) := by
    rintro x y ⟨e, he, hxy⟩
    by_cases heq : τ x = τ y
    · rw [heq]
    · apply SimpleGraph.Adj.reachable
      rw [SimpleGraph.fromRel_adj]
      refine ⟨heq, ?_⟩
      rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨e, he, by rw [h1], by rw [h2]⟩
      · exact Or.inr ⟨e, he, by rw [h1], by rw [h2]⟩
  have hconn : H.Connected := by
    have : Nonempty V' := ⟨⟨r, Finset.mem_insert_self _ _⟩⟩
    refine SimpleGraph.Connected.mk ?_
    have key : ∀ x y, UndirectedReach G R x y → H.Reachable (τ x) (τ y) := by
      intro x y hp
      unfold UndirectedReach at hp
      induction hp with
      | refl => rfl
      | tail _ hst ih => exact ih.trans (hstep _ _ hst)
    intro a b
    rw [← hτself a, ← hτself b]
    exact key _ _ (hR a.1 b.1)
  have hcard := hconn.card_vert_le_card_edgeSet_add_one
  have hV : Nat.card V' = F.card + 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, hZcard]
  -- edges come from crossing arcs
  let N := R.filter (fun e => ∃ f ∈ F, f ∈ pathEdges G T e)
  have hE : Nat.card H.edgeSet ≤ N.card := by
    rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
    calc H.edgeFinset.card
        ≤ (N.image (fun e => (s(τ (G.tail e), τ (G.head e)) : Sym2 V'))).card := by
          apply Finset.card_le_card
          intro x hx
          rw [SimpleGraph.mem_edgeFinset] at hx
          induction x using Sym2.ind with
          | _ a b =>
            rw [SimpleGraph.mem_edgeSet, SimpleGraph.fromRel_adj] at hx
            obtain ⟨hab, hr⟩ := hx
            rw [Finset.mem_image]
            rcases hr with ⟨e, he, h1, h2⟩ | ⟨e, he, h1, h2⟩
            · refine ⟨e, Finset.mem_filter.2 ⟨he, hcross e (by rw [h1, h2]; exact hab)⟩, ?_⟩
              rw [h1, h2]
            · refine ⟨e, Finset.mem_filter.2 ⟨he, hcross e (by rw [h1, h2]; exact Ne.symm hab)⟩, ?_⟩
              rw [h1, h2, Sym2.eq_swap]
      _ ≤ N.card := Finset.card_image_le
  show F.card ≤ N.card
  omega

end HU

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (T R : Finset (Fin m))
    (hT : IsTree G r T) (hR : ∀ u v, UndirectedReach G R u v)
    (F : Finset (Fin m)) (hF : F ⊆ T) :
    F.card ≤ (R.filter (fun e => ∃ f ∈ F, f ∈ pathEdges G T e)).card :=
  HU.hall_connected hT R hR F hF
