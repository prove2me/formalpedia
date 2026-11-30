-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.arborescence_swap_iff
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:20:59.962026+00:00
-- url     : https://prove2.me/submissions/077a16e8-6644-4d4c-9ece-8ca434a06381

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts

open DirectedGlobalMincut.Sampling BasicPackArb.Main

namespace DSW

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


lemma entering {R : Finset (Fin m)} (p : Fin n → Prop) {x y : Fin n}
    (hxy : Relation.ReflTransGen (Rel G R) x y) (hx : ¬ p x) (hy : p y) :
    ∃ a ∈ R, ¬ p (G.tail a) ∧ p (G.head a) := by
  induction hxy with
  | refl => exact absurd hy hx
  | @tail s t _ hst ih =>
    by_cases hs : p s
    · exact ih hs
    · obtain ⟨a, ha, has, hat⟩ := hst
      exact ⟨a, ha, by rw [has]; exact hs, by rw [hat]; exact hy⟩

lemma isTree_of {R : Finset (Fin m)} (h : TP G r R) : IsTree G r R :=
  ⟨{ verts := Finset.univ, arcs := R, root := r,
     arcs_subset := h.sub,
     tail_mem := fun a _ => Finset.mem_univ _,
     head_mem := fun a _ => Finset.mem_univ _,
     root_mem := Finset.mem_univ _,
     root_inDeg := h.noroot,
     inDeg_one := fun v _ hv => h.uniq v hv,
     reach := fun v _ => h.reach v }, rfl, rfl, rfl⟩

theorem dswap (hT : IsTree G r T) {e f : Fin m} (hf : f ∈ T) (he : e ∈ G.arcs) (heT : e ∉ T) :
    IsTree G r (insert e (T.erase f)) ↔
      G.head e = G.head f ∧ ¬ Sub G T (G.head f) (G.tail e) := by
  classical
  have h := tp_of hT
  have hfr : G.head f ≠ r := h.noroot f hf
  have hef : e ≠ f := fun h' => heT (h' ▸ hf)
  constructor
  · intro hT'
    have h' := tp_of hT'
    have hhead : G.head e = G.head f := by
      obtain ⟨a, ⟨ha, hah⟩, _⟩ := h'.uniq (G.head f) hfr
      rcases Finset.mem_insert.1 ha with rfl | ha
      · exact hah
      · have := h.eq_of_head (Finset.mem_of_mem_erase ha) hf hah
        exact absurd this (Finset.ne_of_mem_erase ha)
    refine ⟨hhead, fun hsub => ?_⟩
    obtain ⟨a, ha, hat, hah⟩ := entering (R := insert e (T.erase f)) (fun x => Sub G T (G.head f) x)
      (h'.reach (G.head f)) (h.not_sub_root hfr) Relation.ReflTransGen.refl
    rcases Finset.mem_insert.1 ha with rfl | ha
    · exact hat hsub
    · have haT := Finset.mem_of_mem_erase ha
      have hane := Finset.ne_of_mem_erase ha
      rcases Relation.ReflTransGen.cases_tail hah with h1 | ⟨z, hz, b, hb, hbz, hbt⟩
      · exact hane (h.eq_of_head haT hf h1)
      · have : b = a := h.eq_of_head hb haT hbt
        subst this
        rw [← hbz] at hz
        exact hat hz
  · rintro ⟨hhead, hnot⟩
    set T' := insert e (T.erase f) with hT'def
    have hsub' : T' ⊆ G.arcs := by
      intro a ha
      rcases Finset.mem_insert.1 ha with rfl | ha
      · exact he
      · exact h.sub (Finset.mem_of_mem_erase ha)
    have hnoroot' : ∀ a ∈ T', G.head a ≠ r := by
      intro a ha
      rcases Finset.mem_insert.1 ha with rfl | ha
      · rw [hhead]; exact hfr
      · exact h.noroot a (Finset.mem_of_mem_erase ha)
    have huniq' : ∀ v, v ≠ r → ∃! a, a ∈ T' ∧ G.head a = v := by
      intro v hv
      by_cases hvf : v = G.head f
      · refine ⟨e, ⟨Finset.mem_insert_self _ _, hhead.trans hvf.symm⟩, ?_⟩
        rintro a ⟨ha, hav⟩
        rcases Finset.mem_insert.1 ha with rfl | ha
        · rfl
        · exact absurd (h.eq_of_head (Finset.mem_of_mem_erase ha) hf (hav.trans hvf))
            (Finset.ne_of_mem_erase ha)
      · obtain ⟨a, ⟨ha, hav⟩, hu⟩ := h.uniq v hv
        have haf : a ≠ f := fun h' => hvf (h' ▸ hav.symm)
        refine ⟨a, ⟨Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨haf, ha⟩), hav⟩, ?_⟩
        rintro b ⟨hb, hbv⟩
        rcases Finset.mem_insert.1 hb with rfl | hb
        · exact absurd (hhead.symm.trans hbv).symm hvf
        · exact hu b ⟨Finset.mem_of_mem_erase hb, hbv⟩
    -- vertices outside the subtree of head f
    have hout : ∀ v, Relation.ReflTransGen (Rel G T) r v → ¬ Sub G T (G.head f) v →
        Relation.ReflTransGen (Rel G T') r v := by
      intro v hv
      induction hv with
      | refl => intro _; exact Relation.ReflTransGen.refl
      | @tail s t _ hst ih =>
        intro ht
        obtain ⟨a, ha, has, hat⟩ := hst
        have hs : ¬ Sub G T (G.head f) s := fun hs => ht (hs.tail ⟨a, ha, has, hat⟩)
        have haf : a ≠ f := by
          rintro rfl; exact ht (by rw [← hat]; exact Relation.ReflTransGen.refl)
        exact (ih hs).tail ⟨a, Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨haf, ha⟩), has, hat⟩
    have hhf : Relation.ReflTransGen (Rel G T') r (G.head f) :=
      (hout _ (h.reach _) hnot).tail ⟨e, Finset.mem_insert_self _ _, rfl, hhead⟩
    have hin : ∀ v, Sub G T (G.head f) v → Relation.ReflTransGen (Rel G T') r v := by
      intro v hv
      induction hv with
      | refl => exact hhf
      | @tail s t hs hst ih =>
        obtain ⟨a, ha, has, hat⟩ := hst
        have haf : a ≠ f := by
          rintro rfl
          apply h.not_cyc (G.head a)
          exact Relation.TransGen.tail' (by rw [← has] at hs; exact hs) ⟨a, ha, rfl, rfl⟩
        exact ih.tail ⟨a, Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨haf, ha⟩), has, hat⟩
    refine isTree_of ⟨hsub', hnoroot', huniq', fun v => ?_⟩
    by_cases hv : Sub G T (G.head f) v
    · exact hin v hv
    · exact hout v (h.reach v) hv

end DSW

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m))
    (hT : IsTree G r T) (e f : Fin m) (hf : f ∈ T) (he : e ∈ G.arcs) (heT : e ∉ T) :
    IsTree G r (insert e (T.erase f)) ↔
      G.head e = G.head f ∧
        ¬ Relation.ReflTransGen (fun x y => ∃ a ∈ T, G.tail a = x ∧ G.head a = y)
          (G.head f) (G.tail e) :=
  DSW.dswap hT hf he heT
