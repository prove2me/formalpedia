-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.claim_4_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:53:49.380177+00:00
-- url     : https://prove2.me/submissions/4e6b814e-0469-4a61-9863-8158aad7e0f3

import Mathlib
import Definitions.hex_2d.hex_01.Def_DirectedGlobalMincut_Sampling_Flows

open DirectedGlobalMincut.Sampling BasicPackArb.Main

namespace C42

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

lemma hall {R : Finset (Fin m)} (hT : TP G r T) (hR : TP G r R) :
    ∃ σ : {f // f ∈ T} → Fin m, Function.Injective σ ∧
      ∀ f, σ f ∈ R ∧ f.1 ∈ pathEdges G T (σ f) := by
  classical
  let t : {f // f ∈ T} → Finset (Fin m) := fun f => R.filter (fun e => f.1 ∈ pathEdges G T e)
  have hcond : ∀ s : Finset {f // f ∈ T}, s.card ≤ (s.biUnion t).card := by
    intro s
    let D : {f // f ∈ T} → Fin n → Prop := fun f u =>
      Sub G T (G.head f.1) u ∧ ∀ f' ∈ s, Sub G T (G.head f'.1) u → Sub G T (G.head f'.1) (G.head f.1)
    have ex : ∀ f : {f // f ∈ T}, ∃ e ∈ R, ¬ D f (G.tail e) ∧ D f (G.head e) := by
      intro f
      apply entering (D f) (hR.reach (G.head f.1))
      · intro hD
        exact hT.not_sub_root (hT.noroot f.1 f.2) hD.1
      · exact ⟨Relation.ReflTransGen.refl, fun _ _ h => h⟩
    choose E hER hEt hEh using ex
    apply Finset.card_le_card_of_injOn E
    · intro f hf
      simp only [Finset.mem_coe, Finset.mem_biUnion] at hf ⊢
      have hb := hEh f
      have ha := hEt f
      by_cases hsa : Sub G T (G.head f.1) (G.tail (E f))
      · simp only [D, not_and, not_forall] at ha
        obtain ⟨f', hf', h1, h2⟩ := ha hsa
        refine ⟨f', hf', ?_⟩
        simp only [t, Finset.mem_filter]
        refine ⟨hER f, hT.mem_path f'.2 ?_⟩
        intro hiff
        exact h2 (hb.2 f' hf' (hiff.1 h1))
      · refine ⟨f, hf, ?_⟩
        simp only [t, Finset.mem_filter]
        refine ⟨hER f, hT.mem_path f.2 ?_⟩
        intro hiff
        exact hsa (hiff.2 hb.1)
    · intro f hf g hg hfg
      simp only [Finset.mem_coe] at hf hg
      have h1 := hEh f
      have h2 := hEh g
      rw [hfg] at h1
      have a1 := h1.2 g hg h2.1
      have a2 := h2.2 f hf h1.1
      have := hT.antisymm a1 a2
      exact Subtype.ext (hT.eq_of_head g.2 f.2 this).symm
  obtain ⟨σ, hσ, hmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 hcond
  refine ⟨σ, hσ, fun f => ?_⟩
  have := hmem f
  simp only [t, Finset.mem_filter] at this
  exact this

lemma bij_of {R : Finset (Fin m)} (hT : TP G r T) (hR : TP G r R)
    (σ : {f // f ∈ T} → Fin m) (hσ : Function.Injective σ) (hmem : ∀ f, σ f ∈ R) :
    ∀ e ∈ R, ∃ f, σ f = e := by
  classical
  have hsub : Finset.univ.image σ ⊆ R := by
    intro e he
    simp only [Finset.mem_image] at he
    obtain ⟨f, _, rfl⟩ := he
    exact hmem f
  have hcard : R.card ≤ (Finset.univ.image σ).card := by
    rw [Finset.card_image_of_injective _ hσ, Finset.card_univ, Fintype.card_coe, hT.card, hR.card]
  have := Finset.eq_of_subset_of_card_le hsub hcard
  intro e he
  rw [← this] at he
  simp only [Finset.mem_image] at he
  obtain ⟨f, _, hf⟩ := he
  exact ⟨f, hf⟩


lemma balance_pair {V : Type} [Fintype V] [DecidableEq V] (H : Network V (V × V))
    (hh : H.graph.head = Prod.snd) (ht : H.graph.tail = Prod.fst) (g : V × V → ℝ)
    (hg : ∀ a, a ∉ H.graph.arcs → g a = 0) (v : V) :
    balance H g v = (∑ u, g (u, v)) - ∑ w, g (v, w) := by
  classical
  unfold balance
  rw [hh, ht]
  have e1 : ∑ e ∈ H.graph.arcs.filter (fun e => e.2 = v), g e
      = ∑ e ∈ (Finset.univ : Finset (V × V)).filter (fun e => e.2 = v), g e := by
    apply Finset.sum_subset
    · intro a ha; simp only [Finset.mem_filter] at ha ⊢; exact ⟨Finset.mem_univ _, ha.2⟩
    · intro a ha hna
      simp only [Finset.mem_filter] at ha hna
      exact hg a (fun h => hna ⟨h, ha.2⟩)
  have e2 : ∑ e ∈ H.graph.arcs.filter (fun e => e.1 = v), g e
      = ∑ e ∈ (Finset.univ : Finset (V × V)).filter (fun e => e.1 = v), g e := by
    apply Finset.sum_subset
    · intro a ha; simp only [Finset.mem_filter] at ha ⊢; exact ⟨Finset.mem_univ _, ha.2⟩
    · intro a ha hna
      simp only [Finset.mem_filter] at ha hna
      exact hg a (fun h => hna ⟨h, ha.2⟩)
  rw [e1, e2]
  simp only [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_ite_eq', Finset.mem_univ,
      if_true]
  congr 1
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]

def gR (G : Graph n m) (r : Fin n) (T : Finset (Fin m)) (R : Finset (Fin m))
    (σ : {f // f ∈ T} → Fin m) : WarmNode r T × WarmNode r T → ℝ
  | (.inl v, .inr (.inl e)) => if e ∈ R ∧ G.head e = v.1 then 1 else 0
  | (.inr (.inl e), .inr (.inr f)) => if σ f = e then 1 else 0
  | (.inl _, .inl _) => 0
  | (.inl _, .inr (.inr _)) => 0
  | (.inr _, .inl _) => 0
  | (.inr (.inl _), .inr (.inl _)) => 0
  | (.inr (.inr _), .inr _) => 0


lemma sum_one {α : Type} [Fintype α] (P : α → Prop) [DecidablePred P] (a : α)
    (h : ∀ x, P x ↔ x = a) : (∑ x, if P x then (1 : ℝ) else 0) = 1 := by
  classical
  rw [Finset.sum_eq_single a]
  · simp [(h a).2 rfl]
  · intro b _ hb; simp [(h b).not.2 hb]
  · simp

lemma sum_zero' {α : Type} [Fintype α] (P : α → Prop) [DecidablePred P]
    (h : ∀ x, ¬ P x) : (∑ x, if P x then (1 : ℝ) else 0) = 0 := by
  apply Finset.sum_eq_zero; intro x _; simp [h x]

lemma warm_arcs (q : Fin m → ℝ) (a : WarmNode r T × WarmNode r T) :
    a ∈ (warmNetwork G r T q).graph.arcs ↔ warmAdj G r T a.1 a.2 := by
  simp [warmNetwork]

lemma gR_flow {R : Finset (Fin m)} (hT : TP G r T) (hR : TP G r R)
    (σ : {f // f ∈ T} → Fin m) (hσ : Function.Injective σ)
    (hmem : ∀ f, σ f ∈ R ∧ f.1 ∈ pathEdges G T (σ f)) (q : Fin m → ℝ) :
    DemandFlow (warmNetwork G r T q) (gR G r T R σ) := by
  classical
  have hsurj := bij_of hT hR σ hσ (fun f => (hmem f).1)
  have off : ∀ a, a ∉ (warmNetwork G r T q).graph.arcs → gR G r T R σ a = 0 := by
    intro a ha
    rw [warm_arcs] at ha
    rcases a with ⟨v | e | f, v' | e' | f'⟩ <;> simp only [gR]
    · split_ifs with h1
      · exact absurd ⟨hR.sub h1.1, h1.2⟩ ha
      · rfl
    · split_ifs with h1
      · subst h1; exact absurd ⟨hR.sub (hmem f').1, (hmem f').2⟩ ha
      · rfl
  refine ⟨?_, off, ?_⟩
  · rintro ⟨v | e | f, v' | e' | f'⟩ <;> simp only [gR] <;> (try split_ifs) <;> norm_num
  · intro v
    rw [balance_pair _ rfl rfl _ off]
    rcases v with v | e | f
    · simp only [Fintype.sum_sum_type, gR, Finset.sum_const_zero, add_zero, zero_add]
      rw [sum_one (fun e => e ∈ R ∧ G.head e = v.1) (Classical.choose (hR.uniq v.1 v.2))
        (fun x => ⟨fun hx => (Classical.choose_spec (hR.uniq v.1 v.2)).2 x hx,
          fun hx => hx ▸ (Classical.choose_spec (hR.uniq v.1 v.2)).1⟩)]
      simp [warmNetwork]
    · simp only [Fintype.sum_sum_type, gR, Finset.sum_const_zero, add_zero, zero_add]
      by_cases he : e ∈ R
      · rw [sum_one (fun v : {v : Fin n // v ≠ r} => e ∈ R ∧ G.head e = v.1)
          ⟨G.head e, hR.noroot e he⟩ (fun x => ⟨fun hx => Subtype.ext hx.2.symm,
            fun hx => hx ▸ ⟨he, rfl⟩⟩)]
        obtain ⟨f0, hf0⟩ := hsurj e he
        rw [sum_one (fun f => σ f = e) f0 (fun x => ⟨fun hx => hσ (hx.trans hf0.symm),
          fun hx => hx ▸ hf0⟩)]
        simp [warmNetwork]
      · rw [sum_zero' (fun v : {v : Fin n // v ≠ r} => e ∈ R ∧ G.head e = v.1)
          (fun x hx => he hx.1)]
        rw [sum_zero' (fun f => σ f = e) (fun x hx => he (hx ▸ (hmem x).1))]
        simp [warmNetwork]
    · simp only [Fintype.sum_sum_type, gR, Finset.sum_const_zero, add_zero, zero_add]
      rw [sum_one (fun e => σ f = e) (σ f) (fun x => ⟨fun hx => hx.symm, fun hx => hx.symm⟩)]
      simp [warmNetwork]

lemma gR_proj {R : Finset (Fin m)} (hR : TP G r R) (σ : {f // f ∈ T} → Fin m) :
    warmProjection G r T (gR G r T R σ) = incidence R := by
  classical
  funext e
  unfold warmProjection incidence
  split_ifs with h1 h2 h2
  · simp [gR, h2]
  · simp [gR, h2]
  · exact absurd (by simpa using h1) (hR.noroot e h2)
  · rfl


lemma balance_lin {V A ι : Type} [DecidableEq V] [Fintype ι] (H : Network V A) (w : ι → ℝ)
    (g : ι → A → ℝ) (v : V) :
    balance H (fun a => ∑ i, w i * g i a) v = ∑ i, w i * balance H (g i) v := by
  unfold balance
  simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (s := H.graph.arcs.filter (fun e => H.graph.tail e = v))]

theorem main {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m))
    (hT : IsTree G r T) (q x : Fin m → ℝ) (hq : ∀ e, 0 ≤ q e)
    (hx : x ∈ arborescencePolytope G r) (hdom : ∀ e, x e ≤ q e) :
    ∃ g, FeasibleFlow (warmNetwork G r T q) g ∧ warmProjection G r T g = x := by
  classical
  have hTP := tp_of hT
  obtain ⟨ι, _, w, z, hw0, hw1, hz, hxz⟩ := mem_convexHull_iff_exists_fintype.1 hx
  choose R hR hzR using hz
  have hRP : ∀ i, TP G r (R i) := fun i => tp_of (hR i)
  choose σ hσ hσm using fun i => hall hTP (hRP i)
  have hflow : ∀ i, DemandFlow (warmNetwork G r T q) (gR G r T (R i) (σ i)) :=
    fun i => gR_flow hTP (hRP i) (σ i) (hσ i) (hσm i) q
  let g : WarmNode r T × WarmNode r T → ℝ := fun a => ∑ i, w i * gR G r T (R i) (σ i) a
  have hproj : warmProjection G r T g = x := by
    funext e
    have hxe := congrFun hxz e
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hzR] at hxe
    rw [← hxe]
    have : ∀ i, incidence (R i) e = warmProjection G r T (gR G r T (R i) (σ i)) e :=
      fun i => (congrFun (gR_proj (hRP i) (σ i)) e).symm
    simp only [this]
    unfold warmProjection
    split_ifs <;> simp [g]
  refine ⟨g, ⟨⟨fun a => Finset.sum_nonneg (fun i _ => mul_nonneg (hw0 i) ((hflow i).1 a)),
    fun a ha => Finset.sum_eq_zero (fun i _ => by rw [(hflow i).2.1 a ha, mul_zero]), fun v => ?_⟩,
    ?_⟩, hproj⟩
  · rw [balance_lin]
    simp only [(hflow _).2.2 v, ← Finset.sum_mul, hw1, one_mul]
  · rintro ⟨v | e | f, v' | e' | f'⟩ ha <;> try simp [warmNetwork]
    rw [warm_arcs] at ha
    obtain ⟨_, hhe⟩ := ha
    have hne : G.head e' ≠ r := by rw [hhe]; exact v.2
    have hv : v = ⟨G.head e', hne⟩ := Subtype.ext hhe.symm
    have := congrFun hproj e'
    unfold warmProjection at this
    rw [dif_pos hne, ← hv] at this
    rw [this]
    exact ENNReal.ofReal_le_ofReal (hdom e')

end C42

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m))
    (hT : IsTree G r T) (q x : Fin m → ℝ) (hq : ∀ e, 0 ≤ q e)
    (hx : x ∈ arborescencePolytope G r) (hdom : ∀ e, x e ≤ q e) :
    ∃ g, FeasibleFlow (warmNetwork G r T q) g ∧ warmProjection G r T g = x :=
  C42.main G r T hT q x hq hx hdom
