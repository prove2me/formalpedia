-- Prove2me | solution 1 for SPGT.S9B.final
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:58:36.141385+00:00
-- url     : https://prove2.me/submissions/37888d22-6da9-497a-8fce-dd08726935ee

import Mathlib
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_44.hex_1a.Def_StrongPerfectGraph_Main_IsBasic
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_b7.hex_a0.Def_StrongPerfectGraph_LineGraph_Appears
import Definitions.hex_a5.hex_3a.Def_StrongPerfectGraph_LineGraph_IsOvershadowed
import Definitions.hex_9a.hex_e9.Def_StrongPerfectGraph_DoubleSplit_IsStriation
import Theorems.hex_93.hex_29.Thm_SPGT_S9B_rungs_or_antirungs_short
import Theorems.hex_67.hex_dd.Thm_StrongPerfectGraph_DoubleSplit_maximal_striation_vertex
import Theorems.hex_06.hex_1e.Thm_StrongPerfectGraph_DoubleSplit_maximal_striation_connected
import Theorems.hex_11.hex_4d.Thm_SPGT_Tools_lemma_4_1
import Theorems.hex_4b.hex_3a.Thm_SPGT_Tools_lemma_4_2

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph StrongPerfectGraph.DoubleSplit
theorem S9Bk_ipath_rev {V : Type*} (G : SimpleGraph V) (P : List V) (h : IsInducedPath G P) :
    IsInducedPath G P.reverse := by
  obtain ⟨hne, hnd, hadj⟩ := h
  refine ⟨by simpa using hne, List.nodup_reverse.mpr hnd, ?_⟩
  intro i j
  have hi := i.2; have hj := j.2
  simp only [List.length_reverse] at hi hj
  simp only [List.get_eq_getElem, List.getElem_reverse]
  have := hadj ⟨P.length - 1 - i, by omega⟩ ⟨P.length - 1 - j, by omega⟩
  simp only [List.get_eq_getElem] at this
  rw [this]; omega

theorem S9Bk_rung_rev {V : Type*} {G : SimpleGraph V} {A C B : Set V} {p : List V}
    (h : IsRung G A C B p) : IsRung G B C A p.reverse := by
  obtain ⟨hp, a, b, ha, hb, hA, hB, hC⟩ := h
  refine ⟨S9Bk_ipath_rev G p hp, b, a, by simpa using hb, by simpa using ha, ?_, ?_, ?_⟩
  · intro v hv; exact hB v (List.mem_reverse.1 hv)
  · intro v hv; exact hA v (List.mem_reverse.1 hv)
  · intro v hv h1 h2; exact hC v (List.mem_reverse.1 hv) h2 h1

theorem S9Bk_rung_mem {V : Type*} {G : SimpleGraph V} {A C B : Set V} {p : List V}
    (h : IsRung G A C B p) {v : V} (hv : v ∈ p) : v ∈ A ∪ C ∪ B := by
  obtain ⟨_, a, b, _, _, hA, hB, hC⟩ := h
  by_cases hva : v = a
  · exact Or.inl (Or.inl ((hA v hv).2 hva))
  by_cases hvb : v = b
  · exact Or.inr ((hB v hv).2 hvb)
  exact Or.inl (Or.inr (hC v hv hva hvb))

theorem S9Bk_rung_len {V : Type*} {G : SimpleGraph V} {A C B : Set V} {p : List V}
    (h : IsRung G A C B p) (hAB : Disjoint A B) : 2 ≤ p.length := by
  obtain ⟨_, a, b, ha, hb, hA, hB, _⟩ := h
  have haA : a ∈ A := (hA a (List.mem_of_mem_head? ha)).2 rfl
  have hbB : b ∈ B := (hB b (List.mem_of_getLast? hb)).2 rfl
  have hab : a ≠ b := fun e => Set.disjoint_left.1 hAB haA (e ▸ hbB)
  match p, ha, hb with
  | [], ha, _ => simp at ha
  | [x], ha, hb => simp at ha hb; exact absurd (ha.symm.trans hb) hab
  | _ :: _ :: _, _, _ => simp

theorem S9Bk_rung_exists {V : Type*} {G : SimpleGraph V} {A C B : Set V}
    (h : IsStrip G A C B) : ∃ p, IsRung G A C B p := by
  obtain ⟨a, ha⟩ := h.2.2.2.1
  obtain ⟨p, hp, -⟩ := h.2.2.2.2.2 a (Or.inl (Or.inl ha))
  exact ⟨p, hp⟩


section S9Bconn
variable {V : Type*}

theorem S9Bc_reach_closed {G : SimpleGraph V} {X K : Set V}
    (hcl : ∀ a ∈ K, ∀ b ∈ X, G.Adj a b → b ∈ K) :
    ∀ (u v : X), (G.induce X).Reachable u v → ∀ (hu : u.1 ∈ K),
      ∃ hv : v.1 ∈ K, (G.induce K).Reachable ⟨u.1, hu⟩ ⟨v.1, hv⟩ := by
  intro u v ⟨w⟩
  induction w with
  | nil => intro hu; exact ⟨hu, .refl _⟩
  | @cons a b c h p ih =>
    intro hu
    have hb : b.1 ∈ K := hcl _ hu _ b.2 h
    obtain ⟨hc, r⟩ := ih hb
    exact ⟨hc, (SimpleGraph.Adj.reachable (show (G.induce K).Adj ⟨a.1, hu⟩ ⟨b.1, hb⟩ from h)).trans r⟩

theorem S9Bc_mem_of_reach {G : SimpleGraph V} {X K : Set V}
    (hcl : ∀ a ∈ K, ∀ b ∈ X, G.Adj a b → b ∈ K) {u v : V} (hu : u ∈ X) (hv : v ∈ X)
    (h : (G.induce X).Reachable ⟨u, hu⟩ ⟨v, hv⟩) (huK : u ∈ K) : v ∈ K :=
  (S9Bc_reach_closed hcl _ _ h huK).1

theorem S9Bc_reach_mono {G : SimpleGraph V} {X Y : Set V} (hXY : X ⊆ Y) {u v : V} (hu : u ∈ X)
    (hv : v ∈ X) (h : (G.induce X).Reachable ⟨u, hu⟩ ⟨v, hv⟩) :
    (G.induce Y).Reachable ⟨u, hXY hu⟩ ⟨v, hXY hv⟩ := by
  let f : G.induce X →g G.induce Y := ⟨fun x => ⟨x.1, hXY x.2⟩, fun h => h⟩
  exact h.map f

theorem S9Bc_adj_reach {G : SimpleGraph V} {Y : Set V} {u v : V} (hu : u ∈ Y) (hv : v ∈ Y)
    (h : G.Adj u v) : (G.induce Y).Reachable ⟨u, hu⟩ ⟨v, hv⟩ :=
  SimpleGraph.Adj.reachable (show (G.induce Y).Adj ⟨u, hu⟩ ⟨v, hv⟩ from h)

/-- consecutive elements of an induced path are adjacent; all elements are mutually reachable -/
theorem S9Bc_path_reach {G : SimpleGraph V} {Y : Set V} {p : List V}
    (hp : IsInducedPath G p) (hY : ∀ v ∈ p, v ∈ Y) {u v : V} (hu : u ∈ p) (hv : v ∈ p) :
    (G.induce Y).Reachable ⟨u, hY u hu⟩ ⟨v, hY v hv⟩ := by
  obtain ⟨_, _, hadj⟩ := hp
  have key : ∀ k (hk : k < p.length), (G.induce Y).Reachable ⟨p[0]'(by omega), hY _ (List.getElem_mem _)⟩
      ⟨p[k], hY _ (List.getElem_mem _)⟩ := by
    intro k
    induction k with
    | zero => intro hk; exact .refl _
    | succ k ih =>
      intro hk
      refine (ih (by omega)).trans (S9Bc_adj_reach _ _ ?_)
      have := (hadj ⟨k, by omega⟩ ⟨k + 1, hk⟩).2 (Or.inl rfl)
      simpa using this
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
  exact (key i hi).symm.trans (key j hj)

theorem S9Bc_not_conn {G : SimpleGraph V} {X P : Set V} {u v : V} (hu : u ∈ X) (hv : v ∈ X)
    (huP : u ∈ P) (hvP : v ∉ P) (hcl : ∀ a ∈ P, ∀ b ∈ X, G.Adj a b → b ∈ P) :
    ¬ IsConnectedSet G X := fun h => hvP (S9Bc_mem_of_reach hcl hu hv (h u hu v hv) huP)

/-- a closed connected nonempty subset is a component -/
theorem S9Bc_comp {G : SimpleGraph V} {X C : Set V} (hne : C.Nonempty) (hCX : C ⊆ X)
    (hconn : IsConnectedSet G C) (hcl : ∀ a ∈ C, ∀ b ∈ X, G.Adj a b → b ∈ C) :
    IsComponentOf G X C := by
  refine ⟨hne, hCX, hconn, fun D hCD hDX hD => ?_⟩
  obtain ⟨c, hc⟩ := hne
  intro d hd
  exact S9Bc_mem_of_reach (fun a ha b hb hab => hcl a ha b (hDX hb) hab) (hCD hc) hd
    (hD c (hCD hc) d hd) hc

/-- components are closed -/
theorem S9Bc_comp_closed {G : SimpleGraph V} {X C : Set V} (h : IsComponentOf G X C) :
    ∀ a ∈ C, ∀ b ∈ X, G.Adj a b → b ∈ C := by
  intro a ha b hb hab
  obtain ⟨_, hCX, hconn, hmax⟩ := h
  have hD : IsConnectedSet G (C ∪ {b}) := by
    have hr : ∀ x (hx : x ∈ C ∪ {b}), (G.induce (C ∪ {b})).Reachable ⟨a, Or.inl ha⟩ ⟨x, hx⟩ := by
      intro x hx
      rcases hx with hx | hx
      · exact S9Bc_reach_mono Set.subset_union_left ha hx (hconn a ha x hx)
      · rw [Set.mem_singleton_iff] at hx; subst hx
        exact S9Bc_adj_reach _ _ hab
    intro u hu v hv
    exact (hr u hu).symm.trans (hr v hv)
  exact hmax _ Set.subset_union_left (Set.union_subset hCX (by simpa using hb)) hD (Or.inr rfl)

/-- reachability class -/
def S9Bc_cls (G : SimpleGraph V) (X : Set V) (r : V) : Set V :=
  {v | ∃ (hr : r ∈ X) (hv : v ∈ X), (G.induce X).Reachable ⟨r, hr⟩ ⟨v, hv⟩}

theorem S9Bc_cls_sub {G : SimpleGraph V} {X : Set V} {r : V} : S9Bc_cls G X r ⊆ X :=
  fun _ ⟨_, hv, _⟩ => hv

theorem S9Bc_cls_self {G : SimpleGraph V} {X : Set V} {r : V} (hr : r ∈ X) :
    r ∈ S9Bc_cls G X r := ⟨hr, hr, .refl _⟩

theorem S9Bc_cls_closed {G : SimpleGraph V} {X : Set V} {r : V} :
    ∀ a ∈ S9Bc_cls G X r, ∀ b ∈ X, G.Adj a b → b ∈ S9Bc_cls G X r := by
  rintro a ⟨hr, ha, h⟩ b hb hab
  exact ⟨hr, hb, h.trans (S9Bc_adj_reach ha hb hab)⟩

theorem S9Bc_cls_conn {G : SimpleGraph V} {X : Set V} {r : V} :
    IsConnectedSet G (S9Bc_cls G X r) := by
  have key : ∀ v (hv : v ∈ S9Bc_cls G X r) (hr : r ∈ S9Bc_cls G X r),
      (G.induce (S9Bc_cls G X r)).Reachable ⟨r, hr⟩ ⟨v, hv⟩ := by
    intro v hv hr
    obtain ⟨hrX, hvX, h⟩ := hv
    exact (S9Bc_reach_closed S9Bc_cls_closed _ _ h hr).2
  intro u hu v hv
  have hr : r ∈ S9Bc_cls G X r := S9Bc_cls_self hu.1
  exact (key u hu hr).symm.trans (key v hv hr)

theorem S9Bc_cls_eq {G : SimpleGraph V} {X : Set V} {r y : V} (hy : y ∈ S9Bc_cls G X r) :
    S9Bc_cls G X y = S9Bc_cls G X r := by
  obtain ⟨hr, hyX, hry⟩ := hy
  ext v
  constructor
  · rintro ⟨_, hv, h⟩; exact ⟨hr, hv, hry.trans h⟩
  · rintro ⟨_, hv, h⟩; exact ⟨hyX, hv, hry.symm.trans h⟩

theorem S9Bc_cls_comp {G : SimpleGraph V} {X : Set V} {r : V} (hr : r ∈ X) :
    IsComponentOf G X (S9Bc_cls G X r) :=
  S9Bc_comp ⟨r, S9Bc_cls_self hr⟩ S9Bc_cls_sub S9Bc_cls_conn S9Bc_cls_closed

/-- reaching a hub: if every vertex of X reaches some fixed vertex then X is connected -/
theorem S9Bc_conn_of_hub {G : SimpleGraph V} {X : Set V} {r : V} (hr : r ∈ X)
    (h : ∀ v (hv : v ∈ X), (G.induce X).Reachable ⟨v, hv⟩ ⟨r, hr⟩) : IsConnectedSet G X :=
  fun u hu v hv => (h u hu).trans (h v hv).symm

theorem S9Bc_singleton_comp {G : SimpleGraph V} {X : Set V} {z : V} (hz : z ∈ X)
    (h : ∀ b ∈ X, ¬ G.Adj z b) : IsComponentOf G X {z} := by
  refine S9Bc_comp ⟨z, rfl⟩ (by simpa using hz) ?_ ?_
  · intro u hu v hv
    rw [Set.mem_singleton_iff] at hu hv; subst hu; subst hv; exact .refl _
  · intro a ha b hb hab
    rw [Set.mem_singleton_iff] at ha; subst ha; exact absurd hab (h b hb)

end S9Bconn

theorem S9Bc_path_full {V : Type*} {G : SimpleGraph V} {p : List V} (hp : IsInducedPath G p)
    {a b : V} (ha : p.head? = some a) (hb : p.getLast? = some b) {S : Set V}
    (hS : ∀ v ∈ S, v ∈ p) (haS : a ∈ S) (hbS : b ∈ S)
    (hr : (G.induce S).Reachable ⟨a, haS⟩ ⟨b, hbS⟩) : ∀ v ∈ p, v ∈ S := by
  obtain ⟨hne, hnd, hadj⟩ := hp
  intro v hv
  by_contra hvS
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
  have hlen : 0 < p.length := List.length_pos_iff.2 hne
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hlen] at ha
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hb
  have ha' := Option.some.inj ha
  have hb' := Option.some.inj hb
  let P : Set V := {u | u ∈ S ∧ ∃ i, ∃ hi : i < p.length, p[i] = u ∧ i < k}
  have hcl : ∀ u ∈ P, ∀ w ∈ S, G.Adj u w → w ∈ P := by
    rintro u ⟨huS, i, hi, rfl, hik⟩ w hwS huw
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (hS _ hwS)
    have := (hadj ⟨i, hi⟩ ⟨j, hj⟩).1 (by simpa using huw)
    simp only at this
    refine ⟨hwS, j, hj, rfl, ?_⟩
    have hjk : j ≠ k := fun e => hvS (by subst e; exact hwS)
    omega
  have hk0 : k ≠ 0 := by
    intro e
    have : p[k] = a := by subst e; exact ha'
    exact hvS (this ▸ haS)
  have haP : a ∈ P := ⟨haS, 0, hlen, ha', by omega⟩
  obtain ⟨-, i, hi, hib, hik⟩ := S9Bc_mem_of_reach hcl haS hbS hr haP
  have : i = p.length - 1 := (hnd.getElem_inj_iff).1 (hib.trans hb'.symm)
  omega

theorem S9Bs_rung_through {V : Type*} {G : SimpleGraph V} {A C B : Set V} (h : IsStrip G A C B)
    {x : V} (hx : x ∈ A ∪ C ∪ B) : ∃ p, IsRung G A C B p ∧ x ∈ p := by
  apply h.2.2.2.2.2 x
  rcases hx with (hx | hx) | hx
  · exact Or.inl (Or.inl hx)
  · exact Or.inr hx
  · exact Or.inl (Or.inr hx)

theorem S9Bs_rung_ends {V : Type*} {G : SimpleGraph V} {A C B : Set V} {p : List V}
    (h : IsRung G A C B p) : ∃ a b, a ∈ A ∧ b ∈ B ∧ a ∈ p ∧ b ∈ p ∧ p.head? = some a ∧
      p.getLast? = some b := by
  obtain ⟨_, a, b, ha, hb, hA, hB, _⟩ := h
  exact ⟨a, b, (hA a (List.mem_of_mem_head? ha)).2 rfl, (hB b (List.mem_of_getLast? hb)).2 rfl,
    List.mem_of_mem_head? ha, List.mem_of_getLast? hb, ha, hb⟩

theorem S9Bs_rung2 {V : Type*} {G : SimpleGraph V} {A C B : Set V} {p : List V}
    (h : IsRung G A C B p) (hl : p.length = 2) {v : V} (hv : v ∈ p) : v ∈ A ∨ v ∈ B := by
  obtain ⟨_, a, b, ha, hb, hA, hB, _⟩ := h
  match p, hl, ha, hb, hv, hA, hB with
  | [x, y], _, ha, hb, hv, hA, hB =>
    simp at ha hb hv
    rcases hv with rfl | rfl
    · exact Or.inl ((hA _ (by simp)).2 ha)
    · exact Or.inr ((hB _ (by simp)).2 hb)

/-- `C` is empty when all rungs have two vertices -/
theorem S9Bs_C_empty {V : Type*} {G : SimpleGraph V} {A C B : Set V} (hS : IsStrip G A C B)
    (h2 : ∀ p, IsRung G A C B p → p.length = 2) : C = ∅ := by
  ext c
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hc
  obtain ⟨p, hp, hcp⟩ := S9Bs_rung_through hS (Or.inl (Or.inr hc))
  rcases S9Bs_rung2 hp (h2 p hp) hcp with h | h
  · exact Set.disjoint_left.1 hS.2.1 h hc
  · exact Set.disjoint_left.1 hS.2.2.1 h hc

/-- type of an antistrip vertex with respect to a strip, when `Z = ∅` -/
theorem S9Bs_type {V : Type*} {G : SimpleGraph V} {L : Striation V}
    (hpar : ∀ i j, L.Par G i j ∨ L.CoPar G i j) (i : Fin L.m) (j : Fin L.n) (hZ : L.Z j = ∅)
    {v : V} (hv : v ∈ L.antistripVerts j) :
    ((∀ a ∈ L.A i, G.Adj v a) ∧ (∀ u ∈ L.B i ∪ L.C i, ¬ G.Adj v u)) ∨
    ((∀ b ∈ L.B i, G.Adj v b) ∧ (∀ u ∈ L.A i ∪ L.C i, ¬ G.Adj v u)) := by
  have hv' : v ∈ L.X j ∨ v ∈ L.Y j := by
    rcases hv with (h | h) | h
    · exact Or.inl h
    · rw [hZ] at h; exact absurd h (Set.notMem_empty v)
    · exact Or.inr h
  rcases hpar i j with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;> rcases hv' with hv' | hv'
  · exact Or.inl ⟨fun a ha => (h1 a ha v (Or.inl hv')).symm, fun u hu => h3 v hv' u hu⟩
  · exact Or.inr ⟨fun b hb => (h2 b hb v (Or.inl hv')).symm, fun u hu => h4 v hv' u hu⟩
  · exact Or.inr ⟨fun b hb => (h2 b hb v (Or.inl hv')).symm, fun u hu => h4 v hv' u hu⟩
  · exact Or.inl ⟨fun a ha => (h1 a ha v (Or.inl hv')).symm, fun u hu => h3 v hv' u hu⟩

theorem S9Bs_mem_verts_strip {V : Type*} {L : Striation V} {i : Fin L.m} {v : V}
    (h : v ∈ L.stripVerts i) : v ∈ L.verts := Or.inl (Set.mem_iUnion.2 ⟨i, h⟩)

theorem S9Bs_mem_verts_anti {V : Type*} {L : Striation V} {j : Fin L.n} {v : V}
    (h : v ∈ L.antistripVerts j) : v ∈ L.verts := Or.inr (Set.mem_iUnion.2 ⟨j, h⟩)

theorem S9Bs_verts_cases {V : Type*} {L : Striation V} {v : V} (h : v ∈ L.verts) :
    (∃ i, v ∈ L.stripVerts i) ∨ (∃ j, v ∈ L.antistripVerts j) := by
  rcases h with h | h
  · exact Or.inl (Set.mem_iUnion.1 h)
  · exact Or.inr (Set.mem_iUnion.1 h)

theorem S9Bj_twojoin {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (L : Striation V) (hL : IsStriation G L) (hZ : ∀ j, L.Z j = ∅) (i : Fin L.m) (W : Set V)
    (hWV : ∀ w ∈ W, w ∉ L.verts)
    (hWadj : ∀ w ∈ W, ∀ v, G.Adj w v → v ∈ W ∪ L.stripVerts i)
    (hWreach : ∀ w (hw : w ∈ W), ∃ s, ∃ hs : s ∈ L.stripVerts i,
      (G.induce (W ∪ L.stripVerts i)).Reachable ⟨w, Or.inl hw⟩ ⟨s, Or.inr hs⟩)
    (hOutAdj : ∀ v, v ∉ L.verts → v ∉ W → ∀ s ∈ L.stripVerts i, ¬ G.Adj v s)
    (hOut : ∀ v (hv : v ∉ W ∪ L.stripVerts i), v ∉ L.verts → ∃ s, ∃ hs : s ∉ W ∪ L.stripVerts i,
      s ∈ L.verts ∧ (G.induce (W ∪ L.stripVerts i)ᶜ).Reachable ⟨v, hv⟩ ⟨s, hs⟩)
    (hbig : W.Nonempty ∨ (L.C i).Nonempty ∨ ¬ (L.A i).Subsingleton ∨ ¬ (L.B i).Subsingleton) :
    IsProperTwoJoin G := by
  classical
  obtain ⟨hS, hT, hdS, hdT, hdST, hrS, hrT, hm, hn, hantiS, hcompT, hpar, -, -⟩ := hL
  set X1 : Set V := W ∪ L.stripVerts i with hX1
  set A2 : Set V := {v | v ∉ X1 ∧ ∃ a ∈ L.A i, G.Adj v a} with hA2
  set B2 : Set V := {v | v ∉ X1 ∧ ∃ b ∈ L.B i, G.Adj v b} with hB2
  -- antistrip vertices are outside X1
  have antiX : ∀ j v, v ∈ L.antistripVerts j → v ∉ X1 := by
    intro j v hv hvX
    rcases hvX with hvW | hvS
    · exact hWV v hvW (S9Bs_mem_verts_anti hv)
    · exact Set.disjoint_left.1 (hdST i j) hvS hv
  -- classification of vertices outside X1
  have cases2 : ∀ v, v ∉ X1 → (∀ u ∈ X1, ¬ G.Adj u v) ∨ (∃ j, v ∈ L.antistripVerts j) := by
    intro v hv
    by_cases hvV : v ∈ L.verts
    · rcases S9Bs_verts_cases hvV with ⟨k, hk⟩ | hj
      · left
        intro u hu huv
        rcases hu with huW | huS
        · exact hv (hWadj u huW v huv)
        · have hki : i ≠ k := fun e => hv (Or.inr (e ▸ hk))
          exact hantiS i k hki u huS v hk huv
      · exact Or.inr hj
    · left
      intro u hu huv
      rcases hu with huW | huS
      · exact hv (hWadj u huW v huv)
      · exact hOutAdj v hvV (fun h => hv (Or.inl h)) u huS huv.symm
  have typ : ∀ j v, v ∈ L.antistripVerts j →
      ((∀ a ∈ L.A i, G.Adj v a) ∧ (∀ u ∈ X1, u ∉ L.A i → ¬ G.Adj u v)) ∨
      ((∀ b ∈ L.B i, G.Adj v b) ∧ (∀ u ∈ X1, u ∉ L.B i → ¬ G.Adj u v)) := by
    intro j v hv
    have hvX := antiX j v hv
    rcases S9Bs_type hpar i j (hZ j) hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine Or.inl ⟨h1, fun u hu hua huv => ?_⟩
      rcases hu with huW | huS
      · exact hvX (hWadj u huW v huv)
      · rcases huS with (h | h) | h
        · exact hua h
        · exact h2 u (Or.inr h) huv.symm
        · exact h2 u (Or.inl h) huv.symm
    · refine Or.inr ⟨h1, fun u hu hub huv => ?_⟩
      rcases hu with huW | huS
      · exact hvX (hWadj u huW v huv)
      · rcases huS with (h | h) | h
        · exact h2 u (Or.inl h) huv.symm
        · exact h2 u (Or.inr h) huv.symm
        · exact hub h
  have hAi := (hS i).2.2.2.1
  have hBi := (hS i).2.2.2.2.1
  have AX : ∀ a ∈ L.A i, a ∈ X1 := fun a ha => Or.inr (Or.inl (Or.inl ha))
  have BX : ∀ b ∈ L.B i, b ∈ X1 := fun b hb => Or.inr (Or.inr hb)
  -- every antistrip contributes to A2 and B2
  have split : ∀ j, ∃ x ∈ L.antistripVerts j, x ∈ A2 ∧ ∃ y ∈ L.antistripVerts j, y ∈ B2 := by
    intro j
    obtain ⟨x, hx⟩ := (hT j).2.2.2.1
    obtain ⟨y, hy⟩ := (hT j).2.2.2.2.1
    have hxT : x ∈ L.antistripVerts j := Or.inl (Or.inl hx)
    have hyT : y ∈ L.antistripVerts j := Or.inr hy
    obtain ⟨a, ha⟩ := hAi
    obtain ⟨b, hb⟩ := hBi
    rcases hpar i j with ⟨h1, h2, -, -⟩ | ⟨h1, h2, -, -⟩
    · exact ⟨x, hxT, ⟨antiX j x hxT, a, ha, (h1 a ha x (Or.inl hx)).symm⟩, y, hyT,
        ⟨antiX j y hyT, b, hb, (h2 b hb y (Or.inl hy)).symm⟩⟩
    · exact ⟨y, hyT, ⟨antiX j y hyT, a, ha, (h1 a ha y (Or.inl hy)).symm⟩, x, hxT,
        ⟨antiX j x hxT, b, hb, (h2 b hb x (Or.inl hx)).symm⟩⟩
  have i0 : (0 : ℕ) < L.n := by omega
  have i1 : (1 : ℕ) < L.n := by omega
  obtain ⟨α0, hα0T, hα0, β0, hβ0T, hβ0⟩ := split ⟨0, i0⟩
  obtain ⟨α1, hα1T, hα1, β1, hβ1T, hβ1⟩ := split ⟨1, i1⟩
  have h01 : (⟨0, i0⟩ : Fin L.n) ≠ ⟨1, i1⟩ := by simp [Fin.ext_iff]
  -- reachability in X2 to the hubs α0, β0
  set X2 : Set V := X1ᶜ with hX2
  have hubT : ∀ j v (hv : v ∈ L.antistripVerts j),
      (G.induce X2).Reachable ⟨v, antiX j v hv⟩ ⟨α0, hα0.1⟩ ∧
      (G.induce X2).Reachable ⟨v, antiX j v hv⟩ ⟨β0, hβ0.1⟩ := by
    intro j v hv
    have r1 : ∀ t (ht : t ∈ L.antistripVerts ⟨1, i1⟩),
        (G.induce X2).Reachable ⟨t, antiX _ t ht⟩ ⟨α0, hα0.1⟩ ∧
        (G.induce X2).Reachable ⟨t, antiX _ t ht⟩ ⟨β0, hβ0.1⟩ := fun t ht =>
      ⟨S9Bc_adj_reach _ _ (hcompT _ _ h01.symm t ht α0 hα0T),
        S9Bc_adj_reach _ _ (hcompT _ _ h01.symm t ht β0 hβ0T)⟩
    by_cases hj : j = ⟨1, i1⟩
    · subst hj; exact r1 v hv
    · have e := S9Bc_adj_reach (G := G) (Y := X2) (antiX j v hv) (antiX _ α1 hα1T)
        (hcompT j _ hj v hv α1 hα1T)
      exact ⟨e.trans (r1 α1 hα1T).1, e.trans (r1 α1 hα1T).2⟩
  have hubV : ∀ v (hv : v ∉ X1), v ∈ L.verts →
      (G.induce X2).Reachable ⟨v, hv⟩ ⟨α0, hα0.1⟩ ∧
      (G.induce X2).Reachable ⟨v, hv⟩ ⟨β0, hβ0.1⟩ := by
    intro v hv hvV
    rcases S9Bs_verts_cases hvV with ⟨k, hk⟩ | ⟨j, hj⟩
    · have hki : k ≠ i := fun e => hv (Or.inr (e ▸ hk))
      have hSk : ∀ u ∈ L.stripVerts k, u ∉ X1 := by
        intro u hu huX
        rcases huX with huW | huS
        · exact hWV u huW (S9Bs_mem_verts_strip hu)
        · exact Set.disjoint_left.1 (hdS k i hki) hu huS
      obtain ⟨p, hp, hvp⟩ := S9Bs_rung_through (hS k) hk
      obtain ⟨a', -, ha'A, -, ha'p, -, -, -⟩ := S9Bs_rung_ends hp
      have hpX : ∀ u ∈ p, u ∈ X2 := fun u hu => hSk u (S9Bk_rung_mem hp hu)
      have r := S9Bc_path_reach hp.1 hpX hvp ha'p
      -- a' adjacent to some vertex of T_0
      obtain ⟨x, hx⟩ := (hT ⟨0, i0⟩).2.2.2.1
      obtain ⟨y, hy⟩ := (hT ⟨0, i0⟩).2.2.2.2.1
      have hxT : x ∈ L.antistripVerts ⟨0, i0⟩ := Or.inl (Or.inl hx)
      have hyT : y ∈ L.antistripVerts ⟨0, i0⟩ := Or.inr hy
      rcases hpar k ⟨0, i0⟩ with ⟨h1, -, -, -⟩ | ⟨h1, -, -, -⟩
      · have e := S9Bc_adj_reach (G := G) (Y := X2) (hpX a' ha'p) (antiX _ x hxT)
          (h1 a' ha'A x (Or.inl hx))
        exact ⟨r.trans (e.trans (hubT _ x hxT).1), r.trans (e.trans (hubT _ x hxT).2)⟩
      · have e := S9Bc_adj_reach (G := G) (Y := X2) (hpX a' ha'p) (antiX _ y hyT)
          (h1 a' ha'A y (Or.inl hy))
        exact ⟨r.trans (e.trans (hubT _ y hyT).1), r.trans (e.trans (hubT _ y hyT).2)⟩
    · exact hubT j v hj
  have hub : ∀ v (hv : v ∉ X1),
      (G.induce X2).Reachable ⟨v, hv⟩ ⟨α0, hα0.1⟩ ∧
      (G.induce X2).Reachable ⟨v, hv⟩ ⟨β0, hβ0.1⟩ := by
    intro v hv
    by_cases hvV : v ∈ L.verts
    · exact hubV v hv hvV
    · obtain ⟨s, hs, hsV, r⟩ := hOut v hv hvV
      exact ⟨r.trans (hubV s hs hsV).1, r.trans (hubV s hs hsV).2⟩
  -- reachability in X1 to A_i and B_i
  have reachS : ∀ x (hx : x ∈ L.stripVerts i), ∃ a, ∃ ha : a ∈ L.A i, ∃ b, ∃ hb : b ∈ L.B i,
      (G.induce X1).Reachable ⟨x, Or.inr hx⟩ ⟨a, AX a ha⟩ ∧
      (G.induce X1).Reachable ⟨x, Or.inr hx⟩ ⟨b, BX b hb⟩ := by
    intro x hx
    obtain ⟨p, hp, hxp⟩ := S9Bs_rung_through (hS i) hx
    obtain ⟨a, b, ha, hb, hap, hbp, -, -⟩ := S9Bs_rung_ends hp
    have hpX : ∀ u ∈ p, u ∈ X1 := fun u hu => Or.inr (S9Bk_rung_mem hp hu)
    exact ⟨a, ha, b, hb, S9Bc_path_reach hp.1 hpX hxp hap, S9Bc_path_reach hp.1 hpX hxp hbp⟩
  have reach1 : ∀ x (hx : x ∈ X1), ∃ a, ∃ ha : a ∈ L.A i, ∃ b, ∃ hb : b ∈ L.B i,
      (G.induce X1).Reachable ⟨x, hx⟩ ⟨a, AX a ha⟩ ∧
      (G.induce X1).Reachable ⟨x, hx⟩ ⟨b, BX b hb⟩ := by
    intro x hx
    rcases hx with hxW | hxS
    · obtain ⟨s, hs, r⟩ := hWreach x hxW
      obtain ⟨a, ha, b, hb, r1, r2⟩ := reachS s hs
      exact ⟨a, ha, b, hb, r.trans r1, r.trans r2⟩
    · exact reachS x hxS
  refine ⟨X1, X2, L.A i, L.B i, A2, B2, disjoint_compl_right, Set.union_compl_self _, hAi, hBi,
    ⟨α0, hα0⟩, ⟨β0, hβ0⟩, (hS i).1, ?_, AX, BX, fun v hv => hv.1, fun v hv => hv.1, ?_, ?_, ?_,
    ?_, ?_⟩
  · -- A2, B2 disjoint
    rw [Set.disjoint_left]
    rintro v ⟨hvX, a, ha, hva⟩ ⟨-, b, hb, hvb⟩
    rcases cases2 v hvX with h | ⟨j, hj⟩
    · exact h a (AX a ha) hva.symm
    · rcases typ j v hj with ⟨-, h2⟩ | ⟨-, h2⟩
      · exact h2 b (BX b hb) (fun h => Set.disjoint_left.1 (hS i).1 h hb) hvb.symm
      · exact h2 a (AX a ha) (fun h => Set.disjoint_left.1 (hS i).1 ha h) hva.symm
  · -- adjacency
    intro u hu v hv
    constructor
    · intro huv
      rcases cases2 v hv with h | ⟨j, hj⟩
      · exact absurd huv (h u hu)
      · rcases typ j v hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · by_cases hua : u ∈ L.A i
          · exact Or.inl ⟨hua, hv, u, hua, huv.symm⟩
          · exact absurd huv (h2 u hu hua)
        · by_cases hub : u ∈ L.B i
          · exact Or.inr ⟨hub, hv, u, hub, huv.symm⟩
          · exact absurd huv (h2 u hu hub)
    · rintro (⟨hua, -, a, ha, hva⟩ | ⟨hub, -, b, hb, hvb⟩)
      · rcases cases2 v hv with h | ⟨j, hj⟩
        · exact absurd hva.symm (h a (AX a ha))
        · rcases typ j v hj with ⟨h1, -⟩ | ⟨-, h2⟩
          · exact (h1 u hua).symm
          · exact absurd hva.symm (h2 a (AX a ha) (fun h => Set.disjoint_left.1 (hS i).1 ha h))
      · rcases cases2 v hv with h | ⟨j, hj⟩
        · exact absurd hvb.symm (h b (BX b hb))
        · rcases typ j v hj with ⟨-, h2⟩ | ⟨h1, -⟩
          · exact absurd hvb.symm (h2 b (BX b hb) (fun h => Set.disjoint_left.1 (hS i).1 h hb))
          · exact (h1 u hub).symm
  · -- components of X1
    intro C hC
    obtain ⟨x, hx⟩ := hC.1
    have hxX := hC.2.1 hx
    obtain ⟨a, ha, b, hb, r1, r2⟩ := reach1 x hxX
    exact ⟨⟨a, S9Bc_mem_of_reach (S9Bc_comp_closed hC) hxX _ r1 hx, ha⟩,
      ⟨b, S9Bc_mem_of_reach (S9Bc_comp_closed hC) hxX _ r2 hx, hb⟩⟩
  · -- components of X2
    intro C hC
    obtain ⟨x, hx⟩ := hC.1
    have hxX : x ∉ X1 := hC.2.1 hx
    obtain ⟨r1, r2⟩ := hub x hxX
    exact ⟨⟨α0, S9Bc_mem_of_reach (S9Bc_comp_closed hC) hxX _ r1 hx, hα0⟩,
      ⟨β0, S9Bc_mem_of_reach (S9Bc_comp_closed hC) hxX _ r2 hx, hβ0⟩⟩
  · -- odd path clause for X1
    intro p a b hA hB hp hpX ha hb
    have hbig' : W.Nonempty ∨ (L.C i).Nonempty := by
      rcases hbig with h | h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd (hA ▸ Set.subsingleton_singleton) h
      · exact absurd (hB ▸ Set.subsingleton_singleton) h
    have haS : a ∈ L.stripVerts i := Or.inl (Or.inl (hA ▸ rfl))
    have hbS : b ∈ L.stripVerts i := Or.inr (hB ▸ rfl)
    have hSp : ∀ v ∈ L.stripVerts i, v ∈ p := by
      intro v hv
      have : v ∈ {v | v ∈ p} := hpX ▸ (Or.inr hv : v ∈ X1)
      exact this
    -- a reaches b inside V(S_i)
    have hrab : (G.induce (L.stripVerts i)).Reachable ⟨a, haS⟩ ⟨b, hbS⟩ := by
      obtain ⟨q, hq, haq⟩ := S9Bs_rung_through (hS i) haS
      obtain ⟨a', b', -, hb', -, hb'q, -, -⟩ := S9Bs_rung_ends hq
      have : b' = b := by rw [hB] at hb'; exact hb'
      subst this
      exact S9Bc_path_reach hq.1 (fun u hu => S9Bk_rung_mem hq hu) haq hb'q
    have hpS := S9Bc_path_full hp ha hb hSp haS hbS hrab
    have hW0 : ∀ w, w ∉ W := by
      intro w hw
      have : w ∈ {v | v ∈ p} := hpX ▸ (Or.inl hw : w ∈ X1)
      exact hWV w hw (S9Bs_mem_verts_strip (hpS w this))
    have hC : (L.C i).Nonempty := hbig'.resolve_left (fun ⟨w, hw⟩ => hW0 w hw)
    have hrung : IsRung G (L.A i) (L.C i) (L.B i) p := by
      refine ⟨hp, a, b, ha, hb, ?_, ?_, ?_⟩
      · intro v _; rw [hA]; exact Iff.rfl
      · intro v _; rw [hB]; exact Iff.rfl
      · intro v hv hva hvb
        rcases hpS v hv with (h | h) | h
        · rw [hA] at h; exact absurd h hva
        · exact h
        · rw [hB] at h; exact absurd h hvb
    have hodd := hrS i p hrung
    refine ⟨?_, hodd⟩
    by_contra hlt
    have h1 : p.length - 1 = 1 := by obtain ⟨k, hk⟩ := hodd; omega
    obtain ⟨c, hc⟩ := hC
    have hcp : c ∈ p := hSp c (Or.inl (Or.inr hc))
    have hl2 : p.length = 2 := by have := List.length_pos_of_mem hcp; omega
    rcases S9Bs_rung2 hrung hl2 hcp with h | h
    · exact Set.disjoint_left.1 (hS i).2.1 h hc
    · exact Set.disjoint_left.1 (hS i).2.2.1 h hc
  · -- odd path clause for X2: A2 is not a singleton
    intro p a b hA _ _ _ _ _
    exfalso
    have e0 : α0 = a := by rw [hA] at hα0; exact hα0
    have e1 : α1 = a := by rw [hA] at hα1; exact hα1
    exact Set.disjoint_left.1 (hdT _ _ h01) hα0T (e0.trans e1.symm ▸ hα1T)

theorem S9Bf_main {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : IsBerge G)
    (hEnl : ¬ EnlargementAppears (⊤ : SimpleGraph (Fin 4)) G ∧
      ¬ EnlargementAppears (⊤ : SimpleGraph (Fin 4)) Gᶜ)
    (hOv : ¬ HasOvershadowedAppearance (⊤ : SimpleGraph (Fin 4)) G ∧
      ¬ HasOvershadowedAppearance (⊤ : SimpleGraph (Fin 4)) Gᶜ)
    (L : Striation V) (hL : IsMaximalStriation G L)
    (hN : ∀ f, f ∉ L.verts → ¬ ResolvesStriation G L {v | v ∈ L.verts ∧ G.Adj f v})
    (hM : ∀ f, f ∉ L.verts → ∀ t ∈ L.allAntistripVerts, ¬ G.Adj f t)
    (f₀ : V) (hf₀ : f₀ ∉ L.verts) :
    AdmitsBalancedSkewPartition G ∨ IsProperTwoJoin G := by
  classical
  have hL1 := hL.1
  obtain ⟨hS, hT, hdS, hdT, hdST, hrS, hrT, hm, hn, hantiS, hcompT, hpar, -, -⟩ := hL1
  set O : Set V := {v | v ∉ L.verts} with hO
  have loc : ∀ f ∈ O, IsLocalForStriation G L {v | v ∈ L.verts ∧ G.Adj f v} := fun f hf =>
    (StrongPerfectGraph.DoubleSplit.maximal_striation_vertex G hG hEnl hOv L hL f hf).resolve_right
      (hN f hf)
  let cls : V → Set V := fun r => S9Bc_cls G O r
  let att : V → Set V := fun r => attachments G L.verts (cls r)
  have attloc : ∀ r ∈ O, IsLocalForStriation G L (att r) := by
    intro r hr
    apply StrongPerfectGraph.DoubleSplit.maximal_striation_connected G hG hEnl hOv L hL (cls r)
    · rw [Set.disjoint_left]; intro v hv hvV; exact (S9Bc_cls_sub hv) hvV
    · exact S9Bc_cls_conn
    · intro f hf; exact loc f (S9Bc_cls_sub hf)
  have att_eq : ∀ r y, y ∈ cls r → att y = att r := by
    intro r y hy
    show attachments G L.verts (S9Bc_cls G O y) = attachments G L.verts (S9Bc_cls G O r)
    rw [S9Bc_cls_eq hy]
  have cls_eq : ∀ r y, y ∈ cls r → cls y = cls r := fun r y hy => S9Bc_cls_eq hy
  -- attachments lie in strips
  have att_strip : ∀ r, ∀ b ∈ att r, ∃ k, b ∈ L.stripVerts k := by
    intro r b ⟨hbV, f, hf, hbf⟩
    rcases S9Bs_verts_cases hbV with h | ⟨j, hj⟩
    · exact h
    · exact absurd hbf.symm (hM f (S9Bc_cls_sub hf) b (Set.mem_iUnion.2 ⟨j, hj⟩))
  have att_one : ∀ r ∈ O, ∀ k k', ∀ b ∈ att r, b ∈ L.stripVerts k → ∀ b' ∈ att r,
      b' ∈ L.stripVerts k' → k = k' := fun r hr k k' b hb hbk b' hb' hbk' =>
    (attloc r hr).2.1 k k' ⟨b, hb, hbk⟩ ⟨b', hb', hbk'⟩
  have i0 : (0 : ℕ) < L.m := by omega
  have i1 : (1 : ℕ) < L.m := by omega
  -- Case A: a component of O without attachments
  by_cases hA : ∃ r ∈ O, att r = ∅
  · left
    obtain ⟨r, hr, hatt⟩ := hA
    obtain ⟨P, hP⟩ := S9Bk_rung_exists (hS ⟨0, i0⟩)
    have hPl := S9Bk_rung_len hP (hS ⟨0, i0⟩).1
    have hadj := (hP.1.2.2 ⟨0, by omega⟩ ⟨1, by omega⟩).2 (Or.inl rfl)
    simp only [List.get_eq_getElem] at hadj
    set p := P[0]'(by omega) with hp
    set q := P[1]'(by omega) with hq
    have hpS : p ∈ L.stripVerts ⟨0, i0⟩ := S9Bk_rung_mem hP (List.getElem_mem _)
    have hqS : q ∈ L.stripVerts ⟨0, i0⟩ := S9Bk_rung_mem hP (List.getElem_mem _)
    have hpq : p ≠ q := G.ne_of_adj hadj
    set B : Set V := {p, q} with hB
    obtain ⟨s1, hs1⟩ := (hS ⟨1, i1⟩).2.2.2.1
    have hs1S : s1 ∈ L.stripVerts ⟨1, i1⟩ := Or.inl (Or.inl hs1)
    have h01 : (⟨0, i0⟩ : Fin L.m) ≠ ⟨1, i1⟩ := by simp [Fin.ext_iff]
    have hs1B : s1 ∉ B := by
      rintro (h | h)
      · exact Set.disjoint_left.1 (hdS _ _ h01) hpS (h ▸ hs1S)
      · exact Set.disjoint_left.1 (hdS _ _ h01) hqS (h ▸ hs1S)
    have hclsB : ∀ v ∈ cls r, v ∉ B := by
      intro v hv hvB
      have hvO : v ∉ L.verts := S9Bc_cls_sub hv
      rcases hvB with h | h
      · exact hvO (h ▸ S9Bs_mem_verts_strip hpS)
      · exact hvO (h ▸ S9Bs_mem_verts_strip hqS)
    have hcl : ∀ a ∈ cls r, ∀ b ∈ Bᶜ, G.Adj a b → b ∈ cls r := by
      intro a ha b _ hab
      by_cases hbV : b ∈ L.verts
      · have : b ∈ att r := ⟨hbV, a, ha, hab.symm⟩
        rw [hatt] at this; exact absurd this (Set.notMem_empty b)
      · exact S9Bc_cls_closed a ha b hbV hab
    have hrcls : r ∈ cls r := S9Bc_cls_self hr
    have hskew : IsSkewPartition G Bᶜ B := by
      refine ⟨disjoint_compl_left, Set.compl_union_self B, ?_, ?_⟩
      · exact S9Bc_not_conn (X := Bᶜ) (P := cls r) (hclsB r hrcls) hs1B hrcls
          (fun h => (S9Bc_cls_sub h) (S9Bs_mem_verts_strip hs1S)) hcl
      · refine S9Bc_not_conn (X := B) (P := {p}) (u := p) (v := q) (Or.inl rfl) (Or.inr rfl) rfl
          (fun h => hpq (h.symm)) ?_
        intro a ha b hb hab
        rw [Set.mem_singleton_iff] at ha; subst ha
        rcases hb with h | h
        · exact h
        · rw [h] at hab; exact absurd hadj hab.2
    have hloose : SPGT.IsLoose G Bᶜ B := by
      left
      refine ⟨p, Or.inl rfl, cls r, S9Bc_comp ⟨r, hrcls⟩ hclsB S9Bc_cls_conn hcl, ?_⟩
      intro c hc hpc
      have : p ∈ att r := ⟨S9Bs_mem_verts_strip hpS, c, hc, hpc⟩
      rw [hatt] at this; exact absurd this (Set.notMem_empty p)
    exact SPGT.Tools.lemma_4_2 G hG Bᶜ B hskew hloose
  simp only [not_exists, not_and] at hA
  have hattne : ∀ r ∈ O, (att r).Nonempty := fun r hr =>
    Set.nonempty_iff_ne_empty.2 (hA r hr)
  -- the strip of f₀
  obtain ⟨s₀, hs₀⟩ := hattne f₀ hf₀
  obtain ⟨i, hs₀i⟩ := att_strip f₀ s₀ hs₀
  -- attachments of the component of f₀ lie in V(S_i)
  have att_i : ∀ r ∈ O, (att r ∩ L.stripVerts i).Nonempty → ∀ b ∈ att r, b ∈ L.stripVerts i := by
    intro r hr ⟨b0, hb0, hb0i⟩ b hb
    obtain ⟨k, hk⟩ := att_strip r b hb
    have := att_one r hr k i b hb hk b0 hb0 hb0i
    subst this; exact hk
  obtain ⟨k₁, hk₁⟩ : ∃ k : Fin L.m, k ≠ i := by
    by_cases h0 : i.val = 0
    · exact ⟨⟨1, i1⟩, fun e => by rw [← e] at h0; simp at h0⟩
    · exact ⟨⟨0, i0⟩, fun e => by rw [← e] at h0; simp at h0⟩
  have hfi : (att f₀ ∩ L.stripVerts i).Nonempty := ⟨s₀, hs₀, hs₀i⟩
  by_cases hZ : ∃ j, (L.Z j).Nonempty
  · left
    obtain ⟨j, z, hz⟩ := hZ
    -- all rungs have length one
    have hshort := SPGT.S9B.rungs_or_antirungs_short G hG L hL.1
    have hC : ∀ k, L.C k = ∅ := by
      rcases hshort with h | h
      · exact fun k => S9Bs_C_empty (hS k) (h k)
      · have := S9Bs_C_empty (hT j) (h j); rw [this] at hz; exact absurd hz (Set.notMem_empty z)
    have hzT : z ∈ L.antistripVerts j := Or.inl (Or.inr hz)
    have hzc : ∀ s ∈ L.stripVerts i, G.Adj z s := by
      intro s hs
      rcases hs with (h | h) | h
      · rcases hpar i j with ⟨h1, -, -, -⟩ | ⟨h1, -, -, -⟩ <;> exact (h1 s h z (Or.inr hz)).symm
      · rw [hC i] at h; exact absurd h (Set.notMem_empty s)
      · rcases hpar i j with ⟨-, h2, -, -⟩ | ⟨-, h2, -, -⟩ <;> exact (h2 s h z (Or.inr hz)).symm
    set B : Set V := L.stripVerts i ∪ {z} with hB
    have hzS : z ∉ L.stripVerts i := fun h => Set.disjoint_left.1 (hdST i j) h hzT
    obtain ⟨s1, hs1⟩ := (hS k₁).2.2.2.1
    have hs1S : s1 ∈ L.stripVerts k₁ := Or.inl (Or.inl hs1)
    have hs1B : s1 ∉ B := by
      rintro (h | h)
      · exact Set.disjoint_left.1 (hdS _ _ hk₁) hs1S h
      · rw [Set.mem_singleton_iff] at h; subst h
        exact Set.disjoint_left.1 (hdST k₁ j) hs1S hzT
    have hclsB : ∀ v ∈ cls f₀, v ∉ B := by
      intro v hv hvB
      have hvO : v ∉ L.verts := S9Bc_cls_sub hv
      rcases hvB with h | h
      · exact hvO (S9Bs_mem_verts_strip h)
      · rw [Set.mem_singleton_iff] at h; exact hvO (h ▸ S9Bs_mem_verts_anti hzT)
    have hcl : ∀ a ∈ cls f₀, ∀ b ∈ Bᶜ, G.Adj a b → b ∈ cls f₀ := by
      intro a ha b hb hab
      by_cases hbV : b ∈ L.verts
      · exact absurd (Or.inl (att_i f₀ hf₀ hfi b ⟨hbV, a, ha, hab.symm⟩)) hb
      · exact S9Bc_cls_closed a ha b hbV hab
    have hrcls : f₀ ∈ cls f₀ := S9Bc_cls_self hf₀
    obtain ⟨a1, ha1⟩ := (hS i).2.2.2.1
    have ha1S : a1 ∈ L.stripVerts i := Or.inl (Or.inl ha1)
    have hzno : ∀ b ∈ B, ¬ Gᶜ.Adj z b := by
      intro b hb hzb
      rcases hb with h | h
      · exact hzb.2 (hzc b h)
      · rw [Set.mem_singleton_iff] at h; subst h; exact hzb.1 rfl
    have hskew : IsSkewPartition G Bᶜ B := by
      refine ⟨disjoint_compl_left, Set.compl_union_self B, ?_, ?_⟩
      · exact S9Bc_not_conn (X := Bᶜ) (P := cls f₀) (hclsB f₀ hrcls) hs1B hrcls
          (fun h => (S9Bc_cls_sub h) (S9Bs_mem_verts_strip hs1S)) hcl
      · refine S9Bc_not_conn (X := B) (P := {z}) (u := z) (v := a1) (Or.inr rfl) (Or.inl ha1S) rfl
          (fun h => hzS (by rw [Set.mem_singleton_iff] at h; exact h ▸ ha1S)) ?_
        intro a ha b hb hab
        rw [Set.mem_singleton_iff] at ha; subst ha
        exact absurd hab (hzno b hb)
    exact SPGT.Tools.lemma_4_1 G hG Bᶜ B hskew
      (Or.inr ⟨z, S9Bc_singleton_comp (Or.inr rfl) hzno⟩)
  · right
    simp only [not_exists, Set.not_nonempty_iff_eq_empty] at hZ
    set W : Set V := {w | w ∈ O ∧ (att w ∩ L.stripVerts i).Nonempty} with hW
    have clsW : ∀ w ∈ W, cls w ⊆ W := by
      intro w hw y hy
      exact ⟨S9Bc_cls_sub hy, by rw [att_eq w y hy]; exact hw.2⟩
    have clsnW : ∀ v, v ∉ W → v ∈ O → ∀ y ∈ cls v, y ∉ W := by
      intro v hv hvO y hy hyW
      apply hv
      refine ⟨hvO, ?_⟩
      have := hyW.2
      rw [att_eq v y hy] at this
      exact this
    apply S9Bj_twojoin G L hL.1 hZ i W
    · exact fun w hw => hw.1
    · intro w hw v hwv
      by_cases hvV : v ∈ L.verts
      · exact Or.inr (att_i w hw.1 hw.2 v ⟨hvV, w, S9Bc_cls_self hw.1, hwv.symm⟩)
      · exact Or.inl (clsW w hw (S9Bc_cls_closed w (S9Bc_cls_self hw.1) v hvV hwv))
    · intro w hw
      obtain ⟨s, ⟨hsV, f, hf, hsf⟩, hsi⟩ := hw.2
      have r1 := S9Bc_reach_mono (Y := W ∪ L.stripVerts i)
        (fun y hy => Or.inl (clsW w hw hy)) (S9Bc_cls_self hw.1) hf
        (S9Bc_cls_conn w (S9Bc_cls_self hw.1) f hf)
      exact ⟨s, hsi, r1.trans (S9Bc_adj_reach _ _ hsf.symm)⟩
    · intro v hvV hvW s hs hvs
      exact hvW ⟨hvV, s, ⟨S9Bs_mem_verts_strip hs, v, S9Bc_cls_self hvV, hvs.symm⟩, hs⟩
    · intro v hv hvV
      have hvW : v ∉ W := fun h => hv (Or.inl h)
      obtain ⟨s, hsV, f, hf, hsf⟩ := hattne v hvV
      have hsX : s ∉ W ∪ L.stripVerts i := by
        rintro (h | h)
        · exact h.1 hsV
        · exact hvW ⟨hvV, s, ⟨hsV, f, hf, hsf⟩, h⟩
      have hclsX : cls v ⊆ (W ∪ L.stripVerts i)ᶜ := by
        intro y hy hyX
        rcases hyX with h | h
        · exact clsnW v hvW hvV y hy h
        · exact (S9Bc_cls_sub hy) (S9Bs_mem_verts_strip h)
      have r1 := S9Bc_reach_mono hclsX (S9Bc_cls_self hvV) hf
        (S9Bc_cls_conn v (S9Bc_cls_self hvV) f hf)
      exact ⟨s, hsX, hsV, r1.trans (S9Bc_adj_reach _ _ hsf.symm)⟩
    · exact Or.inl ⟨f₀, hf₀, hfi⟩

theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : IsBerge G)
    (hEnl : ¬ EnlargementAppears (⊤ : SimpleGraph (Fin 4)) G ∧
      ¬ EnlargementAppears (⊤ : SimpleGraph (Fin 4)) Gᶜ)
    (hOv : ¬ HasOvershadowedAppearance (⊤ : SimpleGraph (Fin 4)) G ∧
      ¬ HasOvershadowedAppearance (⊤ : SimpleGraph (Fin 4)) Gᶜ)
    (L : Striation V) (hL : IsMaximalStriation G L)
    (hN : ∀ f, f ∉ L.verts → ¬ ResolvesStriation G L {v | v ∈ L.verts ∧ G.Adj f v})
    (hM : ∀ f, f ∉ L.verts → ∀ t ∈ L.allAntistripVerts, ¬ G.Adj f t)
    (f₀ : V) (hf₀ : f₀ ∉ L.verts) :
    AdmitsBalancedSkewPartition G ∨ IsProperTwoJoin G :=
  S9Bf_main G hG hEnl hOv L hL hN hM f₀ hf₀
