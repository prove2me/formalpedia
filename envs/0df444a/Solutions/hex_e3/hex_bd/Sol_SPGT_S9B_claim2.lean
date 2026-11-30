-- Prove2me | solution 1 for SPGT.S9B.claim2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:59:12.796809+00:00
-- url     : https://prove2.me/submissions/3c56c31a-4d7f-4299-af0e-bc4503f3978c

import Mathlib
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_44.hex_1a.Def_StrongPerfectGraph_Main_IsBasic
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_b7.hex_a0.Def_StrongPerfectGraph_LineGraph_Appears
import Definitions.hex_a5.hex_3a.Def_StrongPerfectGraph_LineGraph_IsOvershadowed
import Definitions.hex_9a.hex_e9.Def_StrongPerfectGraph_DoubleSplit_IsStriation
import Theorems.hex_67.hex_dd.Thm_StrongPerfectGraph_DoubleSplit_maximal_striation_vertex
import Theorems.hex_06.hex_1e.Thm_StrongPerfectGraph_DoubleSplit_maximal_striation_connected
import Theorems.hex_4b.hex_3a.Thm_SPGT_Tools_lemma_4_2

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph StrongPerfectGraph.DoubleSplit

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

theorem S9B2_main {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : IsBerge G)
    (hEnl : ¬ EnlargementAppears (⊤ : SimpleGraph (Fin 4)) G ∧
      ¬ EnlargementAppears (⊤ : SimpleGraph (Fin 4)) Gᶜ)
    (hOv : ¬ HasOvershadowedAppearance (⊤ : SimpleGraph (Fin 4)) G ∧
      ¬ HasOvershadowedAppearance (⊤ : SimpleGraph (Fin 4)) Gᶜ)
    (L : Striation V) (hL : IsMaximalStriation G L)
    (hN : ∀ f, f ∉ L.verts → ResolvesStriation G L {v | v ∈ L.verts ∧ G.Adj f v} →
      ∀ s ∈ L.allStripVerts, G.Adj f s)
    (hM : ∀ f, f ∉ L.verts → ¬ ResolvesStriation G L {v | v ∈ L.verts ∧ G.Adj f v} →
      ∀ t ∈ L.allAntistripVerts, ¬ G.Adj f t)
    (f₁ : V) (hf₁ : f₁ ∉ L.verts) (h₁ : ResolvesStriation G L {v | v ∈ L.verts ∧ G.Adj f₁ v})
    (f₂ : V) (hf₂ : f₂ ∉ L.verts) (h₂ : ¬ ResolvesStriation G L {v | v ∈ L.verts ∧ G.Adj f₂ v}) :
    AdmitsBalancedSkewPartition G := by
  classical
  obtain ⟨hS, hT, hdS, hdT, hdST, hrS, hrT, hm, hn, hantiS, hcompT, hpar, -, -⟩ := hL.1
  set Ms : Set V := {v | v ∉ L.verts ∧ ¬ ResolvesStriation G L {u | u ∈ L.verts ∧ G.Adj v u}}
    with hMs
  set Ns : Set V := {v | v ∉ L.verts ∧ ResolvesStriation G L {u | u ∈ L.verts ∧ G.Adj v u}}
    with hNs
  set K : Set V := S9Bc_cls G Ms f₂ with hK
  have hf₂M : f₂ ∈ Ms := ⟨hf₂, h₂⟩
  have hf₁N : f₁ ∈ Ns := ⟨hf₁, h₁⟩
  have attloc : IsLocalForStriation G L (attachments G L.verts K) := by
    apply StrongPerfectGraph.DoubleSplit.maximal_striation_connected G hG hEnl hOv L hL K
    · rw [Set.disjoint_left]; intro v hv hvV; exact (S9Bc_cls_sub hv).1 hvV
    · exact S9Bc_cls_conn
    · intro v hv
      exact (StrongPerfectGraph.DoubleSplit.maximal_striation_vertex G hG hEnl hOv L hL v
        (S9Bc_cls_sub hv).1).resolve_right (S9Bc_cls_sub hv).2
  -- the strip containing all attachments
  obtain ⟨i, hi⟩ : ∃ i : Fin L.m, ∀ b ∈ attachments G L.verts K, b ∈ L.stripVerts i := by
    by_cases h : ∃ b0, b0 ∈ attachments G L.verts K
    · obtain ⟨b0, hb0⟩ := h
      have hstrip : ∀ b ∈ attachments G L.verts K, ∃ k, b ∈ L.stripVerts k := by
        rintro b ⟨hbV, a, ha, hba⟩
        rcases S9Bs_verts_cases hbV with h | ⟨j, hj⟩
        · exact h
        · exact absurd hba.symm (hM a (S9Bc_cls_sub ha).1 (S9Bc_cls_sub ha).2 b
            (Set.mem_iUnion.2 ⟨j, hj⟩))
      obtain ⟨i, hb0i⟩ := hstrip b0 hb0
      refine ⟨i, fun b hb => ?_⟩
      obtain ⟨k, hk⟩ := hstrip b hb
      have := attloc.2.1 k i ⟨b, hb, hk⟩ ⟨b0, hb0, hb0i⟩
      subst this; exact hk
    · exact ⟨⟨0, by omega⟩, fun b hb => absurd ⟨b, hb⟩ h⟩
  obtain ⟨k, hk⟩ : ∃ k : Fin L.m, k ≠ i := by
    by_cases h0 : i.val = 0
    · exact ⟨⟨1, by omega⟩, fun e => by rw [← e] at h0; simp at h0⟩
    · exact ⟨⟨0, by omega⟩, fun e => by rw [← e] at h0; simp at h0⟩
  set D : Set V := S9Bc_cls Gᶜ Ns f₁ with hD
  set B : Set V := Ns ∪ L.stripVerts i with hB
  obtain ⟨t, ht⟩ := (hS k).2.2.2.1
  have htS : t ∈ L.stripVerts k := Or.inl (Or.inl ht)
  have htB : t ∉ B := by
    rintro (h | h)
    · exact h.1 (S9Bs_mem_verts_strip htS)
    · exact Set.disjoint_left.1 (hdS k i hk) htS h
  have hKB : ∀ v ∈ K, v ∉ B := by
    intro v hv hvB
    rcases hvB with h | h
    · exact (S9Bc_cls_sub hv).2 h.2
    · exact (S9Bc_cls_sub hv).1 (S9Bs_mem_verts_strip h)
  have hf₂K : f₂ ∈ K := S9Bc_cls_self hf₂M
  have hclK : ∀ a ∈ K, ∀ b ∈ Bᶜ, G.Adj a b → b ∈ K := by
    intro a ha b hb hab
    by_cases hbV : b ∈ L.verts
    · exact absurd (Or.inr (hi b ⟨hbV, a, ha, hab.symm⟩)) hb
    · by_cases hr : ResolvesStriation G L {u | u ∈ L.verts ∧ G.Adj b u}
      · exact absurd (Or.inl ⟨hbV, hr⟩) hb
      · exact S9Bc_cls_closed a ha b ⟨hbV, hr⟩ hab
  have hDB : D ⊆ B := fun v hv => Or.inl (S9Bc_cls_sub hv)
  have hclD : ∀ a ∈ D, ∀ b ∈ B, Gᶜ.Adj a b → b ∈ D := by
    intro a ha b hb hab
    rcases hb with h | h
    · exact S9Bc_cls_closed a ha b h hab
    · have haN := S9Bc_cls_sub ha
      exact absurd (hN a haN.1 haN.2 b (Set.mem_iUnion.2 ⟨i, h⟩)) hab.2
  obtain ⟨a1, ha1⟩ := (hS i).2.2.2.1
  have ha1S : a1 ∈ L.stripVerts i := Or.inl (Or.inl ha1)
  have hskew : IsSkewPartition G Bᶜ B := by
    refine ⟨disjoint_compl_left, Set.compl_union_self B, ?_, ?_⟩
    · exact S9Bc_not_conn (X := Bᶜ) (P := K) (hKB f₂ hf₂K) htB hf₂K
        (fun h => (S9Bc_cls_sub h).1 (S9Bs_mem_verts_strip htS)) hclK
    · exact S9Bc_not_conn (G := Gᶜ) (X := B) (P := D) (Or.inl hf₁N) (Or.inr ha1S)
        (S9Bc_cls_self hf₁N) (fun h => (S9Bc_cls_sub h).1 (S9Bs_mem_verts_strip ha1S)) hclD
  have hloose : SPGT.IsLoose G Bᶜ B := by
    right
    refine ⟨t, htB, D, S9Bc_comp ⟨f₁, S9Bc_cls_self hf₁N⟩ hDB S9Bc_cls_conn hclD, ?_⟩
    intro x hx
    have hxN := S9Bc_cls_sub hx
    exact (hN x hxN.1 hxN.2 t (Set.mem_iUnion.2 ⟨k, htS⟩)).symm
  exact SPGT.Tools.lemma_4_2 G hG Bᶜ B hskew hloose

theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : IsBerge G)
    (hEnl : ¬ EnlargementAppears (⊤ : SimpleGraph (Fin 4)) G ∧
      ¬ EnlargementAppears (⊤ : SimpleGraph (Fin 4)) Gᶜ)
    (hOv : ¬ HasOvershadowedAppearance (⊤ : SimpleGraph (Fin 4)) G ∧
      ¬ HasOvershadowedAppearance (⊤ : SimpleGraph (Fin 4)) Gᶜ)
    (L : Striation V) (hL : IsMaximalStriation G L)
    (hN : ∀ f, f ∉ L.verts → ResolvesStriation G L {v | v ∈ L.verts ∧ G.Adj f v} →
      ∀ s ∈ L.allStripVerts, G.Adj f s)
    (hM : ∀ f, f ∉ L.verts → ¬ ResolvesStriation G L {v | v ∈ L.verts ∧ G.Adj f v} →
      ∀ t ∈ L.allAntistripVerts, ¬ G.Adj f t)
    (f₁ : V) (hf₁ : f₁ ∉ L.verts) (h₁ : ResolvesStriation G L {v | v ∈ L.verts ∧ G.Adj f₁ v})
    (f₂ : V) (hf₂ : f₂ ∉ L.verts) (h₂ : ¬ ResolvesStriation G L {v | v ∈ L.verts ∧ G.Adj f₂ v}) :
    AdmitsBalancedSkewPartition G :=
  S9B2_main G hG hEnl hOv L hL hN hM f₁ hf₁ h₁ f₂ hf₂ h₂
