-- Prove2me | solution 1 for MetricTSPSublinear.mst_union_le
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:41:51.4544+00:00
-- url     : https://prove2.me/submissions/8ba6a6b9-57cf-427a-8a3f-ef006f1f3c1b

import Definitions.hex_f9.hex_f2.Def_DoublingMST_IsMetric
import Definitions.hex_cf.hex_86.Def_DoublingMST_mstWeight
import Theorems.hex_3b.hex_3e.Thm_CombOpt_SpanningTree_isSpanningTree_iff_card

open CombOpt.SpanningTree

namespace MstUnionAux

def wappend {V E : Type*} {G : CombOpt.SpanningTree.Graph V E} : {u v w : V} → G.Walk u v → G.Walk v w → G.Walk u w
  | _, _, _, .nil _, q => q
  | _, _, _, .cons e h p, q => .cons e h (wappend p q)

theorem wappend_edges {V E : Type*} {G : CombOpt.SpanningTree.Graph V E} : {u v w : V} → (p : G.Walk u v) →
    (q : G.Walk v w) → (wappend p q).edges = p.edges ++ q.edges
  | _, _, _, .nil _, q => rfl
  | _, _, _, .cons e h p, q => by
    show e :: (wappend p q).edges = e :: (p.edges ++ q.edges)
    rw [wappend_edges p q]

theorem walk_map {m n : ℕ} (ι : Fin m → Fin n) (T : Finset (Sym2 (Fin m))) :
    {a b : Fin m} → (p : (DoublingMST.completeGraph m).Walk a b) → (∀ e ∈ p.edges, e ∈ T) →
      ∃ q : (DoublingMST.completeGraph n).Walk (ι a) (ι b), ∀ e ∈ q.edges, e ∈ T.image (Sym2.map ι)
  | _, _, .nil _, _ => ⟨.nil _, by simp [CombOpt.SpanningTree.Graph.Walk.edges]⟩
  | _, _, .cons (u := u) (v := v) e h p, hp => by
    obtain ⟨q, hq⟩ := walk_map ι T p (fun e' he' => hp e' (by
      simp [CombOpt.SpanningTree.Graph.Walk.edges, he']))
    have he : e = s(u, v) := h
    refine ⟨.cons (Sym2.map ι e) (by show Sym2.map ι e = s(ι u, ι v); rw [he]; rfl) q, ?_⟩
    intro e' he'
    simp only [CombOpt.SpanningTree.Graph.Walk.edges, List.mem_cons] at he'
    rcases he' with rfl | h'
    · exact Finset.mem_image_of_mem _ (hp e (by simp [CombOpt.SpanningTree.Graph.Walk.edges]))
    · exact hq e' h'

theorem exists_tree (m : ℕ) (hm : 1 ≤ m) :
    ∃ T : Finset (Sym2 (Fin m)), (DoublingMST.completeGraph m).IsSpanningTree T := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  set T : Finset (Sym2 (Fin (k + 1))) := Finset.univ.image (fun i : Fin k => s(i.castSucc, i.succ))
    with hT
  have hmemT : ∀ i : Fin k, s(i.castSucc, i.succ) ∈ T :=
    fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hfrom0 : ∀ v : Fin (k + 1), ∃ q : (DoublingMST.completeGraph (k + 1)).Walk 0 v,
      ∀ e ∈ q.edges, e ∈ T := by
    intro v
    induction v using Fin.induction with
    | zero => exact ⟨CombOpt.SpanningTree.Graph.Walk.nil 0, by simp [CombOpt.SpanningTree.Graph.Walk.edges]⟩
    | succ j ih =>
      obtain ⟨q, hq⟩ := ih
      refine ⟨wappend q (CombOpt.SpanningTree.Graph.Walk.cons (G := DoublingMST.completeGraph (k + 1))
        s(j.castSucc, j.succ) rfl (CombOpt.SpanningTree.Graph.Walk.nil _)), ?_⟩
      intro e he
      rw [wappend_edges] at he
      rcases List.mem_append.mp he with h | h
      · exact hq e h
      · simp [CombOpt.SpanningTree.Graph.Walk.edges] at h; rw [h]; exact hmemT j
  have hto0 : ∀ v : Fin (k + 1), ∃ q : (DoublingMST.completeGraph (k + 1)).Walk v 0,
      ∀ e ∈ q.edges, e ∈ T := by
    intro v
    induction v using Fin.induction with
    | zero => exact ⟨CombOpt.SpanningTree.Graph.Walk.nil 0, by simp [CombOpt.SpanningTree.Graph.Walk.edges]⟩
    | succ j ih =>
      obtain ⟨q, hq⟩ := ih
      refine ⟨CombOpt.SpanningTree.Graph.Walk.cons s(j.castSucc, j.succ) Sym2.eq_swap q, ?_⟩
      intro e he
      simp only [CombOpt.SpanningTree.Graph.Walk.edges, List.mem_cons] at he
      rcases he with h | h
      · rw [h]; exact hmemT j
      · exact hq e h
  have hconn : (DoublingMST.completeGraph (k + 1)).SpanConnected T := by
    intro u v
    obtain ⟨q1, hq1⟩ := hto0 u
    obtain ⟨q2, hq2⟩ := hfrom0 v
    refine ⟨wappend q1 q2, fun e he => ?_⟩
    rw [wappend_edges] at he
    rcases List.mem_append.mp he with h | h
    · exact hq1 e h
    · exact hq2 e h
  have hTcard : (T.card : ℤ) = Fintype.card (Fin (k + 1)) - 1 := by
    rw [hT, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
    · push_cast; ring
    · intro i j hij
      simp only at hij
      rcases Sym2.eq_iff.mp hij with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact Fin.castSucc_injective k h1
      · have := congrArg Fin.val h1
        have := congrArg Fin.val h2
        simp at *; omega
  exact ⟨T, (isSpanningTree_iff_card _ T hconn).mpr hTcard⟩

end MstUnionAux

open MstUnionAux in
theorem solution {n m₁ m₂ : ℕ} (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d)
    (ι₁ : Fin m₁ → Fin n) (ι₂ : Fin m₂ → Fin n) (hι₁ : Function.Injective ι₁)
    (hι₂ : Function.Injective ι₂) (hdisj : ∀ i j, ι₁ i ≠ ι₂ j)
    (hcov : ∀ u, (∃ j, ι₁ j = u) ∨ (∃ j, ι₂ j = u)) (a : Fin m₁) (b : Fin m₂) :
    DoublingMST.mstWeight d ≤ DoublingMST.mstWeight (fun i j => d (ι₁ i) (ι₁ j)) +
      DoublingMST.mstWeight (fun i j => d (ι₂ i) (ι₂ j)) + d (ι₁ a) (ι₂ b) := by
  classical
  have hm1 : 1 ≤ m₁ := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt)
  have hm2 : 1 ≤ m₂ := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) b.isLt)
  haveI : Nonempty (Fin n) := ⟨ι₁ a⟩
  haveI : Nonempty (Fin m₁) := ⟨a⟩
  haveI : Nonempty (Fin m₂) := ⟨b⟩
  have hnn : ∀ u v, 0 ≤ d u v := by
    intro u v
    have h := hd.2.2 u v u
    rw [(hd.1 u u).2 rfl, hd.2.1 v u] at h
    linarith
  have hcmk : ∀ u v, DoublingMST.edgeCost d s(u, v) = d u v := by
    intro u v
    show min (d u v) (d v u) = d u v
    rw [hd.2.1 v u, min_self]
  have hc0 : ∀ e, 0 ≤ DoublingMST.edgeCost d e := by
    intro e
    induction e with
    | _ x y => rw [hcmk]; exact hnn x y
  have hncard : n = m₁ + m₂ := by
    have h1 : (Finset.univ : Finset (Fin n)) = Finset.univ.image ι₁ ∪ Finset.univ.image ι₂ := by
      ext u
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, true_and, true_iff]
      exact hcov u
    have h2 : Disjoint (Finset.univ.image ι₁) (Finset.univ.image ι₂) := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu1
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hu2
      exact hdisj i j hj.symm
    have := congrArg Finset.card h1
    rw [Finset.card_union_of_disjoint h2, Finset.card_image_of_injective _ hι₁,
      Finset.card_image_of_injective _ hι₂] at this
    simpa using this
  have key : ∀ T₁ : Finset (Sym2 (Fin m₁)), (DoublingMST.completeGraph m₁).IsSpanningTree T₁ →
      ∀ T₂ : Finset (Sym2 (Fin m₂)), (DoublingMST.completeGraph m₂).IsSpanningTree T₂ →
      DoublingMST.mstWeight d ≤ DoublingMST.treeWeight (fun i j => d (ι₁ i) (ι₁ j)) T₁ +
        DoublingMST.treeWeight (fun i j => d (ι₂ i) (ι₂ j)) T₂ + d (ι₁ a) (ι₂ b) := by
    intro T₁ hT₁ T₂ hT₂
    set E₁ := T₁.image (Sym2.map ι₁) with hE₁
    set E₂ := T₂.image (Sym2.map ι₂) with hE₂
    set e₀ : Sym2 (Fin n) := s(ι₁ a, ι₂ b) with he₀
    have hd12 : Disjoint E₁ E₂ := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp he1
      obtain ⟨y, _, hy⟩ := Finset.mem_image.mp he2
      induction x with
      | _ p q =>
        induction y with
        | _ p' q' =>
          rw [Sym2.map_mk, Sym2.map_mk] at hy
          rcases Sym2.eq_iff.mp hy with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hdisj _ _ h1.symm
          · exact hdisj _ _ h1.symm
    have h0E : e₀ ∉ E₁ ∪ E₂ := by
      intro h
      rcases Finset.mem_union.mp h with h | h
      · obtain ⟨x, _, hx⟩ := Finset.mem_image.mp h
        induction x with
        | _ p q =>
          rw [Sym2.map_mk, he₀] at hx
          rcases Sym2.eq_iff.mp hx with ⟨_, h2⟩ | ⟨h2, _⟩
          · exact hdisj _ _ h2
          · exact hdisj _ _ h2
      · obtain ⟨y, _, hy⟩ := Finset.mem_image.mp h
        induction y with
        | _ p q =>
          rw [Sym2.map_mk, he₀] at hy
          rcases Sym2.eq_iff.mp hy with ⟨h1, _⟩ | ⟨_, h1⟩
          · exact hdisj _ _ h1.symm
          · exact hdisj _ _ h1.symm
    set F := insert e₀ (E₁ ∪ E₂) with hF
    have hc1 := (isSpanningTree_iff_card _ T₁ hT₁.1).mp hT₁
    have hc2 := (isSpanningTree_iff_card _ T₂ hT₂.1).mp hT₂
    rw [Fintype.card_fin] at hc1 hc2
    have hcard : (F.card : ℤ) = Fintype.card (Fin n) - 1 := by
      rw [hF, Finset.card_insert_of_notMem h0E, Finset.card_union_of_disjoint hd12, hE₁, hE₂,
        Finset.card_image_of_injective _ (Sym2.map.injective hι₁),
        Finset.card_image_of_injective _ (Sym2.map.injective hι₂), Fintype.card_fin, hncard]
      push_cast
      rw [hc1, hc2]; ring
    have hsub1 : ∀ e ∈ E₁, e ∈ F := fun e he => Finset.mem_insert_of_mem (Finset.mem_union_left _ he)
    have hsub2 : ∀ e ∈ E₂, e ∈ F := fun e he => Finset.mem_insert_of_mem (Finset.mem_union_right _ he)
    have he0F : e₀ ∈ F := Finset.mem_insert_self _ _
    have to_hub : ∀ u, ∃ q : (DoublingMST.completeGraph n).Walk u (ι₁ a), ∀ e ∈ q.edges, e ∈ F := by
      intro u
      rcases hcov u with ⟨x, rfl⟩ | ⟨y, rfl⟩
      · obtain ⟨p, hp⟩ := hT₁.1 x a
        obtain ⟨q, hq⟩ := walk_map ι₁ T₁ p hp
        exact ⟨q, fun e he => hsub1 e (hq e he)⟩
      · obtain ⟨p, hp⟩ := hT₂.1 y b
        obtain ⟨q, hq⟩ := walk_map ι₂ T₂ p hp
        refine ⟨wappend q (.cons e₀ Sym2.eq_swap (.nil _)), fun e he => ?_⟩
        rw [wappend_edges] at he
        rcases List.mem_append.mp he with h | h
        · exact hsub2 e (hq e h)
        · simp [CombOpt.SpanningTree.Graph.Walk.edges] at h; rw [h]; exact he0F
    have from_hub : ∀ u, ∃ q : (DoublingMST.completeGraph n).Walk (ι₁ a) u, ∀ e ∈ q.edges, e ∈ F := by
      intro u
      rcases hcov u with ⟨x, rfl⟩ | ⟨y, rfl⟩
      · obtain ⟨p, hp⟩ := hT₁.1 a x
        obtain ⟨q, hq⟩ := walk_map ι₁ T₁ p hp
        exact ⟨q, fun e he => hsub1 e (hq e he)⟩
      · obtain ⟨p, hp⟩ := hT₂.1 b y
        obtain ⟨q, hq⟩ := walk_map ι₂ T₂ p hp
        refine ⟨.cons e₀ rfl q, fun e he => ?_⟩
        simp only [CombOpt.SpanningTree.Graph.Walk.edges, List.mem_cons] at he
        rcases he with h | h
        · rw [h]; exact he0F
        · exact hsub2 e (hq e h)
    have hconn : (DoublingMST.completeGraph n).SpanConnected F := by
      intro u v
      obtain ⟨q1, hq1⟩ := to_hub u
      obtain ⟨q2, hq2⟩ := from_hub v
      refine ⟨wappend q1 q2, fun e he => ?_⟩
      rw [wappend_edges] at he
      rcases List.mem_append.mp he with h | h
      · exact hq1 e h
      · exact hq2 e h
    have hsp : (DoublingMST.completeGraph n).IsSpanningTree F :=
      (isSpanningTree_iff_card _ _ hconn).mpr hcard
    have hw : DoublingMST.treeWeight d F = DoublingMST.treeWeight (fun i j => d (ι₁ i) (ι₁ j)) T₁ +
        DoublingMST.treeWeight (fun i j => d (ι₂ i) (ι₂ j)) T₂ + d (ι₁ a) (ι₂ b) := by
      unfold DoublingMST.treeWeight
      rw [hF, Finset.sum_insert h0E, Finset.sum_union hd12, hE₁, hE₂,
        Finset.sum_image (fun x _ y _ h => Sym2.map.injective hι₁ h),
        Finset.sum_image (fun x _ y _ h => Sym2.map.injective hι₂ h), he₀, hcmk]
      have e1 : ∀ e : Sym2 (Fin m₁), DoublingMST.edgeCost d (Sym2.map ι₁ e) =
          DoublingMST.edgeCost (fun i j => d (ι₁ i) (ι₁ j)) e := by
        intro e; induction e with | _ p q => rfl
      have e2 : ∀ e : Sym2 (Fin m₂), DoublingMST.edgeCost d (Sym2.map ι₂ e) =
          DoublingMST.edgeCost (fun i j => d (ι₂ i) (ι₂ j)) e := by
        intro e; induction e with | _ p q => rfl
      simp only [e1, e2]
      ring
    rw [← hw]
    refine csInf_le ⟨0, ?_⟩ ⟨_, hsp, rfl⟩
    rintro w ⟨T', _, rfl⟩
    exact Finset.sum_nonneg (fun e _ => hc0 e)
  obtain ⟨T₁, hT₁⟩ := exists_tree m₁ hm1
  obtain ⟨T₂, hT₂⟩ := exists_tree m₂ hm2
  have step : ∀ T₂ : Finset (Sym2 (Fin m₂)), (DoublingMST.completeGraph m₂).IsSpanningTree T₂ →
      DoublingMST.mstWeight d - DoublingMST.treeWeight (fun i j => d (ι₂ i) (ι₂ j)) T₂ - d (ι₁ a) (ι₂ b) ≤
        DoublingMST.mstWeight (fun i j => d (ι₁ i) (ι₁ j)) := by
    intro T₂ hT₂
    conv_rhs => unfold DoublingMST.mstWeight
    refine le_csInf ⟨_, T₁, hT₁, rfl⟩ ?_
    rintro w ⟨T, hT, rfl⟩
    have := key T hT T₂ hT₂
    linarith
  have : DoublingMST.mstWeight d - DoublingMST.mstWeight (fun i j => d (ι₁ i) (ι₁ j)) - d (ι₁ a) (ι₂ b) ≤
      DoublingMST.mstWeight (fun i j => d (ι₂ i) (ι₂ j)) := by
    conv_rhs => unfold DoublingMST.mstWeight
    refine le_csInf ⟨_, T₂, hT₂, rfl⟩ ?_
    rintro w ⟨T, hT, rfl⟩
    have := step T hT
    linarith
  linarith
