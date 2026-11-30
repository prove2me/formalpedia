-- Prove2me | solution 1 for BipartiteVRM.Competitive.Proof.pointwise
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T05:07:32.875057+00:00
-- url     : https://prove2.me/submissions/71309f5b-e2d5-4632-8a15-9f2e57e377cf

import Theorems.hex_66.hex_b7.Thm_BipartiteVRM_Competitive_Proof_stable_facts
import Theorems.hex_df.hex_31.Thm_BipartiteVRM_Competitive_Proof_walk_facts
import Theorems.hex_e7.hex_fd.Thm_BipartiteVRM_Competitive_lemma_2_1

set_option autoImplicit false

open Classical MeasureTheory
open BipartiteVRM.Competitive

namespace PWAux

theorem lastEdge_mem_pathEdges (P : List Vertex) (e : Edge) (h : lastEdge P = some e) :
    e ∈ pathEdges P := by
  unfold lastEdge at h
  unfold pathEdges
  rw [List.mem_toFinset, List.mem_filterMap]
  cases hx : (P.zip P.tail).getLast? with
  | none => simp [hx] at h
  | some x =>
    simp only [hx, Option.bind_some] at h
    exact ⟨x, List.mem_of_getLast? hx, h⟩

theorem edgeDistance_nonneg {X : Type*} [MetricSpace X] (I : Input X) (e : Edge) :
    0 ≤ edgeDistance I e := by
  unfold edgeDistance taDistance; positivity

theorem arr_le {X : Type*} [MetricSpace X] (I : Input X) (e : Edge) :
    |I.arrival (.inl e.1) - I.arrival (.inr e.2)| ≤ edgeDistance I e := by
  unfold edgeDistance taDistance
  linarith [dist_nonneg (x := I.location (.inl e.1)) (y := I.location (.inr e.2))]

noncomputable def pwTerm {X : Type*} [MetricSpace X] (I : Input X) (γ t : ℝ) (e : Edge) : ℝ :=
  (if I.arrival (.inl e.1) ≤ t ∧ t < I.arrival (.inr e.2) then (1 : ℝ) else 0) +
  (if I.arrival (.inl e.1) < t ∧ t ≤ I.arrival (.inl e.1) + (γ + 1) * OPT I then
     min 1 ((γ + 1) * edgeDistance I e / (t - I.arrival (.inl e.1))) else 0)

theorem pwTerm_second_nonneg {X : Type*} [MetricSpace X] (I : Input X) (γ t : ℝ) (hγ : 1 < γ)
    (e : Edge) :
    0 ≤ (if I.arrival (.inl e.1) < t ∧ t ≤ I.arrival (.inl e.1) + (γ + 1) * OPT I then
     min 1 ((γ + 1) * edgeDistance I e / (t - I.arrival (.inl e.1))) else 0) := by
  split_ifs with h
  · have h1 : 0 < t - I.arrival (.inl e.1) := by linarith [h.1]
    have h2 := edgeDistance_nonneg I e
    apply le_min zero_le_one
    apply div_nonneg _ h1.le
    nlinarith
  · exact le_refl 0

theorem pwTerm_first_nonneg {X : Type*} [MetricSpace X] (I : Input X) (t : ℝ) (e : Edge) :
    0 ≤ (if I.arrival (.inl e.1) ≤ t ∧ t < I.arrival (.inr e.2) then (1 : ℝ) else 0) := by
  split_ifs <;> norm_num

theorem pwTerm_nonneg {X : Type*} [MetricSpace X] (I : Input X) (γ t : ℝ) (hγ : 1 < γ)
    (e : Edge) : 0 ≤ pwTerm I γ t e := by
  unfold pwTerm
  exact add_nonneg (pwTerm_first_nonneg I t e) (pwTerm_second_nonneg I γ t hγ e)

theorem one_le {X : Type*} [MetricSpace X] (I : Input X) (γ : ℝ) (hγ : 1 < γ)
    (tie : TieRule) (Mstar : Matching) (hMstar : IsOptimal I Mstar) (t : ℝ)
    (ht : stable I γ tie t) (r : ℕ) (hr : r ∈ freeAt I γ tie t) :
    (1 : ℝ) ≤ ∑ e ∈ pathEdges (optimalPath I γ tie Mstar t r) ∩ Mstar, pwTerm I γ t e := by
  classical
  obtain ⟨hA, hB, hC, hD, hE, -⟩ := Proof.stable_facts I γ hγ tie t ht.1
  have hrF := hr
  unfold freeAt at hrF
  rw [Finset.mem_filter] at hrF
  obtain ⟨hrR, hra, hrfree⟩ := hrF
  obtain ⟨hMsM, hRs, hSs⟩ := hMstar.1
  obtain ⟨hnd, hhead, hlen, ⟨s, hlast, hterm, hsS, hsfree, hverts, p, hle, hpsM, hpP⟩, hsub,
    hchain, hends, htri, -⟩ :=
    Proof.walk_facts I.requests I.servers (stateAt I γ tie t).off Mstar hC hMsM hRs hSs r hrR
      hrfree
  have hP : optimalPath I γ tie Mstar t r =
      optimalWalk (stateAt I γ tie t).off Mstar (I.requests.card + 1) r := rfl
  rw [hP]
  set b := stateAt I γ tie t with hb
  set P := optimalWalk b.off Mstar (I.requests.card + 1) r with hPdef
  have hsatins : ∀ v, saturated b.off v → v ∈ b.inserted := by
    intro v hv
    cases v with
    | inl q =>
      simp only [saturated, Finset.mem_image] at hv
      obtain ⟨e, he, rfl⟩ := hv
      exact (hD e he).1
    | inr q =>
      simp only [saturated, Finset.mem_image] at hv
      obtain ⟨e, he, rfl⟩ := hv
      exact (hD e he).2
  have hrItem : (Sum.inl r : Vertex) ∈ I.items := by simp [Input.items, hrR]
  have hnn : ∀ e, 0 ≤ pwTerm I γ t e := pwTerm_nonneg I γ t hγ
  by_cases hs : I.arrival (.inr s) ≤ t
  · -- Case 2
    have hsItem : (Sum.inr s : Vertex) ∈ I.items := by simp [Input.items, hsS]
    have hins : ∀ v ∈ P, v ∈ b.inserted := by
      intro v hv
      rcases hverts v hv with h | h | h
      · subst h; exact hA _ hrItem hra
      · subst h; exact hA _ hsItem hs
      · exact hsatins v h
    have hAug : Augmenting b.inserted b.off r P :=
      ⟨hnd, hhead, hrfree, ⟨s, hlast, hsfree⟩, hchain _ hins, hlen⟩
    have hlt := hE r hr P hAug
    set D := edgeDistance I with hDdef
    have hsd : pathEdges P \ b.off = pathEdges P ∩ Mstar := by
      ext e
      simp only [Finset.mem_sdiff, Finset.mem_inter]
      constructor
      · rintro ⟨he, hn⟩
        refine ⟨he, ?_⟩
        have := hsub he
        simp only [Finset.mem_union, Finset.mem_sdiff] at this
        tauto
      · rintro ⟨he, hm⟩
        refine ⟨he, ?_⟩
        intro hM
        have := hsub he
        simp only [Finset.mem_union, Finset.mem_sdiff] at this
        tauto
    set Ds := ∑ e ∈ pathEdges P ∩ Mstar, D e with hDs
    set Dm := ∑ e ∈ pathEdges P ∩ b.off, D e with hDm
    have hnc : netCost D γ b.off P = γ * Ds - Dm := by
      unfold netCost; rw [hsd]
    rw [hnc] at hlt
    have hDm0 : 0 ≤ Dm := Finset.sum_nonneg (fun e _ => edgeDistance_nonneg I e)
    have hsplit : ∑ e ∈ pathEdges P, D e = Ds + Dm := by
      rw [hDs, hDm, ← hsd, ← Finset.sum_union (Finset.disjoint_sdiff_inter _ _),
        Finset.sdiff_union_inter]
    have hra' : I.arrival (.inl r) < t := lt_of_le_of_ne hra (ht.2.1 _ hrItem)
    have hγ0 : 0 < γ := by linarith
    have hDspos : t - I.arrival (.inl r) < Ds := by
      by_contra hcon
      push Not at hcon
      nlinarith
    have hDs0 : 0 < Ds := by linarith
    have hOPT : OPT I = ∑ e ∈ Mstar, D e := lemma_2_1 I Mstar hMstar
    have hDsOPT : Ds ≤ OPT I := by
      rw [hOPT]
      exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        (fun e _ _ => edgeDistance_nonneg I e)
    have hper : ∀ e ∈ pathEdges P ∩ Mstar, D e / Ds ≤ pwTerm I γ t e := by
      intro e he
      have hePe := (Finset.mem_inter.mp he).1
      have hv := (hends e hePe).1
      have hvins := hins _ hv
      obtain ⟨hvItem, hva⟩ := hB _ hvins
      have hva' : I.arrival (.inl e.1) < t := lt_of_le_of_ne hva (ht.2.1 _ hvItem)
      have htr := htri I.arrival _ hv
      have htr2 : ∑ e' ∈ pathEdges P, |I.arrival (.inl e'.1) - I.arrival (.inr e'.2)| ≤
          ∑ e' ∈ pathEdges P, D e' := Finset.sum_le_sum (fun e' _ => arr_le I e')
      have hab := le_abs_self (I.arrival (.inl r) - I.arrival (.inl e.1))
      have hage : t - I.arrival (.inl e.1) < (γ + 1) * Ds := by nlinarith
      have hDe : D e ≤ Ds := Finset.single_le_sum (fun e _ => edgeDistance_nonneg I e) he
      have hDe0 : 0 ≤ D e := edgeDistance_nonneg I e
      unfold pwTerm
      rw [if_pos (show I.arrival (.inl e.1) < t ∧ t ≤ I.arrival (.inl e.1) + (γ + 1) * OPT I by
        constructor
        · exact hva'
        · nlinarith)]
      refine le_trans ?_ (le_add_of_nonneg_left (pwTerm_first_nonneg I t e))
      apply le_min
      · rw [div_le_one hDs0]; exact hDe
      · have h1 : 0 < t - I.arrival (.inl e.1) := by linarith
        rw [div_le_div_iff₀ hDs0 h1]
        nlinarith
    calc (1 : ℝ) = ∑ e ∈ pathEdges P ∩ Mstar, D e / Ds := by
          rw [← Finset.sum_div, ← hDs, div_self hDs0.ne']
      _ ≤ _ := Finset.sum_le_sum hper
  · -- Case 1
    have hmem : (p, s) ∈ pathEdges P ∩ Mstar :=
      Finset.mem_inter.mpr ⟨lastEdge_mem_pathEdges P _ hle, hpsM⟩
    have hpa : I.arrival (.inl p) ≤ t := by
      rcases hverts _ hpP with h | h | h
      · cases h; exact hra
      · cases h
      · exact (hB _ (hsatins _ h)).2
    have h1 : (1 : ℝ) ≤ pwTerm I γ t (p, s) := by
      unfold pwTerm
      rw [if_pos ⟨hpa, lt_of_not_ge hs⟩]
      linarith [pwTerm_second_nonneg I γ t hγ (p, s)]
    exact le_trans h1 (Finset.single_le_sum (fun e _ => hnn e) hmem)

end PWAux

theorem solution {X : Type*} [MetricSpace X] (I : Input X) (γ : ℝ) (hγ : 1 < γ)
    (tie : TieRule) (Mstar : Matching) (hMstar : IsOptimal I Mstar) (t : ℝ)
    (ht : stable I γ tie t) :
    ((freeAt I γ tie t).card : ℝ) ≤ ∑ e ∈ Mstar,
      ((if I.arrival (.inl e.1) ≤ t ∧ t < I.arrival (.inr e.2) then (1 : ℝ) else 0) +
       (if I.arrival (.inl e.1) < t ∧ t ≤ I.arrival (.inl e.1) + (γ + 1) * OPT I then
          min 1 ((γ + 1) * edgeDistance I e / (t - I.arrival (.inl e.1))) else 0)) := by
  classical
  show _ ≤ ∑ e ∈ Mstar, PWAux.pwTerm I γ t e
  set F := freeAt I γ tie t with hF
  set E : ℕ → Finset Edge := fun r => pathEdges (optimalPath I γ tie Mstar t r) ∩ Mstar with hE
  have hnn : ∀ e, 0 ≤ PWAux.pwTerm I γ t e := PWAux.pwTerm_nonneg I γ t hγ
  have hdisj : (↑F : Set ℕ).PairwiseDisjoint E := by
    intro r hr r' hr' hne
    have hrF := hr
    have hrF' := hr'
    simp only [Finset.mem_coe, hF, freeAt, Finset.mem_filter] at hrF hrF'
    obtain ⟨hC⟩ : IsMatching I.requests I.servers (stateAt I γ tie t).off ∧ True :=
      ⟨(Proof.stable_facts I γ hγ tie t ht.1).2.2.1, trivial⟩
    obtain ⟨hMsM, hRs, hSs⟩ := hMstar.1
    have hW := Proof.walk_facts I.requests I.servers (stateAt I γ tie t).off Mstar hC hMsM hRs
      hSs r hrF.1 hrF.2.2
    have hd := hW.2.2.2.2.2.2.2.2 r' hrF'.1 hrF'.2.2 (Ne.symm hne)
    exact Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left hd
  calc ((F.card : ℕ) : ℝ) = ∑ r ∈ F, (1 : ℝ) := by simp
    _ ≤ ∑ r ∈ F, ∑ e ∈ E r, PWAux.pwTerm I γ t e :=
        Finset.sum_le_sum (fun r hr => PWAux.one_le I γ hγ tie Mstar hMstar t ht r hr)
    _ = ∑ e ∈ F.biUnion E, PWAux.pwTerm I γ t e := (Finset.sum_biUnion hdisj).symm
    _ ≤ ∑ e ∈ Mstar, PWAux.pwTerm I γ t e := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro e he
          obtain ⟨r, _, her⟩ := Finset.mem_biUnion.mp he
          exact (Finset.mem_inter.mp her).2
        · intro e _ _; exact hnn e
