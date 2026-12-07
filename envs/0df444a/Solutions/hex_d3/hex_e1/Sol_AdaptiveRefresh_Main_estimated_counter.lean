-- Prove2me | solution 1 for AdaptiveRefresh.Main.estimated_counter
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-07T19:29:08.587045+00:00
-- url     : https://prove2.me/submissions/e19afbf7-8ac2-4b90-999d-6d9b1592081e

import Mathlib
import Definitions.hex_d2.hex_d6.Def_AdaptiveRefresh_Main_RefreshProcess

set_option autoImplicit false
open MeasureTheory
open AdaptiveRefresh.Main

private lemma le_foldl_max (l : List ℝ) (a : ℝ) : a ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons b bs ih =>
    exact le_trans (le_max_left a b) (ih (max a b))

private lemma mem_le_foldl_max {l : List ℝ} {x a : ℝ} (hx : x ∈ l) : x ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => cases hx
  | cons b bs ih =>
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact le_trans (le_max_right a x) (le_foldl_max bs (max a x))
    · exact ih hx

private lemma degree_le_initialMaxDegree (n : ℕ) (G : Graph) (u : Fin n) :
    degree n G u ≤ initialMaxDegree n G := by
  apply mem_le_foldl_max
  exact List.mem_ofFn.mpr ⟨u, rfl⟩

private lemma pairWeights_sum_eq_incident_length (n : ℕ) (L : Graph)
    (hL : ∀ e ∈ L, e.u < n ∧ e.v < n ∧ e.u ≠ e.v ∧ e.weight = 1) (u : Fin n) :
    (∑ v : Fin n, pairWeights n L u v) = ((incident L u.val).length : ℝ) := by
  induction L with
  | nil =>
    simp [pairWeights, incident]
  | cons e es ih =>
    have he := hL e (by simp)
    have hes : ∀ f ∈ es, f.u < n ∧ f.v < n ∧ f.u ≠ f.v ∧ f.weight = 1 :=
      fun f hf => hL f (by simp [hf])
    have ih' := ih hes
    simp only [pairWeights, List.map_cons, List.sum_cons, Finset.sum_add_distrib] at ih' ⊢
    rw [ih']
    simp only [incident, List.filter_cons]
    have hstep :
        (∑ v : Fin n, if (e.u = u.val ∧ e.v = v.val) ∨ (e.v = u.val ∧ e.u = v.val) then e.weight else 0) =
          if e.u = u.val ∨ e.v = u.val then (1 : ℝ) else 0 := by
      rcases he with ⟨hu_lt, hv_lt, huv, hw⟩
      rw [hw]
      by_cases h1 : e.u = u.val
      · have h2 : e.v ≠ u.val := fun h => huv (h1.trans h.symm)
        have hiff : ∀ v : Fin n,
            ((e.u = u.val ∧ e.v = v.val) ∨ (e.v = u.val ∧ e.u = v.val)) ↔ v = ⟨e.v, hv_lt⟩ := by
          intro v
          simp [h1, h2, Fin.ext_iff, eq_comm]
        simp only [h1, true_or, ↓reduceIte]
        trans ∑ v : Fin n, if v = ⟨e.v, hv_lt⟩ then (1 : ℝ) else 0
        · refine Finset.sum_congr rfl fun v _ => ?_
          by_cases hv : v.val = e.v
          · have hv' : v = ⟨e.v, hv_lt⟩ := Fin.ext hv
            simp [hv', h2]
          · have hv' : v ≠ ⟨e.v, hv_lt⟩ := fun h => hv (congrArg Fin.val h)
            simp [hv, hv', h2, eq_comm]
        · simp
      · by_cases h2 : e.v = u.val
        · have hiff : ∀ v : Fin n,
              ((e.u = u.val ∧ e.v = v.val) ∨ (e.v = u.val ∧ e.u = v.val)) ↔ v = ⟨e.u, hu_lt⟩ := by
            intro v
            simp [h1, h2, Fin.ext_iff, eq_comm]
          simp only [h2, or_true, ↓reduceIte]
          trans ∑ v : Fin n, if v = ⟨e.u, hu_lt⟩ then (1 : ℝ) else 0
          · refine Finset.sum_congr rfl fun v _ => ?_
            by_cases hv : v.val = e.u
            · have hv' : v = ⟨e.u, hu_lt⟩ := Fin.ext hv
              simp [hv', h1]
            · have hv' : v ≠ ⟨e.u, hu_lt⟩ := fun h => hv (congrArg Fin.val h)
              simp [hv, hv', h1, eq_comm]
          · simp
        · simp [h1, h2]
    rw [hstep]
    by_cases hcond : e.u = u.val ∨ e.v = u.val
    · simp [hcond, add_comm]
    · simp [hcond]

private lemma incident_length_le_initialMaxDegree (n : ℕ) (G : Graph)
    (hG : ValidGraph n G) (hw : ∀ e ∈ G, e.weight = 1) (u : Fin n) :
    ((incident G u.val).length : ℝ) ≤ initialMaxDegree n G := by
  have h1 : ((incident G u.val).length : ℝ) = degree n G u := by
    symm
    exact pairWeights_sum_eq_incident_length n G
      (fun e he =>
        let ⟨hu, hv, huv, _⟩ := hG.2 e he
        ⟨hu, hv, huv, hw e he⟩) u
  rw [h1]
  exact degree_le_initialMaxDegree n G u

private lemma lt_8_of_counterChoice_none {n : ℕ} (Δ : ℝ) (s : RefreshState n)
    (hnone : counterChoice Δ false s = none) (w : Fin n) :
    s.estimated w < 8 * Δ := by
  by_contra hge
  push Not at hge
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨w, Finset.mem_univ w⟩
  obtain ⟨umax, _, humax⟩ := Finset.exists_max_image Finset.univ s.estimated hne
  have h8 : 8 * Δ ≤ s.estimated umax := le_trans hge (humax w (Finset.mem_univ w))
  have hmem : umax ∈ (List.finRange n).filter
      (fun u => decide (8 * Δ ≤ s.estimated u ∧ ∀ v, s.estimated v ≤ s.estimated u)) := by
    rw [List.mem_filter]
    refine ⟨List.mem_finRange umax, ?_⟩
    simp [h8, fun v => humax v (Finset.mem_univ v)]
  have hhead : ((List.finRange n).filter
      (fun u => decide (8 * Δ ≤ s.estimated u ∧ ∀ v, s.estimated v ≤ s.estimated u))).head? = none := by
    simpa [counterChoice] using hnone
  cases hlist : (List.finRange n).filter
      (fun u => decide (8 * Δ ≤ s.estimated u ∧ ∀ v, s.estimated v ≤ s.estimated u)) with
  | nil =>
    rw [hlist] at hmem
    cases hmem
  | cons a as =>
    rw [hlist] at hhead
    simp at hhead

private lemma contract_estimated_invariant {n : ℕ} (G : Graph) (Δ : ℝ) (hΔ : 0 < Δ)
    (hinc : ∀ u : Fin n, ((incident G u.val).length : ℝ) ≤ Δ)
    (u : Fin n) (isCounter : Bool) (x : ℝ) (s : RefreshState n)
    (hs_live : s.live.Sublist G)
    (hs_others : ∀ w : Fin n, w ≠ u → s.estimated w < 8 * Δ) :
    let s' := contract u isCounter false x s
    s'.live.Sublist G ∧
      (∀ w₁ w₂ : Fin n, 8 * Δ ≤ s'.estimated w₁ → 8 * Δ ≤ s'.estimated w₂ → w₁ = w₂) ∧
      (∀ w : Fin n, s'.estimated w < 9 * Δ) := by
  dsimp only [contract]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hE : ((incident s.live u.val).length : ℝ) ≤ Δ := by
    have hsub : (incident s.live u.val).Sublist (incident G u.val) := hs_live.filter _
    exact le_trans (Nat.cast_le.mpr hsub.length_le) (hinc u)
  have hac_lt : ∀ w : Fin n, Function.update s.estimated u 0 w < 8 * Δ := by
    intro w
    by_cases hw : w = u
    · subst hw; simp [hΔ]
    · simp [Function.update_of_ne hw, hs_others w hw]
  refine ⟨hs_live, ?_, ?_⟩
  · intro w₁ w₂ hw₁ hw₂
    cases hdraw : incidentDraw (incident s.live u.val) x with
    | none =>
      rw [hdraw] at hw₁
      exact absurd hw₁ (not_le_of_gt (hac_lt w₁))
    | some e =>
      rw [hdraw] at hw₁ hw₂
      dsimp only at hw₁ hw₂
      have hv₁ : w₁.val = if e.u = u.val then e.v else e.u := by
        by_contra hne
        simp only [hne, ↓reduceIte, add_zero] at hw₁
        exact absurd hw₁ (not_le_of_gt (hac_lt w₁))
      have hv₂ : w₂.val = if e.u = u.val then e.v else e.u := by
        by_contra hne
        simp only [hne, ↓reduceIte, add_zero] at hw₂
        exact absurd hw₂ (not_le_of_gt (hac_lt w₂))
      exact Fin.ext (hv₁.trans hv₂.symm)
  · intro w
    cases hdraw : incidentDraw (incident s.live u.val) x with
    | none =>
      dsimp only
      linarith [hac_lt w, hΔ]
    | some e =>
      dsimp only
      have h1 := hac_lt w
      by_cases hw : w.val = if e.u = u.val then e.v else e.u
      · simp only [hw, ↓reduceIte]
        linarith
      · simp only [hw, ↓reduceIte, add_zero]
        linarith

private lemma refreshRun_estimated_invariant (n : ℕ) (G : Graph) (η : ℝ) (t : ℕ)
    (hctx : SamplingContext n G η) (S : Strategy) (ω : ℕ → ℝ) (i : ℕ) :
    let s := refreshRun n G η t false S ω i
    let Δ := initialMaxDegree n G
    s.live.Sublist G ∧
      (∀ w₁ w₂ : Fin n, 8 * Δ ≤ s.estimated w₁ → 8 * Δ ≤ s.estimated w₂ → w₁ = w₂) ∧
      (∀ w : Fin n, s.estimated w < 9 * Δ) := by
  have hG : ValidGraph n G := hctx.1
  have hw : ∀ e ∈ G, e.weight = 1 := hctx.2.1
  have hΔ : 0 < initialMaxDegree n G := hctx.2.2.2.2.2.2.1
  have hinc : ∀ u : Fin n, ((incident G u.val).length : ℝ) ≤ initialMaxDegree n G :=
    incident_length_le_initialMaxDegree n G hG hw
  induction i with
  | zero =>
    refine ⟨List.Sublist.refl G, ?_, ?_⟩
    · intro w₁ w₂ hw₁
      simp [refreshRun] at hw₁
      linarith
    · intro w
      simp [refreshRun]
      linarith
  | succ i ih =>
    rcases ih with ⟨ih_live, ih_uniq, ih_lt⟩
    dsimp only [refreshRun]
    set s := refreshRun n G η t false S ω i
    dsimp only [refreshStep]
    by_cases hstop : s.stopped = true
    · simp only [hstop, ↓reduceIte]
      exact ⟨ih_live, ih_uniq, ih_lt⟩
    · simp only [hstop, Bool.false_eq_true, ↓reduceIte]
      cases hpend : s.pending with
      | cons e es =>
        exact ⟨ih_live, ih_uniq, ih_lt⟩
      | nil =>
        dsimp only
        cases hcc : counterChoice (initialMaxDegree n G) false s with
        | some u =>
          dsimp only
          refine contract_estimated_invariant G (initialMaxDegree n G) hΔ hinc u true (ω i) s
            ih_live ?_
          have hmem : u ∈ (List.finRange n).filter
              (fun u => decide (8 * initialMaxDegree n G ≤ s.estimated u ∧
                ∀ v, s.estimated v ≤ s.estimated u)) := by
            have := List.mem_of_mem_head? hcc
            simpa [counterChoice] using this
          have hu8 : 8 * initialMaxDegree n G ≤ s.estimated u := by
            have hf := (List.mem_filter.mp hmem).2
            simp only [decide_eq_true_eq] at hf
            exact hf.1
          intro w hwu
          by_contra hge
          push Not at hge
          exact hwu (ih_uniq w u hge hu8)
        | none =>
          dsimp only
          have hall : ∀ w : Fin n, s.estimated w < 8 * initialMaxDegree n G :=
            lt_8_of_counterChoice_none (initialMaxDegree n G) s hcc
          cases hdc : degreeChoice η (initialMaxDegree n G) s with
          | some u =>
            dsimp only
            exact contract_estimated_invariant G (initialMaxDegree n G) hΔ hinc u false (ω i) s
              ih_live (fun w _ => hall w)
          | none =>
            dsimp only
            split_ifs with hdel
            · exact ⟨ih_live, ih_uniq, ih_lt⟩
            · cases hS : S (s.history.1 ++ [s.H.length] ++ s.H.flatMap (fun e => [e.id, e.u, e.v]),
                  s.history.2.1 ++ s.H.map Edge.weight, s.history.2.2) with
              | mk fst snd =>
                cases fst with
                | nil => exact ⟨ih_live, ih_uniq, ih_lt⟩
                | cons a as =>
                  cases a with
                  | zero => exact ⟨ih_live, ih_uniq, ih_lt⟩
                  | succ k =>
                    cases k with
                    | succ _ => exact ⟨ih_live, ih_uniq, ih_lt⟩
                    | zero =>
                      cases as with
                      | nil => exact ⟨ih_live, ih_uniq, ih_lt⟩
                      | cons id bs =>
                        cases bs with
                        | cons _ _ => exact ⟨ih_live, ih_uniq, ih_lt⟩
                        | nil =>
                          cases snd with
                          | cons _ _ => exact ⟨ih_live, ih_uniq, ih_lt⟩
                          | nil =>
                            simp only [Nat.zero_add]
                            cases hfind : s.live.find? (fun e => e.id = id) with
                            | none => exact ⟨ih_live, ih_uniq, ih_lt⟩
                            | some e =>
                              dsimp only
                              split_ifs with hu
                              · have hs'_live : (s.live.filter (fun e => e.id ≠ id)).Sublist G :=
                                  (List.filter_sublist).trans ih_live
                                let s' : RefreshState n := { s with live := s.live.filter (fun e => e.id ≠ id), deletions := s.deletions + 1, history := (s.history.1 ++ [s.H.length] ++ s.H.flatMap (fun e => [e.id, e.u, e.v]) ++ [1, id], s.history.2.1 ++ s.H.map Edge.weight, s.history.2.2) }
                                exact contract_estimated_invariant G (initialMaxDegree n G) hΔ hinc
                                  ⟨e.u, hu⟩ false (ω i) s' hs'_live (fun w _ => hall w)
                              · exact ⟨ih_live, ih_uniq, ih_lt⟩

theorem solution (n : ℕ) (G : Graph) (η : ℝ) (t : ℕ)
    (hctx : SamplingContext n G η) (S : Strategy) (ω : ℕ → ℝ) (i : ℕ) (v : Fin n) :
    (refreshRun n G η t false S ω i).estimated v < 9 * initialMaxDegree n G :=
  (refreshRun_estimated_invariant n G η t hctx S ω i).2.2 v
