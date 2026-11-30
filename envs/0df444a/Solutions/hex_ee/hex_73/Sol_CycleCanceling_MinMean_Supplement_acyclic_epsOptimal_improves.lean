-- Prove2me | solution 1 for CycleCanceling.MinMean.Supplement.acyclic_epsOptimal_improves
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:19:48.340869+00:00
-- url     : https://prove2.me/submissions/a5913e33-02d3-4aae-a464-639a61be50de

import Mathlib
import Definitions.hex_d5.hex_dc.Def_CycleCanceling_MinMean_Supplement_Admissible

open CycleCanceling
open CycleCanceling.MinMean
open CycleCanceling.MinMean.Supplement

/-- Lemma 3.4, p. 878: the improved error is witnessed by some prices,
which need not be the original prices p. No restriction on n is imposed. -/
theorem solution
    {V : Type*} [Fintype V] [DecidableEq V] (N : CircNetwork V)
    (f : V → V → ℝ) (p : V → ℝ) (ε : ℝ)
    (hf : IsCirculation N f) (hε : 0 ≤ ε)
    (hp : IsEpsOptimalWrt N f ε p) (hacyclic : IsAdmissibleAcyclic N f p) :
    IsEpsOptimal N f ((1 - 1 / (Fintype.card V : ℝ)) * ε) := by
      classical
      set adm : V → V → Prop := fun v w =>
        (v, w) ∈ N.E ∧ 0 < resCap N f v w ∧ reducedCost N p v w < 0 with hadm
      have key : ∀ (t : List V) (y z : V), List.IsChain adm (y :: t) →
          adm ((y :: t).getLast (List.cons_ne_nil y t)) z →
          ∀ a ∈ (y :: t).zip (t ++ [z]), adm a.1 a.2 := by
        intro t
        induction t with
        | nil =>
          intro y z _ h a ha
          simp at ha
          subst ha
          simpa using h
        | cons b t' ih =>
          intro y z hch h a ha
          rw [List.isChain_cons_cons] at hch
          simp only [List.cons_append, List.zip_cons_cons, List.mem_cons] at ha
          rcases ha with rfl | ha
          · exact hch.1
          · exact ih b z hch.2 (by simpa [List.getLast_cons] using h) a ha
      have hcyc : ∀ (y : V) (t : List V), List.IsChain adm (y :: t) →
          adm ((y :: t).getLast (List.cons_ne_nil y t)) y → (y :: t).Nodup → False := by
        intro y t hch hlast hnd
        apply hacyclic (y :: t)
        have harcs : ∀ a ∈ cycleArcs (y :: t), adm a.1 a.2 := by
          intro a ha
          unfold cycleArcs at ha
          rw [show (y :: t).rotate 1 = t ++ [y] by
            rw [List.rotate_cons_succ, List.rotate_zero]] at ha
          exact key t y y hch hlast a ha
        exact ⟨⟨List.cons_ne_nil _ _, hnd, fun a ha => ⟨(harcs a ha).1, (harcs a ha).2.1⟩⟩,
          fun a ha => (harcs a ha).2.2⟩
      have hsrc : ∀ S : Finset V, S.Nonempty → ∃ s ∈ S, ∀ u ∈ S, ¬ adm u s := by
        intro S hS
        by_contra hcon
        push Not at hcon
        have hpath : ∀ m : ℕ, ∃ L : List V, L.length = m + 1 ∧ L.Nodup ∧
            L.IsChain adm ∧ ∀ x ∈ L, x ∈ S := by
          intro m
          induction m with
          | zero =>
            obtain ⟨v, hv⟩ := hS
            exact ⟨[v], rfl, List.nodup_singleton v, List.isChain_singleton v, by simpa using hv⟩
          | succ m ih =>
            obtain ⟨L, hlen, hnd, hch, hS'⟩ := ih
            cases L with
            | nil => simp at hlen
            | cons u0 t =>
              obtain ⟨x, hxS, hx⟩ := hcon u0 (hS' u0 (by simp))
              by_cases hxL : x ∈ u0 :: t
              · exfalso
                obtain ⟨s, r, hsr⟩ := List.append_of_mem hxL
                cases s with
                | nil =>
                  simp only [List.nil_append, List.cons.injEq] at hsr
                  obtain ⟨rfl, rfl⟩ := hsr
                  exact hcyc u0 [] (List.isChain_singleton _) (by simpa using hx)
                    (List.nodup_singleton _)
                | cons y s' =>
                  simp only [List.cons_append, List.cons.injEq] at hsr
                  obtain ⟨rfl, rfl⟩ := hsr
                  apply hcyc u0 (s' ++ [x])
                  · exact hch.infix ⟨[], r, by simp⟩
                  · simpa using hx
                  · exact hnd.sublist (by simp)
              · refine ⟨x :: u0 :: t, by simp [hlen], List.nodup_cons.2 ⟨hxL, hnd⟩,
                  List.IsChain.cons_cons hx hch, ?_⟩
                intro z hz
                rcases List.mem_cons.1 hz with rfl | hz
                · exact hxS
                · exact hS' z hz
        obtain ⟨L, hlen, hnd, -, -⟩ := hpath (Fintype.card V)
        have := hnd.length_le_card
        omega
      have hlayer : ∀ S : Finset V, ∃ ℓ : V → ℕ,
          (∀ v ∈ S, ∀ w ∈ S, adm v w → ℓ v < ℓ w) ∧ ∀ v ∈ S, ℓ v < S.card := by
        intro S
        induction S using Finset.strongInduction with
        | H S ih =>
          rcases S.eq_empty_or_nonempty with rfl | hne
          · exact ⟨fun _ => 0, by simp, by simp⟩
          · obtain ⟨s, hs, hsrc'⟩ := hsrc S hne
            obtain ⟨ℓ', h1, h2⟩ := ih (S.erase s) (Finset.erase_ssubset hs)
            refine ⟨fun v => if v = s then 0 else ℓ' v + 1, ?_, ?_⟩
            · intro v hv w hw hvw
              have hws : w ≠ s := by rintro rfl; exact hsrc' v hv hvw
              by_cases hvs : v = s
              · simp [hvs, hws]
              · simp only [hvs, hws, if_false]
                have := h1 v (Finset.mem_erase.2 ⟨hvs, hv⟩) w (Finset.mem_erase.2 ⟨hws, hw⟩) hvw
                omega
            · intro v hv
              have hc := Finset.card_erase_of_mem hs
              have hpos : 0 < S.card := Finset.card_pos.2 hne
              by_cases hvs : v = s
              · simp [hvs, hpos]
              · simp only [hvs, if_false]
                have := h2 v (Finset.mem_erase.2 ⟨hvs, hv⟩)
                omega
      obtain ⟨ℓ, hℓ1, hℓ2⟩ := hlayer Finset.univ
      set n : ℝ := (Fintype.card V : ℝ) with hn
      set δ : ℝ := ε / n with hδ
      refine ⟨hf, ?_, fun v => p v - (ℓ v : ℝ) * δ, ?_⟩
      · rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | h0
        · simp [hn, h0, hε]
        · have : (1:ℝ) ≤ n := by rw [hn]; exact_mod_cast h0
          have : 1 / n ≤ 1 := by rw [div_le_one (by linarith)]; exact this
          exact mul_nonneg (by linarith) hε
      · intro v w hvw hres
        have h0 : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨v⟩
        have hnpos : (0:ℝ) < n := by rw [hn]; exact_mod_cast h0
        have hδ0 : 0 ≤ δ := div_nonneg hε hnpos.le
        have hnδ : n * δ = ε := by rw [hδ]; field_simp
        have hgoal : (1 - 1 / n) * ε = ε - δ := by rw [hδ]; field_simp
        rw [hgoal]
        have hrc : reducedCost N (fun v => p v - (ℓ v : ℝ) * δ) v w
            = reducedCost N p v w + ((ℓ w : ℝ) - ℓ v) * δ := by
          unfold reducedCost; ring
        rw [hrc]
        have hpv := hp v w hvw hres
        by_cases ha : adm v w
        · have hlt := hℓ1 v (Finset.mem_univ _) w (Finset.mem_univ _) ha
          have h1 : (1:ℝ) ≤ (ℓ w : ℝ) - ℓ v := by
            have : (ℓ v : ℝ) + 1 ≤ ℓ w := by exact_mod_cast hlt
            linarith
          have := mul_le_mul_of_nonneg_right h1 hδ0
          linarith
        · have hrc0 : 0 ≤ reducedCost N p v w := by
            by_contra hneg
            exact ha ⟨hvw, hres, lt_of_not_ge hneg⟩
          have hlv := hℓ2 v (Finset.mem_univ _)
          rw [Finset.card_univ] at hlv
          have h1 : 1 - n ≤ (ℓ w : ℝ) - ℓ v := by
            have : (ℓ v : ℝ) + 1 ≤ (Fintype.card V : ℝ) := by exact_mod_cast hlv
            have : (0:ℝ) ≤ ℓ w := Nat.cast_nonneg _
            rw [hn]; linarith
          have := mul_le_mul_of_nonneg_right h1 hδ0
          nlinarith
