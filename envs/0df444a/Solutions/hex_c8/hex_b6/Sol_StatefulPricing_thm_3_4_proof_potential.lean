-- Prove2me | solution 1 for StatefulPricing.thm_3_4_proof_potential
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T05:53:43.999617+00:00
-- url     : https://prove2.me/submissions/c8f79713-c76c-4cf2-90ee-dcb66dd83f72

import Mathlib
import Definitions.hex_12.hex_7b.Def_StatefulPricing_Instance
import Definitions.hex_b5.hex_1f.Def_StatefulPricing_Chase

set_option autoImplicit false

open MeasureTheory ProbabilityTheory

namespace SPAux
open StatefulPricing

lemma demand_spec {T C W : ℕ} (rank : Finset ℕ → ℕ) (I : Instance T C W) (t : ℕ) (p : ℕ → ℝ) :
    I.demand rank t p ⊆ I.active t ∧
    (∀ B, B ⊆ I.active t → I.utility t p B ≤ I.utility t p (I.demand rank t p)) ∧
    (∀ A, A ⊆ I.active t → (∀ B, B ⊆ I.active t → I.utility t p B ≤ I.utility t p A) →
      rank (I.demand rank t p) ≤ rank A) := by
  classical
  obtain ⟨M, hM, hMmax⟩ := Finset.exists_max_image (I.active t).powerset (I.utility t p)
    ⟨∅, by simp⟩
  unfold Instance.demand
  dsimp only
  split_ifs with h
  · obtain ⟨hs1, hs2⟩ := Classical.choose_spec (Finset.exists_min_image _ rank h)
    rw [Finset.mem_filter, Finset.mem_powerset] at hs1
    exact ⟨hs1.1, fun B hB => hs1.2 B (Finset.mem_powerset.mpr hB), fun A hA hAm =>
      hs2 A (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hA,
        fun B hB => hAm B (Finset.mem_powerset.mp hB)⟩)⟩
  · exact absurd ⟨M, Finset.mem_filter.mpr ⟨hM, hMmax⟩⟩ h

lemma following {T C W : ℕ} (c : Chase T C W) (hrank : Function.Injective c.rank)
    (hγ : IsFeasiblePolicy c.γ) (t : ℕ) (ht : c.tinit ≤ t) (hF : ¬ c.Missing t) :
    (c.coin t = false →
      c.I.demand c.rank t (c.priceAt t) = c.I.demand c.rank t (c.polPrice t) ∧
      ∀ i ∈ c.I.demand c.rank t (c.polPrice t), c.priceAt t i = c.polPrice t i) ∧
    (c.coin t = true → c.I.demand c.rank t (c.priceAt t) = ∅) := by
  classical
  obtain ⟨hDsub, hDmax, hDmin⟩ := SPAux.demand_spec c.rank c.I t (c.polPrice t)
  have hpol : ∀ i, 0 < c.polPrice t i ∧ c.polPrice t i ≤ 1 :=
    (hγ (c.I.active t) (c.polInv t)).1
  constructor
  · intro hcoin
    have hprice : c.priceAt t = c.hatPrice t (c.inv t) := by
      unfold Chase.priceAt Chase.price
      rw [hcoin]
      rfl
    have hgood : ∀ i, i ∈ c.I.active t → c.polInv t i ≤ c.inv t i →
        c.hatPrice t (c.inv t) i = c.polPrice t i := by
      intro i h1 h2
      dsimp only [Chase.hatPrice]
      rw [if_pos ⟨h1, h2⟩]
    have hge : ∀ i, c.polPrice t i ≤ c.hatPrice t (c.inv t) i := by
      intro i
      dsimp only [Chase.hatPrice]
      split_ifs
      · exact le_rfl
      · exact (hpol i).2
    have hDgood : ∀ i ∈ c.I.demand c.rank t (c.polPrice t),
        c.hatPrice t (c.inv t) i = c.polPrice t i := by
      intro i hi
      apply hgood i (hDsub hi)
      by_contra hlt
      push_neg at hlt
      apply hF
      refine ⟨i, ?_, hi⟩
      unfold Chase.bad
      exact Finset.mem_filter.mpr ⟨hDsub hi, hlt⟩
    have hule : ∀ B, c.I.utility t (c.hatPrice t (c.inv t)) B ≤ c.I.utility t (c.polPrice t) B := by
      intro B
      unfold Instance.utility
      have := Finset.sum_le_sum (s := B) (fun i _ => hge i)
      linarith
    have hueq : c.I.utility t (c.hatPrice t (c.inv t)) (c.I.demand c.rank t (c.polPrice t)) =
        c.I.utility t (c.polPrice t) (c.I.demand c.rank t (c.polPrice t)) := by
      unfold Instance.utility
      rw [Finset.sum_congr rfl hDgood]
    obtain ⟨hHsub, hHmax, hHmin⟩ := SPAux.demand_spec c.rank c.I t (c.hatPrice t (c.inv t))
    have h1 := hHmin _ hDsub (fun B hB => by
      have a := hule B
      have b := hDmax B hB
      linarith)
    have h2 := hDmin _ hHsub (fun B hB => by
      have a := hDmax B hB
      have b := hHmax _ hDsub
      have e := hule (c.I.demand c.rank t (c.hatPrice t (c.inv t)))
      linarith)
    have heq := hrank (le_antisymm h1 h2)
    rw [hprice]
    exact ⟨heq, hDgood⟩
  · intro hcoin
    have hprice : c.priceAt t = fun _ => (1 : ℝ) := by
      unfold Chase.priceAt Chase.price
      rw [hcoin]
      rfl
    rw [hprice]
    obtain ⟨hHsub, hHmax, -⟩ := SPAux.demand_spec c.rank c.I t (fun _ => (1 : ℝ))
    by_contra hne
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hia := hHsub hi
    unfold Instance.active at hia
    obtain ⟨hiR, hta, hte⟩ := Finset.mem_filter.mp hia
    have ht1 : 1 ≤ t := le_trans (c.I.one_le_ta i hiR) hta
    have htT : t ≤ T := le_trans hte (c.I.te_le_T i hiR)
    have hv := c.I.v_lt_one t ht1 htT _ hHsub
    have h0 := hHmax ∅ (Finset.empty_subset _)
    unfold Instance.utility at h0
    rw [c.I.v_empty, Finset.sum_empty, Finset.sum_const, nsmul_eq_mul, mul_one, sub_zero] at h0
    have hcard : (1 : ℝ) ≤ ((c.I.demand c.rank t (fun _ => (1 : ℝ))).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨i, hi⟩
    linarith

lemma step_sold {T C W : ℕ} (I : Instance T C W) (t : ℕ) (x : ℕ → ℕ) (S : Finset ℕ) (i : ℕ)
    (h1 : i ∈ I.active (t + 1)) (h0 : i ∈ I.active t) (hS : i ∈ S) :
    I.step t x S i = x i - 1 := by
  unfold Instance.step
  simp [h1, h0, hS]

lemma step_not_sold {T C W : ℕ} (I : Instance T C W) (t : ℕ) (x : ℕ → ℕ) (S : Finset ℕ) (i : ℕ)
    (h1 : i ∈ I.active (t + 1)) (h0 : i ∈ I.active t) (hS : i ∉ S) :
    I.step t x S i = x i := by
  unfold Instance.step
  simp [h1, h0, hS]

lemma step_new {T C W : ℕ} (I : Instance T C W) (t : ℕ) (x : ℕ → ℕ) (S : Finset ℕ) (i : ℕ)
    (h1 : i ∈ I.active (t + 1)) (h0 : i ∉ I.active t) :
    I.step t x S i = I.cap i := by
  unfold Instance.step
  simp [h1, h0]

end SPAux

open StatefulPricing

theorem solution {T C W : ℕ} (c : Chase T C W) (hrank : Function.Injective c.rank)
    (hγ : IsFeasiblePolicy c.γ) (t : ℕ) (ht : c.tinit ≤ t) (hF : ¬ c.Missing t) :
    c.bad (t + 1) ⊆ c.bad t ∧ c.phi (t + 1) ≤ c.phi t := by
  classical
  have hbad : ∀ s i, i ∈ c.bad s ↔ i ∈ c.I.active s ∧ c.inv s i < c.polInv s i := by
    intro s i
    unfold Chase.bad
    exact Finset.mem_filter
  have hpolstep : ∀ s, c.polInv (s + 1 + 1) =
      c.I.step (s + 1) (c.polInv (s + 1)) (c.I.demand c.rank (s + 1) (c.polPrice (s + 1))) := by
    intro s
    rfl
  have hinv : c.inv (t + 1) = c.I.step t (c.inv t) (c.I.demand c.rank t (c.priceAt t)) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le ht
    subst hk
    unfold Chase.priceAt Chase.inv
    rw [show c.tinit + k + 1 - c.tinit = k + 1 by omega, show c.tinit + k - c.tinit = k by omega]
    rfl
  have hfol := SPAux.following c hrank hγ t ht hF
  have hsub : c.I.demand c.rank t (c.priceAt t) ⊆ c.I.demand c.rank t (c.polPrice t) := by
    cases hcoin : c.coin t
    · rw [(hfol.1 hcoin).1]
    · rw [hfol.2 hcoin]
      exact Finset.empty_subset _
  have key : ∀ i ∈ c.bad (t + 1), i ∈ c.bad t ∧ c.polInv (t + 1) i = c.polInv t i ∧
      c.inv (t + 1) i = c.inv t i := by
    intro i hi
    obtain ⟨hi1, hlt⟩ := (hbad _ i).mp hi
    rw [hinv] at hlt ⊢
    by_cases hi0 : i ∈ c.I.active t
    · obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := by
        have hi0' := hi0
        unfold Instance.active at hi0'
        obtain ⟨hiR, hta, -⟩ := Finset.mem_filter.mp hi0'
        have := c.I.one_le_ta i hiR
        exact ⟨t - 1, by omega⟩
      rw [hpolstep s] at hlt ⊢
      by_cases hD : i ∈ c.I.demand c.rank (s + 1) (c.polPrice (s + 1))
      · exfalso
        have hnb : i ∉ c.bad (s + 1) := fun hb => hF ⟨i, hb, hD⟩
        have hge : c.polInv (s + 1) i ≤ c.inv (s + 1) i := by
          by_contra h
          push_neg at h
          exact hnb ((hbad _ i).mpr ⟨hi0, h⟩)
        rw [SPAux.step_sold _ _ _ _ _ hi1 hi0 hD] at hlt
        by_cases hH : i ∈ c.I.demand c.rank (s + 1) (c.priceAt (s + 1))
        · rw [SPAux.step_sold _ _ _ _ _ hi1 hi0 hH] at hlt
          omega
        · rw [SPAux.step_not_sold _ _ _ _ _ hi1 hi0 hH] at hlt
          omega
      · have hH : i ∉ c.I.demand c.rank (s + 1) (c.priceAt (s + 1)) := fun h => hD (hsub h)
        rw [SPAux.step_not_sold _ _ _ _ _ hi1 hi0 hD,
          SPAux.step_not_sold _ _ _ _ _ hi1 hi0 hH] at hlt ⊢
        exact ⟨(hbad _ i).mpr ⟨hi0, hlt⟩, rfl, rfl⟩
    · exfalso
      rw [SPAux.step_new _ _ _ _ _ hi1 hi0] at hlt
      have hcap : c.polInv (t + 1) i = c.I.cap i := by
        cases t with
        | zero =>
          show c.I.initInv i = _
          unfold Instance.initInv
          rw [if_pos hi1]
        | succ s =>
          rw [hpolstep s]
          exact SPAux.step_new _ _ _ _ _ hi1 hi0
      omega
  refine ⟨fun i hi => (key i hi).1, ?_⟩
  unfold Chase.phi
  calc ∑ i ∈ c.bad (t + 1), ((c.polInv (t + 1) i : ℤ) - (c.inv (t + 1) i : ℤ))
      = ∑ i ∈ c.bad (t + 1), ((c.polInv t i : ℤ) - (c.inv t i : ℤ)) :=
        Finset.sum_congr rfl (fun i hi => by rw [(key i hi).2.1, (key i hi).2.2])
    _ ≤ ∑ i ∈ c.bad t, ((c.polInv t i : ℤ) - (c.inv t i : ℤ)) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => (key i hi).1)
        intro i hi _
        have h := ((hbad _ i).mp hi).2
        have h' : (c.inv t i : ℤ) < c.polInv t i := by exact_mod_cast h
        linarith
