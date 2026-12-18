-- Prove2me | solution 1 for MixedPB.proposition_3_minimum_share_order
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:04:57.945517+00:00
-- url     : https://prove2.me/submissions/73e217a9-1576-4d7e-9d1d-818dc324f2d5

import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_a0.hex_8e.Def_MixedPB_NullMESStyle
import Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased

set_option autoImplicit false

namespace MixedPB

namespace MSProp3

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

theorem exists_minEnd (I : Instance n P) (f : Fin n → ℝ) :
    ∃ j, ∀ i, f j ≤ f i := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, I.n_pos⟩, Finset.mem_univ _⟩
  obtain ⟨j, -, hj⟩ := Finset.exists_min_image Finset.univ f hne
  exact ⟨j, fun i => hj i (Finset.mem_univ _)⟩

/-- Domination: if `L ≤ π' i + b i` for a budget profile `b`, then `L n / B` is at most the
minimum share of any rebalanced profile for `π'`. -/
theorem dominated (I : Instance n P) (P₀ : Finset P) (α L αM' : ℝ) (π' b b' : Fin n → ℝ)
    (hb : BudgetProfile I α b) (hle : ∀ i, L ≤ π' i + b i)
    (hprof : IsPreallocationProfile I P₀ α π' b')
    (hmin : IsMinimumVoterBudgetShare I π' b' αM') :
    L * n / I.budget ≤ αM' := by
  obtain ⟨-, -, -, Lopt, hLopt, hopt⟩ := hprof
  obtain ⟨L', hL', rfl⟩ := hmin
  have hLL : L' = Lopt := by
    obtain ⟨j, hj⟩ := hLopt.2
    obtain ⟨j2, hj2⟩ := hL'.2
    have := hLopt.1 j2; have := hL'.1 j; linarith
  subst hLL
  obtain ⟨j, hj⟩ := exists_minEnd I (fun i => π' i + b i)
  have hme : IsMinimumEndowment π' b (π' j + b j) := ⟨hj, ⟨j, rfl⟩⟩
  have h1 := hopt b _ hb hme
  have h2 := hle j
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hB := I.budget_pos
  apply div_le_div_of_nonneg_right _ hB.le
  nlinarith

/-- The minimum endowment of a pre-allocation profile is at most `B_MES / n`. -/
theorem minEnd_le (I : Instance n P) (P₀ : Finset P) (B_MES α L : ℝ) (π b : Fin n → ℝ)
    (hbudget : B_MES = costSet I P₀ + α * I.budget)
    (hprof : IsPreallocationProfile I P₀ α π b) (hL : IsMinimumEndowment π b L) :
    L ≤ B_MES / n := by
  have hn : (0 : ℝ) < n := by exact_mod_cast I.n_pos
  have hsum : (n : ℝ) * L ≤ ∑ i, (π i + b i) := by
    have := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hL.1 i)
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using this
  rw [Finset.sum_add_distrib, hprof.2.2.1.2] at hsum
  have := hprof.2.1.2
  rw [le_div_iff₀ hn]
  linarith

theorem supp_pos (I : Instance n P) (p : P) : (0 : ℝ) < (supporters I p).card := by
  have := I.support_nonempty p
  exact_mod_cast Finset.card_pos.2 this

/-- The MES-Style invariant: a voter with money left has paid at least the Equal-Split
share of every processed project. -/
theorem mesStyle_inv (I : Instance n P) {s t : MESStyleState n P} (h : MESStyleRun I s t) :
    (∀ i, 0 < s.remaining i → equalSplitPayment I s.processed i ≤ s.paid i) →
    (∀ i, s.remaining i + s.paid i = t.remaining i + t.paid i) ∧
    (∀ i, 0 < t.remaining i → equalSplitPayment I t.processed i ≤ t.paid i) := by
  induction h with
  | refl s => exact fun h => ⟨fun _ => rfl, h⟩
  | step s t u p hstep hrest ih =>
    intro hinv
    obtain ⟨hp, hproc, hcase⟩ := hstep
    -- the invariant after one step
    have hcons : ∀ i, s.remaining i + s.paid i = t.remaining i + t.paid i := by
      intro i
      rcases hcase with ⟨_, ρ, _, hr, hpd⟩ | ⟨_, hr, hpd⟩
      · rw [hr, hpd]; dsimp only; split_ifs <;> ring
      · rw [hr, hpd]; dsimp only; split_ifs <;> ring
    have hinv' : ∀ i, 0 < t.remaining i → equalSplitPayment I t.processed i ≤ t.paid i := by
      intro i hi
      have hes : equalSplitPayment I t.processed i =
          equalSplitPayment I s.processed i +
            (if i ∈ supporters I p then I.cost p / (supporters I p).card else 0) := by
        unfold equalSplitPayment
        rw [hproc]
        by_cases hpi : p ∈ I.approvals i
        · have hsup : i ∈ supporters I p := by simp [supporters, hpi]
          rw [if_pos hsup, Finset.insert_inter_of_mem hpi, Finset.sum_insert
            (fun h => hp (Finset.mem_inter.1 h).1)]
          ring
        · have hsup : i ∉ supporters I p := by simp [supporters, hpi]
          rw [if_neg hsup, Finset.insert_inter_of_notMem hpi, add_zero]
      rw [hes]
      rcases hcase with ⟨_, ρ, ⟨hρ, hrate⟩, hr, hpd⟩ | ⟨_, hr, hpd⟩
      · rw [hr] at hi; rw [hpd]
        dsimp only at hi ⊢
        by_cases hsup : i ∈ supporters I p
        · rw [if_pos hsup] at hi ⊢
          rw [if_pos hsup]
          have hmin : min (s.remaining i) (ρ * I.cost p) < s.remaining i := by linarith
          have hm : min (s.remaining i) (ρ * I.cost p) = ρ * I.cost p := by
            rcases min_choice (s.remaining i) (ρ * I.cost p) with h | h
            · rw [h] at hmin; exact absurd hmin (lt_irrefl _)
            · exact h
          have hsi : 0 < s.remaining i := by
            rw [hm] at hi; have := mul_nonneg hρ (I.cost_pos p).le; linarith
          have hold := hinv i hsi
          -- ρ c(p) ≥ c(p)/|N_p|
          have hle : I.cost p ≤ (supporters I p).card * (ρ * I.cost p) := by
            have : ∑ j ∈ supporters I p, min (s.remaining j) (ρ * I.cost p) ≤
                ∑ _j ∈ supporters I p, ρ * I.cost p :=
              Finset.sum_le_sum fun j _ => min_le_right _ _
            rw [hrate, Finset.sum_const, nsmul_eq_mul] at this
            exact this
          have hfair : I.cost p / (supporters I p).card ≤ ρ * I.cost p := by
            rw [div_le_iff₀ (supp_pos I p)]; linarith
          rw [hm]; linarith
        · rw [if_neg hsup] at hi ⊢
          rw [if_neg hsup, add_zero]
          exact hinv i hi
      · rw [hr] at hi; rw [hpd]
        dsimp only at hi ⊢
        by_cases hsup : i ∈ supporters I p
        · rw [if_pos hsup] at hi; exact absurd hi (lt_irrefl 0)
        · rw [if_neg hsup] at hi ⊢
          rw [if_neg hsup, add_zero]
          exact hinv i hi
    obtain ⟨h1, h2⟩ := ih hinv'
    exact ⟨fun i => (hcons i).trans (h1 i), h2⟩

theorem mesStyle_ge (I : Instance n P) (B_MES : ℝ) (P₀ : Finset P) (π : Fin n → ℝ)
    (h : IsMESStylePayment I B_MES P₀ π) (i : Fin n) :
    min (equalSplitPayment I P₀ i) (B_MES / n) ≤ π i := by
  obtain ⟨s, hrun, hproc, hpaid⟩ := h
  have := mesStyle_inv I hrun (fun i hi => by
    simp [mesStyleStart, equalSplitPayment])
  obtain ⟨hcons, hinv⟩ := this
  have hc := hcons i
  simp only [mesStyleStart, add_zero] at hc
  rw [← hpaid]
  by_cases hr : 0 < s.remaining i
  · have := hinv i hr
    rw [hproc] at this
    exact (min_le_left _ _).trans this
  · push_neg at hr
    exact (min_le_right _ _).trans (by linarith)

theorem valueBased_le (I : Instance n P) (P₀ : Finset P) (vstar : ℝ) (i : Fin n) :
    valueBasedPayment I I.cost P₀ vstar i ≤ equalSplitPayment I P₀ i := by
  unfold valueBasedPayment equalSplitPayment
  refine Finset.sum_le_sum fun p _ => ?_
  have hv : projectValue I I.cost p = (supporters I p).card := by
    unfold projectValue; field_simp [(I.cost_pos p).ne']
  rw [hv]
  exact div_le_div_of_nonneg_left (I.cost_pos p).le (supp_pos I p) (le_max_left _ _)

end MSProp3

end MixedPB

open MixedPB MixedPB.MSProp3 in
theorem solution
    {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (P₀ : Finset P) (B_MES α : ℝ)
    (πN bN πV bV πE bE πMS bMS : Fin n → ℝ)
    (vstar αN αV αE αMS : ℝ)
    (hbudget : B_MES = costSet I P₀ + α * I.budget)
    (hBMES : B_MES ≤ I.budget)
    (hNpay : IsNullPayment πN) (hN : IsPreallocationProfile I P₀ α πN bN)
    (hVpay : IsValueBasedPayment I I.cost B_MES P₀ πV vstar)
    (hV : IsPreallocationProfile I P₀ α πV bV)
    (hEpay : IsEqualSplitPayment I P₀ πE) (hE : IsPreallocationProfile I P₀ α πE bE)
    (hMSpay : IsMESStylePayment I B_MES P₀ πMS)
    (hMS : IsPreallocationProfile I P₀ α πMS bMS)
    (hmN : IsMinimumVoterBudgetShare I πN bN αN)
    (hmV : IsMinimumVoterBudgetShare I πV bV αV)
    (hmE : IsMinimumVoterBudgetShare I πE bE αE)
    (hmMS : IsMinimumVoterBudgetShare I πMS bMS αMS) :
    α = αN ∧ αN ≤ αV ∧ αV ≤ αE ∧ αE ≤ αMS := by
  have hn : (0 : ℝ) < n := by exact_mod_cast I.n_pos
  have hB := I.budget_pos
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- α = αN
    obtain ⟨LN, hLN, rfl⟩ := hmN
    have hup : LN ≤ α * I.budget / n := by
      have hsum : (n : ℝ) * LN ≤ ∑ i, (πN i + bN i) := by
        have := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hLN.1 i)
        simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using this
      rw [Finset.sum_add_distrib, hN.2.2.1.2] at hsum
      have h0 : ∑ i, πN i = 0 := Finset.sum_eq_zero (fun i _ => hNpay i)
      rw [h0, zero_add] at hsum
      rw [le_div_iff₀ hn]; linarith
    have hlo : α * I.budget / n * n / I.budget ≤ LN * n / I.budget := by
      apply dominated I P₀ α (α * I.budget / n) (LN * n / I.budget) πN
        (fun _ => α * I.budget / n) bN ⟨fun _ => by have := hN.1; positivity, by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp⟩
        (fun i => by rw [hNpay i]; simp) hN ⟨LN, hLN, rfl⟩
    have e : α * I.budget / n * n / I.budget = α := by field_simp
    rw [e] at hlo
    have : LN * n / I.budget ≤ α := by
      rw [div_le_iff₀ hB]; rw [le_div_iff₀ hn] at hup; linarith
    linarith
  · obtain ⟨LN, hLN, rfl⟩ := hmN
    exact dominated I P₀ α LN αV πV bN bV hN.2.2.1
      (fun i => by have := hLN.1 i; rw [hNpay i] at this; linarith [hV.2.1.1 i]) hV hmV
  · obtain ⟨LV, hLV, rfl⟩ := hmV
    obtain ⟨-, -, rfl⟩ := hVpay
    exact dominated I P₀ α LV αE πE bV bE hV.2.2.1
      (fun i => by
        have := hLV.1 i
        have h2 := valueBased_le I P₀ vstar i
        rw [hEpay]; linarith) hE hmE
  · obtain ⟨LE, hLE, rfl⟩ := hmE
    have hLEle := minEnd_le I P₀ B_MES α LE πE bE hbudget hE hLE
    exact dominated I P₀ α LE αMS πMS bE bMS hE.2.2.1
      (fun i => by
        have h1 := mesStyle_ge I B_MES P₀ πMS hMSpay i
        have h2 := hLE.1 i
        have h3 := hE.2.2.1.1 i
        rw [hEpay] at h2
        rcases min_choice (equalSplitPayment I P₀ i) (B_MES / n) with h | h
        · rw [h] at h1; linarith
        · rw [h] at h1; linarith) hMS hmMS
