-- Prove2me | solution 1 for FairShareAlmostAll.Slack.aps_allocation_with_slack
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T09:44:01.049365+00:00
-- url     : https://prove2.me/submissions/9dd04d6c-8aae-4ea0-a64c-51604116d51f

import Mathlib
import Theorems.hex_8e.hex_b5.Thm_FairShareAlmostAll_Slack_ordered_reduction
import Theorems.hex_9b.hex_dd.Thm_FairShareAlmostAll_Slack_aps_certificates
import Theorems.hex_74.hex_e9.Thm_FairShareAlmostAll_Slack_configuration_feasibility
import Theorems.hex_11.hex_00.Thm_FairShareAlmostAll_Slack_configuration_vertex
import Theorems.hex_d7.hex_60.Thm_FairShareAlmostAll_Slack_realize_configurations
import Theorems.hex_9c.hex_ea.Thm_FairShareAlmostAll_Slack_serve_fractional_agents

open FairShareAlmostAll.Slack AnyPriceShare.Bidding

namespace FSAAMain

lemma addVal_mono_of_nonneg {m : ℕ} (v : Fin m → ℝ) (hv : ∀ g, 0 ≤ v g)
    {P Q : Finset (Fin m)} (h : P ⊆ Q) : addVal v P ≤ addVal v Q := by
  unfold addVal
  exact Finset.sum_le_sum_of_subset_of_nonneg h (fun g _ _ => hv g)

lemma addVal_nonneg {m : ℕ} (v : Fin m → ℝ) (hv : ∀ g, 0 ≤ v g) (P : Finset (Fin m)) :
    0 ≤ addVal v P := by
  unfold addVal
  exact Finset.sum_nonneg (fun g _ => hv g)

lemma capped_nonneg {n m : ℕ} (X : Instance n m) (i : Fin n) (hi : i ∈ active X) (g : Fin m) :
    0 ≤ capped X i g := by
  have ht : 0 < target X i := by
    unfold active at hi; simpa using hi
  unfold capped
  exact le_min (div_nonneg (X.value_nonneg i g) ht.le) zero_le_one

lemma cappedValue_mono {n m : ℕ} (X : Instance n m) (i : Fin n) (hi : i ∈ active X)
    {P Q : Finset (Fin m)} (h : P ⊆ Q) : cappedValue X i P ≤ cappedValue X i Q := by
  unfold cappedValue
  exact addVal_mono_of_nonneg _ (capped_nonneg X i hi) h

lemma target_le_of_capped {n m : ℕ} (X : Instance n m) (i : Fin n) (hi : i ∈ active X)
    (P : Finset (Fin m)) (hP : 1 ≤ cappedValue X i P) :
    target X i ≤ addVal (X.value i) P := by
  have ht : 0 < target X i := by
    unfold active at hi; simpa using hi
  have h1 : cappedValue X i P ≤ addVal (X.value i) P / target X i := by
    unfold cappedValue addVal capped
    rw [Finset.sum_div]
    exact Finset.sum_le_sum (fun g _ => min_le_left _ _)
  have h2 : 1 ≤ addVal (X.value i) P / target X i := le_trans hP h1
  rwa [le_div_iff₀ ht, one_mul] at h2

lemma request_nonneg {n m : ℕ} (X : Instance n m) (q j : ℕ) (i : Fin n) (hi : i ∈ active X)
    (P : Finset (Fin m)) : 0 ≤ request X q j i P := by
  unfold request
  split_ifs
  · positivity
  · apply mul_nonneg (by positivity)
    unfold tailFraction
    split_ifs with h
    · apply div_nonneg _ h.le
      unfold cappedValue
      exact addVal_nonneg _ (capped_nonneg X i hi) _
    · exact le_rfl

lemma partial_to_total {n m : ℕ} (hn : 0 < n) (v : Fin n → Fin m → ℝ) (hv : ∀ i g, 0 ≤ v i g)
    (A : Fin n → Finset (Fin m)) (hA : PartialAllocation A) :
    ∃ σ : Fin m → Fin n, ∀ i, addVal (v i) (A i) ≤ addVal (v i) (allocBundle σ i) := by
  classical
  let σ : Fin m → Fin n := fun g => if h : ∃ i, g ∈ A i then Classical.choose h else ⟨0, hn⟩
  refine ⟨σ, fun i => addVal_mono_of_nonneg _ (hv i) ?_⟩
  intro g hg
  have hex : ∃ i, g ∈ A i := ⟨i, hg⟩
  have hσ : σ g = Classical.choose hex := by simp [σ, hex]
  have hc := Classical.choose_spec hex
  unfold allocBundle
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hσ]
  by_contra hne
  exact Finset.disjoint_left.mp (hA _ _ hne) hc hg

/-- The default law: a point mass at the empty bundle. -/
noncomputable def deltaLaw (m : ℕ) : FiniteLaw (Finset (Fin m)) :=
  ⟨fun P => if P = ∅ then 1 else 0, by intro P; split_ifs <;> norm_num, by simp⟩

lemma slack_numerics (ε : ℝ) (hε : 0 < ε) (hεhalf : ε ≤ 1 / 2) :
    16 ≤ ⌊8 / ε⌋₊ ∧
    ε ^ 2 / (2048 * Real.log (8 / ε)) ≤ cap ⌊8 / ε⌋₊ ∧
    cap ⌊8 / ε⌋₊ ≤ 1 / ((⌊8 / ε⌋₊ : ℕ) : ℝ) ^ 2 ∧
    15 / (2 * ((⌊8 / ε⌋₊ : ℕ) : ℝ)) ≤ ε := by
  set q := ⌊8 / ε⌋₊ with hqdef
  have h8 : (16 : ℝ) ≤ 8 / ε := by
    rw [le_div_iff₀ hε]; linarith
  have hq16 : 16 ≤ q := by
    rw [hqdef]; exact Nat.le_floor (by exact_mod_cast h8)
  have hq16r : (16 : ℝ) ≤ q := by exact_mod_cast hq16
  have hqle : (q : ℝ) ≤ 8 / ε := Nat.floor_le (by positivity)
  have hqgt : 8 / ε < (q : ℝ) + 1 := Nat.lt_floor_add_one _
  have hqpos : (0 : ℝ) < q := by linarith
  have hlogq : 1 ≤ Real.log q := by
    rw [Real.le_log_iff_exp_le hqpos]
    have := Real.exp_one_lt_d9
    linarith
  have hlogle : Real.log q ≤ Real.log (8 / ε) := Real.log_le_log hqpos hqle
  refine ⟨hq16, ?_, ?_, ?_⟩
  · unfold cap
    have hpos : 0 < 32 * (q : ℝ) ^ 2 * Real.log q := by positivity
    have hL8 : 0 < Real.log (8 / ε) := Real.log_pos (by linarith)
    rw [div_le_div_iff₀ (by positivity) hpos, one_mul]
    have hq2 : (q : ℝ) ^ 2 * ε ^ 2 ≤ 64 := by
      have : (q : ℝ) * ε ≤ 8 := by rwa [le_div_iff₀ hε] at hqle
      nlinarith [mul_nonneg hqpos.le hε.le]
    have hL : 0 ≤ Real.log q := by linarith
    calc ε ^ 2 * (32 * (q : ℝ) ^ 2 * Real.log q)
        = 32 * ((q : ℝ) ^ 2 * ε ^ 2) * Real.log q := by ring
      _ ≤ 32 * 64 * Real.log (8 / ε) := by
          apply mul_le_mul (by linarith) hlogle hL (by norm_num)
      _ = 2048 * Real.log (8 / ε) := by ring
  · unfold cap
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith [sq_nonneg (q : ℝ)]
  · rw [div_le_iff₀ (by positivity)]
    have : 8 < ((q : ℝ) + 1) * ε := by rwa [div_lt_iff₀ hε] at hqgt
    nlinarith

end FSAAMain

open FSAAMain in
theorem solution {n m : ℕ} (X : Instance n m) (hn : 2 ≤ n)
    (ε : ℝ) (hε : 0 < ε) (hεhalf : ε ≤ 1 / 2)
    (hW : totalEntitlement X ≤ 1 - ε)
    (hb : ∀ i, X.entitlement i ≤ ε^2 / (2048 * Real.log (8 / ε))) :
    ∃ σ : Fin m → Fin n, ∀ i,
      target X i ≤ AnyPriceShare.Bidding.addVal (X.value i)
        (AnyPriceShare.Bidding.allocBundle σ i) := by
  classical
  have hord := ordered_reduction X hn
  let Y : Instance n m :=
    { value := orderedValue X
      entitlement := X.entitlement
      value_nonneg := hord.1
      entitlement_pos := X.entitlement_pos
      entitlement_le_one := X.entitlement_le_one }
  have hYt : ∀ i, target Y i = target X i := fun i => hord.2.2.2.1 i
  have hYW : totalEntitlement Y = totalEntitlement X := rfl
  -- it suffices to find a partial allocation for the ordered instance
  suffices hsuff : ∃ B : Fin n → Finset (Fin m), PartialAllocation B ∧
      ∀ i, target Y i ≤ addVal (Y.value i) (B i) by
    obtain ⟨B, hBp, hBv⟩ := hsuff
    obtain ⟨A, hAp, hAv⟩ := hord.2.2.2.2 B hBp
    obtain ⟨σ, hσ⟩ := partial_to_total (by omega) X.value X.value_nonneg A hAp
    refine ⟨σ, fun i => ?_⟩
    have := hBv i
    rw [hYt] at this
    exact le_trans this (le_trans (hAv i) (hσ i))
  have hinact : ∀ i, i ∉ active Y → ∀ P, target Y i ≤ addVal (Y.value i) P := by
    intro i hi P
    have : ¬ 0 < target Y i := by
      intro h; apply hi; unfold active; simp [h]
    exact le_trans (not_lt.mp this) (addVal_nonneg _ (Y.value_nonneg i) P)
  by_cases hact : (active Y).Nonempty
  swap
  · refine ⟨fun _ => ∅, fun _ _ _ => by simp, fun i => hinact i ?_ _⟩
    intro hi; exact hact ⟨i, hi⟩
  obtain ⟨h16, hcap, hcapq, hslack⟩ := slack_numerics ε hε hεhalf
  set q := ⌊8 / ε⌋₊ with hqdef
  have hW1 : totalEntitlement Y ≤ 1 := by rw [hYW]; linarith
  have hS : SlackAssumptions Y q := by
    refine ⟨⟨hn, h16, hW1, fun i => le_trans (hb i) (le_trans hcap hcapq), hact,
      hord.2.1⟩, fun i => le_trans (hb i) hcap, ?_⟩
    rw [hYW]; linarith
  -- certificates
  have hcert : ∀ i, ∃ D : FiniteLaw (Finset (Fin m)), i ∈ active Y →
      certificate (Y.value i) (Y.entitlement i) (target Y i) D := by
    intro i
    by_cases hi : i ∈ active Y
    · have ht : 0 < target Y i := by unfold active at hi; simpa using hi
      obtain ⟨D, hD⟩ := (aps_certificates Y hn hW1 i (target Y i) ht.le).mp le_rfl
      exact ⟨D, fun _ => hD⟩
    · exact ⟨deltaLaw m, fun h => absurd h hi⟩
  choose D hD using hcert
  obtain ⟨x, hx⟩ := configuration_vertex Y q hS D hD
  have hfeas := configuration_feasibility Y q hS D hD
  have hxF := hx.1
  -- integral agents and their configurations
  set I := integralAgents Y q D x with hIdef
  have hmemI : ∀ i, i ∈ I ↔ i ∈ active Y ∧ ∃ P ∈ configurationSupport q (D i), x i P = 1 := by
    intro i; rw [hIdef]; unfold integralAgents; simp
  let P : Fin n → Finset (Fin m) := fun i =>
    if h : ∃ P ∈ configurationSupport q (D i), x i P = 1 then Classical.choose h else ∅
  have hPspec : ∀ i ∈ I, P i ∈ configurationSupport q (D i) ∧ x i (P i) = 1 := by
    intro i hi
    have h := ((hmemI i).mp hi).2
    have : P i = Classical.choose h := by simp [P, h]
    rw [this]
    exact Classical.choose_spec h
  have hIact : I ⊆ active Y := fun i hi => ((hmemI i).mp hi).1
  have hPconf : ∀ i ∈ I, Configuration Y q i (P i) :=
    fun i hi => (hfeas.1 i (hIact hi)).2.2.2.2 (P i) (hPspec i hi).1
  have hreq : ∀ j ∈ Finset.Icc 2 (bucketCount q m),
      ∑ i ∈ I, request Y q j i (P i) ≤ (ordinaryBucket q m (j - 1)).card := by
    intro j hj
    refine le_trans ?_ (hxF.2.2.2 j hj)
    calc ∑ i ∈ I, request Y q j i (P i)
        = ∑ i ∈ I, request Y q j i (P i) * x i (P i) := by
          apply Finset.sum_congr rfl; intro i hi; rw [(hPspec i hi).2, mul_one]
      _ ≤ ∑ i ∈ I, ∑ Q ∈ configurationSupport q (D i), request Y q j i Q * x i Q := by
          apply Finset.sum_le_sum; intro i hi
          exact Finset.single_le_sum (f := fun Q => request Y q j i Q * x i Q)
            (fun Q _ => mul_nonneg (request_nonneg Y q j i (hIact hi) Q) (hxF.1 i Q))
            (hPspec i hi).1
      _ ≤ ∑ i ∈ active Y, ∑ Q ∈ configurationSupport q (D i), request Y q j i Q * x i Q := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hIact
          intro i hi _
          exact Finset.sum_nonneg
            (fun Q _ => mul_nonneg (request_nonneg Y q j i hi Q) (hxF.1 i Q))
  obtain ⟨B, hBp, hBout, hBval, _hBsub, hBdisj⟩ :=
    realize_configurations Y q hS.1 I hIact P hPconf hreq
  obtain ⟨A, hAp, hAout, hAin⟩ := serve_fractional_agents Y q hS D hD x hx
  have hfrac : ∀ i, i ∈ fractionalAgents Y q D x ↔ i ∈ active Y ∧ i ∉ I := by
    intro i; unfold fractionalAgents; rw [Finset.mem_sdiff]
  refine ⟨fun i => B i ∪ A i, ?_, ?_⟩
  · intro i k hik
    have hBA : ∀ a b, Disjoint (B a) (A b) := by
      intro a b
      by_cases hb : b ∈ fractionalAgents Y q D x
      · have hsub := (hAin b hb).1
        have hd := hBdisj a
        refine Finset.disjoint_of_subset_right hsub ?_
        exact Finset.disjoint_of_subset_right
          (fun g hg => Finset.mem_union_left _ (Finset.mem_union_left _ hg)) hd
      · rw [hAout b hb]; exact Finset.disjoint_empty_right _
    rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
    exact ⟨⟨hBp i k hik, hBA i k⟩, ⟨(hBA k i).symm, hAp i k hik⟩⟩
  · intro i
    by_cases hi : i ∈ active Y
    · apply target_le_of_capped Y i hi
      by_cases hiI : i ∈ I
      · have h1 := (hPconf i hiI).1
        have h2 := hBval i hiI
        exact le_trans (le_trans h1 h2) (cappedValue_mono Y i hi Finset.subset_union_left)
      · have hF : i ∈ fractionalAgents Y q D x := (hfrac i).mpr ⟨hi, hiI⟩
        exact le_trans (hAin i hF).2 (cappedValue_mono Y i hi Finset.subset_union_right)
    · exact hinact i hi _
