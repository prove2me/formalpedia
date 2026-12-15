-- Prove2me | solution 1 for UncrowdedColoring.lemma_4_9
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T02:45:50.286406+00:00
-- url     : https://prove2.me/submissions/dfc73e07-49aa-4f0c-8b49-f2791e62e9ec

import Mathlib
import Definitions.hex_a0.hex_34.Def_UncrowdedColoring_SatisfiesP
import Definitions.hex_d8.hex_13.Def_UncrowdedColoring_trialLaw

open scoped Classical

open UncrowdedColoring MeasureTheory

lemma coin_true_le (p : ℝ) (hp : 0 ≤ p) : (coin p) {true} ≤ ENNReal.ofReal p := by
  rw [← ofReal_measureReal]
  apply ENNReal.ofReal_le_ofReal
  unfold coin
  rw [ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_notMem _ (by measurability) (by simp) (by simp)]
  rw [Set.coe_projIcc]
  exact max_le hp (min_le_right _ _)

lemma unif_le (s : Finset ℕ) (c : ℕ) (hc : c ∈ s) (q : ℝ) (hq : 0 < q) (hs : s.card = ⌈q⌉₊) :
    (uniformColour s) {c} ≤ ENNReal.ofReal (1 / q) := by
  unfold uniformColour
  have hne : s.Nonempty := ⟨c, hc⟩
  rw [dif_pos hne, PMF.toMeasure_apply_singleton _ _ (by measurability),
    PMF.uniformOfFinset_apply_of_mem _ hc, hs, one_div, ENNReal.ofReal_inv_of_pos hq]
  apply ENNReal.inv_le_inv.2
  rw [ENNReal.ofReal_le_iff_le_toReal (by simp)]
  simpa using Nat.le_ceil q

lemma edge_prob {V : Type} (U : Finset V) (L : V → Finset ℕ) (ε d : ℝ) (S : Finset V) (hS : S ⊆ U)
    (c : ℕ) (q : ℝ) (hq : 0 < q) (hα : 0 ≤ alpha ε d)
    (hL : ∀ u ∈ S, c ∈ L u ∧ (L u).card = ⌈q⌉₊) :
    (actColLaw U L ε d) {x | ∀ u ∈ S, u ∈ activeSet x.1 ∧ colourRead x.2 u = c} ≤
      ENNReal.ofReal ((alpha ε d / q) ^ S.card) := by
  set S1 : Set (↥U → Bool) := Set.pi Set.univ (fun u => if (u : V) ∈ S then {true} else Set.univ)
  set S2 : Set (↥U → ℕ) := Set.pi Set.univ (fun u => if (u : V) ∈ S then {c} else Set.univ)
  have hsub : {x : ActColSpace U | ∀ u ∈ S, u ∈ activeSet x.1 ∧ colourRead x.2 u = c} ⊆ S1 ×ˢ S2 := by
    intro x hx
    refine ⟨fun u _ => ?_, fun u _ => ?_⟩
    · by_cases hu : (u : V) ∈ S
      · simp only [hu, if_true, Set.mem_singleton_iff]
        obtain ⟨⟨h, ha⟩, _⟩ := hx u hu
        exact ha
      · simp [hu]
    · by_cases hu : (u : V) ∈ S
      · simp only [hu, if_true, Set.mem_singleton_iff]
        have := (hx u hu).2
        unfold colourRead at this
        rw [dif_pos u.2] at this
        exact this
      · simp [hu]
  have hcard : (Finset.univ.filter (fun u : ↥U => (u : V) ∈ S)).card = S.card := by
    rw [← Finset.card_map (Function.Embedding.subtype (· ∈ U))]
    congr 1
    ext b
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hb; exact ⟨⟨b, hS hb⟩, hb, rfl⟩
  calc (actColLaw U L ε d) {x | ∀ u ∈ S, u ∈ activeSet x.1 ∧ colourRead x.2 u = c}
      ≤ (actColLaw U L ε d) (S1 ×ˢ S2) := measure_mono hsub
    _ = (∏ u : ↥U, coin (alpha ε d) (if (u : V) ∈ S then {true} else Set.univ)) *
        (∏ u : ↥U, uniformColour (L u) (if (u : V) ∈ S then {c} else Set.univ)) := by
        unfold actColLaw
        rw [Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]
    _ = ∏ u : ↥U, (coin (alpha ε d) (if (u : V) ∈ S then {true} else Set.univ) *
          uniformColour (L u) (if (u : V) ∈ S then {c} else Set.univ)) := Finset.prod_mul_distrib.symm
    _ ≤ ∏ u : ↥U, (if (u : V) ∈ S then ENNReal.ofReal (alpha ε d / q) else 1) := by
        apply Finset.prod_le_prod'
        intro u _
        by_cases hu : (u : V) ∈ S
        · simp only [hu, if_true]
          have h1 := coin_true_le (alpha ε d) hα
          have h2 := unif_le (L u) c (hL u hu).1 q hq (hL u hu).2
          calc _ ≤ ENNReal.ofReal (alpha ε d) * ENNReal.ofReal (1 / q) := mul_le_mul' h1 h2
            _ = ENNReal.ofReal (alpha ε d / q) := by
              rw [← ENNReal.ofReal_mul hα]; congr 1; ring
        · rw [if_neg hu, if_neg hu, if_neg hu, measure_univ, measure_univ, one_mul]
    _ = ENNReal.ofReal ((alpha ε d / q) ^ S.card) := by
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, hcard,
          ENNReal.ofReal_pow (div_nonneg hα hq.le)]

theorem solution (k : ℕ) (hk : 2 ≤ k) (ε : ℝ) (hε : 0 < ε) (hε₁ : ε < 1) :
    ∃ d₀ : ℕ, ∀ d : ℝ, (d₀ : ℝ) ≤ d →
      ∀ (V : Type) (U : Finset V) (L : V → Finset ℕ) (F : ℕ → Finset (Finset V)) (i : ℕ),
        i + 1 ≤ numSteps ε d → IsRestrictionFamily U L F → SatisfiesP k ε d i U L F →
        ∀ v ∈ U, ∀ c ∈ L v,
          discardProb U L F ε d v c ≤
              ∑ ℓ ∈ Finset.Icc 2 k,
                (ellDegree (F c) ℓ v : ℝ) * (alpha ε d / qSeq k ε d i) ^ (ℓ - 1) ∧
            ∑ ℓ ∈ Finset.Icc 2 k,
                (ellDegree (F c) ℓ v : ℝ) * (alpha ε d / qSeq k ε d i) ^ (ℓ - 1) ≤
              1 - keep k ε d i := by
  refine ⟨1, fun d hd V U L F i _ hfam hP v hv c hc => ?_⟩
  obtain ⟨_, ⟨hrank, _, _⟩, hQ2, hQ3⟩ := hP
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hα : 0 ≤ alpha ε d := by
    unfold alpha eta
    exact div_nonneg (by linarith) (Real.log_nonneg hd1)
  set q := qSeq k ε d i with hqdef
  have hq : 0 < q := by
    have h1 : 0 < (L v).card := Finset.card_pos.2 ⟨c, hc⟩
    rw [hQ2 v hv] at h1
    exact Nat.ceil_pos.1 h1
  have hA : 0 ≤ alpha ε d / q := div_nonneg hα hq.le
  have hcol : c ∈ colours U L := by
    simp only [colours, Finset.mem_biUnion]; exact ⟨v, hv, hc⟩
  have hcard2 : ∀ e ∈ F c, 2 ≤ e.card ∧ e.card ≤ k := by
    intro e he
    have := hrank (e : Set V) ⟨c, hcol, e, he, rfl⟩
    rwa [Set.ncard_coe_finset] at this
  constructor
  · set G := (F c).filter (fun e => v ∈ e) with hG
    have hsub : {x : ActColSpace U | IsDiscarded F (activeSet x.1) (colourRead x.2) v c} ⊆
        ⋃ e ∈ G, {x : ActColSpace U | ∀ u ∈ e.erase v, u ∈ activeSet x.1 ∧ colourRead x.2 u = c} := by
      rintro x ⟨e, he, hve, hall⟩
      simp only [Set.mem_iUnion]
      exact ⟨e, by simp [hG, he, hve], hall⟩
    have hle : (actColLaw U L ε d) {x | IsDiscarded F (activeSet x.1) (colourRead x.2) v c} ≤
        ENNReal.ofReal (∑ e ∈ G, (alpha ε d / q) ^ (e.card - 1)) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun e _ => pow_nonneg hA _)]
      refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
      apply Finset.sum_le_sum
      intro e he
      rw [hG, Finset.mem_filter] at he
      obtain ⟨heU, hec⟩ := hfam c hcol e he.1
      have := edge_prob U L ε d (e.erase v) ((Finset.erase_subset _ _).trans heU) c q hq hα
        (fun u hu => ⟨hec u (Finset.mem_of_mem_erase hu), hQ2 u (heU (Finset.mem_of_mem_erase hu))⟩)
      rwa [Finset.card_erase_of_mem he.2] at this
    have hreal : discardProb U L F ε d v c ≤ ∑ e ∈ G, (alpha ε d / q) ^ (e.card - 1) :=
      ENNReal.toReal_le_of_le_ofReal (Finset.sum_nonneg (fun e _ => pow_nonneg hA _)) hle
    refine hreal.trans (le_of_eq ?_)
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun e : Finset V => e.card) (t := Finset.Icc 2 k)
      (fun e he => by
        rw [hG, Finset.mem_filter] at he
        exact Finset.mem_Icc.2 (hcard2 e he.1))]
    apply Finset.sum_congr rfl
    intro ℓ _
    have : G.filter (fun e => e.card = ℓ) = edgesOfSizeAt (F c) ℓ v := by
      ext e
      simp only [hG, edgesOfSizeAt, Finset.mem_filter]
      tauto
    rw [this, Finset.sum_congr rfl (fun e he => by
      have : e.card = ℓ := by
        simp only [edgesOfSizeAt, Finset.mem_filter] at he
        exact he.2.1
      rw [this] : ∀ e ∈ edgesOfSizeAt (F c) ℓ v, (alpha ε d / q) ^ (e.card - 1) = (alpha ε d / q) ^ (ℓ - 1))]
    rw [Finset.sum_const, nsmul_eq_mul]
    rfl
  · set A := alpha ε d / q with hAdef
    set γ := gammaSeq k ε d i with hγ
    set β := betaSeq k ε d i with hβ
    set t := tSeq k ε d i with ht
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    have hkeep : 1 - keep (n + 1) ε d i = A ^ n * t * ((γ + β) ^ n - γ ^ n) := by
      have : keep (n + 1) ε d i =
          1 - alpha ε d ^ n * t / q ^ n * ((γ + β) ^ n - γ ^ n) := rfl
      rw [this, hAdef, div_pow]
      ring
    have hbound : ∑ ℓ ∈ Finset.Icc 2 (n + 1), (ellDegree (F c) ℓ v : ℝ) * A ^ (ℓ - 1) ≤
        ∑ ℓ ∈ Finset.Icc 2 (n + 1), (((n + 1 - 1).choose (ℓ - 1) : ℝ) *
          (alpha ε d * γ / q) ^ (n + 1 - ℓ) * β ^ (ℓ - 1) * t) * A ^ (ℓ - 1) := by
      apply Finset.sum_le_sum
      intro ℓ hℓ
      rw [Finset.mem_Icc] at hℓ
      exact mul_le_mul_of_nonneg_right (hQ3 v hv c hc ℓ hℓ.1 hℓ.2) (pow_nonneg hA _)
    refine hbound.trans (le_of_eq ?_)
    rw [hkeep, add_comm γ β, add_pow, Finset.sum_range_succ']
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
      add_sub_cancel_right]
    have hIcc : Finset.Icc 2 (n + 1) = Finset.Ico 2 (n + 2) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    rw [hIcc, Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
    have hn2 : n + 2 - 2 = n := by omega
    rw [hn2]
    apply Finset.sum_congr rfl
    intro m hm
    rw [Finset.mem_range] at hm
    have e1 : n + 1 - 1 = n := by omega
    have e2 : 2 + m - 1 = m + 1 := by omega
    have e3 : n + 1 - (2 + m) = n - (m + 1) := by omega
    have e4 : A ^ n = A ^ (n - (m + 1)) * A ^ (m + 1) := by
      rw [← pow_add]; congr 1; omega
    have e5 : alpha ε d * γ / q = A * γ := by rw [hAdef]; ring
    rw [e1, e2, e3, e4, e5, mul_pow]
    ring
