-- Prove2me | solution 1 for GirthFiltering.RandomFiltering.approximate_girth_guarantee
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:03:55.965214+00:00
-- url     : https://prove2.me/submissions/fbf99f02-14c8-4a5f-be90-abf5bf23ac3a

import Theorems.hex_b0.hex_fa.Thm_GirthFiltering_RandomFiltering_select_spec
import Theorems.hex_3f.hex_19.Thm_GirthFiltering_RandomFiltering_findThreshold_spec
import Theorems.hex_b5.hex_c6.Thm_GirthFiltering_RandomFiltering_edgeList_bridge
import Theorems.hex_13.hex_ea.Thm_GirthFiltering_RandomFiltering_prepare_spec
import Theorems.hex_3d.hex_5d.Thm_GirthFiltering_RandomFiltering_estimator_guarantee
import Theorems.hex_89.hex_9c.Thm_GirthFiltering_RandomFiltering_large_factor_bound
import Theorems.hex_97.hex_d8.Thm_GirthFiltering_RandomFiltering_fixed_factor_bound
open scoped ENNReal
open GirthFiltering.RandomFiltering

theorem solution :
    ∃ C : ℝ, 0 < C ∧
    -- Correctness and deterministic linear cost of the actual selector.
    (∀ (xs : List EReal) (k : ℕ), k < xs.length →
      IsOrderStatistic xs k (runCharged (select xs k)).1 ∧
      ((runCharged (select xs k)).2 : ℝ) ≤ C * (xs.length + 1 : ℕ)) ∧
    -- Algorithm 2 is the cycle bottleneck on every finite real label tape.
    (∀ (G : WeightedGraph), VehicleRoutingSurvey.Routing.Undirected G →
      ∀ X : Fin G.q → ℝ,
        (runCharged (findThreshold (edgeList G X))).1 =
          criticalThreshold G (fun e => (X e : EReal)) ∧
        criticalThreshold G (fun e => (X e : EReal)) = filterThreshold G X ∧
        (∀ t : ℝ, (t : EReal) ≤ criticalThreshold G (fun e => (X e : EReal)) ↔
          Survives G X t) ∧
        ((runCharged (findThreshold (edgeList G X))).2 : ℝ) ≤ C * (G.q + 1 : ℕ)) ∧
    (∀ (G : WeightedGraph), Admissible G →
      -- Exact preprocessing semantics, including every forest and zero cycle.
      ((runCharged (prepare G)).1 = .forest ↔ girth G = ⊤) ∧
      ((runCharged (prepare G)).1 = .zeroCycle ↔ girth G = 0) ∧
      ((runCharged (prepare G)).2 : ℝ) ≤ C * (G.q + 1 : ℕ) ∧
      (∀ (nv : ℕ) (es : List ActiveEdge),
        (runCharged (prepare G)).1 = .positive nv es →
        0 < nv ∧ es ≠ [] ∧ nv ≤ G.n ∧ es.length ≤ G.q ∧
        (∀ e ∈ es, 0 < e.weight) ∧
        (∀ X : Fin G.q → ℝ,
          (runCharged (do findThreshold (← sampleEdges G es X))).1 =
            criticalThreshold G (zeroExtendedLabels G X) ∧
          ((runCharged (do findThreshold (← sampleEdges G es X))).2 : ℝ) ≤
            C * (G.q + 1 : ℕ))) ∧
      (∀ (s δ : ℝ), 0 < s → 0 < δ → δ < 1 →
        1 ≤ sampleCount s δ ∧ 1 ≤ sampleRank s δ ∧
        sampleRank s δ ≤ sampleCount s δ ∧
        (∀ ω : Tape G (sampleCount s δ),
          (executionCost G s δ ω : ℝ) ≤ C * (G.q + 1 : ℕ) * (sampleCount s δ : ℝ) ∧
          (executionCost G s δ ω : ℝ) ≤
            C * (G.q + 1 : ℕ) * Real.exp s * Real.log (2 / δ)) ∧
        (G.q = 0 → ∀ ω : Tape G (sampleCount s δ),
          (executionCost G s δ ω : ℝ) ≤ C) ∧
        (girth G = ⊤ → ∀ ω, estimate G s δ ω = ⊤) ∧
        (girth G = 0 → ∀ ω, estimate G s δ ω = 0) ∧
        (0 < girth G ∧ girth G < ⊤ →
          ENNReal.ofReal (1 - δ) ≤ trialLaw G (sampleCount s δ)
            {ω | Accurate G (1 + Real.log (sizeFactor G.n G.q) / s)
              (estimate G s δ ω)}) ∧
        (∀ (nv : ℕ) (es : List ActiveEdge),
          (runCharged (prepare G)).1 = .positive nv es →
          (∀ᵐ ω ∂trialLaw G (sampleCount s δ),
            (0 : EReal) < selectedThreshold G s δ ω ∧
            selectedThreshold G s δ ω < ⊤) ∧
          (∀ ω, (0 : EReal) < selectedThreshold G s δ ω →
            selectedThreshold G s δ ω < ⊤ →
            estimate G s δ ω = ENNReal.ofReal
              ((s + Real.log (sizeFactor nv es.length)) /
                (selectedThreshold G s δ ω).toReal)) ∧
          MeasurableSet (confidenceEvent G s δ nv es.length) ∧
          ENNReal.ofReal (1 - 2 * Real.exp
            (-(sampleCount s δ : ℝ) * Real.exp (-s) / 12)) ≤
              trialLaw G (sampleCount s δ) (confidenceEvent G s δ nv es.length) ∧
          ENNReal.ofReal (1 - δ) ≤
            trialLaw G (sampleCount s δ) (confidenceEvent G s δ nv es.length)))) ∧
    -- Uniform tuned envelope for every REAL k > 1; original input sizes.
    (∀ (k δ : ℝ), 1 < k → 0 < δ → δ < 1 →
      ∀ (G : WeightedGraph), Admissible G → 0 < G.q →
        0 < tunedParameter G k ∧
        (0 < girth G ∧ girth G < ⊤ →
          ENNReal.ofReal (1 - δ) ≤ trialLaw G (sampleCount (tunedParameter G k) δ)
            {ω | Accurate G k (estimate G (tunedParameter G k) δ ω)}) ∧
        ∀ ω : Tape G (sampleCount (tunedParameter G k) δ),
          (executionCost G (tunedParameter G k) δ ω : ℝ) ≤
            C * (G.q + 1 : ℕ) *
              Real.rpow (sizeFactor G.n G.q) (1 / (k - 1)) * Real.log (2 / δ)) ∧
    -- Fixed-k constants may depend on k and delta, before the graph and weights.
    (∀ (k δ : ℝ), 1 < k → 0 < δ → δ < 1 →
      ∃ D : ℝ, 0 < D ∧ ∀ (G : WeightedGraph), Admissible G → 0 < G.q →
        ∀ ω : Tape G (sampleCount (tunedParameter G k) δ),
          (executionCost G (tunedParameter G k) δ ω : ℝ) ≤
            D * Real.rpow (G.q : ℝ) (1 + 2 / (k - 1)) *
              Real.rpow (G.n : ℝ) (1 / (k - 1))) ∧
    -- The full n-dependent large-factor specialization, exponent exactly 5/c.
    (∀ (c δ : ℝ), 5 < c → 0 < δ → δ < 1 →
      ∃ D : ℝ, 0 < D ∧ ∃ n₀ : ℕ, ∀ (G : WeightedGraph), Admissible G →
        n₀ ≤ G.n → G.q ≤ G.n ^ 2 →
        0 < Real.log (Real.log (G.n : ℝ)) ∧ 1 < highFactor G.n c ∧
        0 < tunedParameter G (highFactor G.n c) ∧
        (∀ ω : Tape G (sampleCount (tunedParameter G (highFactor G.n c)) δ),
          (executionCost G (tunedParameter G (highFactor G.n c)) δ ω : ℝ) ≤
            D * (G.q : ℝ) * Real.rpow (Real.log (G.n : ℝ)) (5 / c)) ∧
        (0 < girth G ∧ girth G < ⊤ →
          ENNReal.ofReal (1 - δ) ≤
            trialLaw G (sampleCount (tunedParameter G (highFactor G.n c)) δ)
              {ω | Accurate G (highFactor G.n c)
                (estimate G (tunedParameter G (highFactor G.n c)) δ ω)})) := by
  obtain ⟨C1, hC1, -, h1⟩ := select_spec
  obtain ⟨C5, hC5, h5⟩ := findThreshold_spec
  obtain ⟨C7, hC7, h7⟩ := prepare_spec
  obtain ⟨C13, hC13, h13⟩ := estimator_guarantee
  set C : ℝ := max (max C1 C5) (max C7 C13) with hCdef
  have hC1C : C1 ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
  have hC5C : C5 ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
  have hC7C : C7 ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  have hC13C : C13 ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
  have hCpos : 0 < C := lt_of_lt_of_le hC1 hC1C
  have hn_of_q : ∀ G : WeightedGraph, 0 < G.q → 0 < G.n := fun G hq =>
    lt_of_le_of_lt (Nat.zero_le _) (G.tail ⟨0, hq⟩).isLt
  have hsF : ∀ G : WeightedGraph, 0 < G.q → 1 < sizeFactor G.n G.q := by
    intro G hq
    have hn := hn_of_q G hq
    unfold sizeFactor
    have h1 : (1:ℝ) ≤ G.q := by exact_mod_cast hq
    have h2 : (1:ℝ) ≤ G.n := by exact_mod_cast hn
    have h3 : (1:ℝ) ≤ (G.q:ℝ) * G.n := by nlinarith
    nlinarith
  have hlog2 : ∀ δ : ℝ, 0 < δ → δ < 1 → 0 < Real.log (2 / δ) := fun δ h0 h1 =>
    Real.log_pos (by rw [lt_div_iff₀ h0]; linarith)
  have htuned : ∀ (k δ : ℝ), 1 < k → 0 < δ → δ < 1 →
      ∀ (G : WeightedGraph), Admissible G → 0 < G.q →
        0 < tunedParameter G k ∧
        (0 < girth G ∧ girth G < ⊤ →
          ENNReal.ofReal (1 - δ) ≤ trialLaw G (sampleCount (tunedParameter G k) δ)
            {ω | Accurate G k (estimate G (tunedParameter G k) δ ω)}) ∧
        ∀ ω : Tape G (sampleCount (tunedParameter G k) δ),
          (executionCost G (tunedParameter G k) δ ω : ℝ) ≤
            C * (G.q + 1 : ℕ) *
              Real.rpow (sizeFactor G.n G.q) (1 / (k - 1)) * Real.log (2 / δ) := by
    intro k δ hk hδ0 hδ1 G hG hq
    have hsF1 := hsF G hq
    have hlog : 0 < Real.log (sizeFactor G.n G.q) := Real.log_pos hsF1
    have hk1 : 0 < k - 1 := by linarith
    have hs : 0 < tunedParameter G k := by unfold tunedParameter; positivity
    obtain ⟨-, -, -, hcost, -, -, -, hacc, -⟩ := h13 G hG (tunedParameter G k) δ hs hδ0 hδ1
    have hfac : 1 + Real.log (sizeFactor G.n G.q) / tunedParameter G k = k := by
      unfold tunedParameter
      field_simp
      ring
    refine ⟨hs, ?_, ?_⟩
    · intro hg
      have := hacc hg
      rwa [hfac] at this
    · intro ω
      have h := (hcost ω).2
      have hexp : Real.exp (tunedParameter G k) =
          Real.rpow (sizeFactor G.n G.q) (1 / (k - 1)) := by
        show _ = sizeFactor G.n G.q ^ (1 / (k - 1))
        rw [Real.rpow_def_of_pos (by linarith)]
        unfold tunedParameter
        ring_nf
      have hl := (hlog2 δ hδ0 hδ1).le
      calc (executionCost G (tunedParameter G k) δ ω : ℝ)
          ≤ C13 * (G.q + 1 : ℕ) * Real.exp (tunedParameter G k) * Real.log (2 / δ) := h
        _ ≤ C * (G.q + 1 : ℕ) * Real.exp (tunedParameter G k) * Real.log (2 / δ) := by
          gcongr
        _ = _ := by rw [hexp]
  refine ⟨C, hCpos, ?_, ?_, ?_, htuned, ?_, ?_⟩
  · intro xs k hk
    obtain ⟨h1a, h1b⟩ := h1 xs k hk
    exact ⟨h1a, le_trans h1b (by gcongr)⟩
  · intro G hU X
    obtain ⟨-, hv, hc⟩ := h5 (edgeList G X)
    obtain ⟨-, -, hb3, hb4⟩ := edgeList_bridge G
    have hlen : (edgeList G X).length = G.q := by simp [edgeList]
    refine ⟨hv.trans (hb3 X), (hb4 X).1, (hb4 X).2, ?_⟩
    rw [hlen] at hc
    exact le_trans hc (by gcongr)
  · intro G hG
    obtain ⟨-, hf, hz, hc, hpos⟩ := h7 G hG
    refine ⟨hf, hz, le_trans hc (by gcongr), ?_, ?_⟩
    · intro nv es hp
      obtain ⟨a1, a2, a3, a4, a5, -, -, -, -, -, a11⟩ := hpos nv es hp
      exact ⟨a1, a2, a3, a4, a5, fun X => ⟨(a11 X).2.1, le_trans (a11 X).2.2 (by gcongr)⟩⟩
    · intro s δ hs hδ0 hδ1
      obtain ⟨b1, b2, b3, bcost, bq0, bt, bz, bacc, bpos⟩ := h13 G hG s δ hs hδ0 hδ1
      have hl := (hlog2 δ hδ0 hδ1).le
      refine ⟨b1, b2, b3, fun ω => ⟨le_trans (bcost ω).1 (by gcongr),
        le_trans (bcost ω).2 (by gcongr)⟩, fun hq ω => le_trans (bq0 hq ω) hC13C,
        bt, bz, bacc, bpos⟩
  · intro k δ hk hδ0 hδ1
    have hl := hlog2 δ hδ0 hδ1
    have h24 : 0 < Real.rpow 24 (1 / (k - 1)) := Real.rpow_pos_of_pos (by norm_num) _
    refine ⟨C * Real.log (2 / δ) * (2 * Real.rpow 24 (1 / (k - 1))), by positivity, ?_⟩
    intro G hG hq ω
    have hn := hn_of_q G hq
    have h := (htuned k δ hk hδ0 hδ1 G hG hq).2.2 ω
    have hff := fixed_factor_bound k hk G.n G.q hn hq
    calc (executionCost G (tunedParameter G k) δ ω : ℝ)
        ≤ C * (G.q + 1 : ℕ) * Real.rpow (sizeFactor G.n G.q) (1 / (k - 1)) *
            Real.log (2 / δ) := h
      _ = C * Real.log (2 / δ) *
            (((G.q : ℝ) + 1) * Real.rpow (sizeFactor G.n G.q) (1 / (k - 1))) := by
          push_cast; ring
      _ ≤ C * Real.log (2 / δ) * (2 * Real.rpow 24 (1 / (k - 1)) *
            Real.rpow (G.q : ℝ) (1 + 2 / (k - 1)) * Real.rpow (G.n : ℝ) (1 / (k - 1))) := by
          gcongr
      _ = _ := by ring
  · intro c δ hc hδ0 hδ1
    obtain ⟨D0, hD0, n₀, hb⟩ := large_factor_bound c hc
    have hl := hlog2 δ hδ0 hδ1
    refine ⟨C * Real.log (2 / δ) * 2 * D0, by positivity, max n₀ 1, ?_⟩
    intro G hG hn hqn
    have hn1 : 1 ≤ G.n := le_trans (le_max_right _ _) hn
    have hq : 0 < G.q := by
      obtain ⟨e, -⟩ := hG.2.2 ⟨0, hn1⟩
      exact lt_of_le_of_lt (Nat.zero_le _) e.isLt
    obtain ⟨hll, hk, hrp⟩ := hb G.n G.q (le_trans (le_max_left _ _) hn) hq hqn
    obtain ⟨hs, hacc, hcost⟩ := htuned (highFactor G.n c) δ hk hδ0 hδ1 G hG hq
    refine ⟨hll, hk, hs, ?_, hacc⟩
    intro ω
    have h := hcost ω
    have hq1 : (((G.q + 1 : ℕ) : ℝ)) ≤ 2 * G.q := by
      push_cast
      have : (1:ℝ) ≤ G.q := by exact_mod_cast hq
      linarith
    have hsF0 : 0 ≤ sizeFactor G.n G.q := (hsF G hq).le.trans' zero_le_one
    have hr0 : 0 ≤ Real.rpow (sizeFactor G.n G.q) (1 / (highFactor G.n c - 1)) :=
      Real.rpow_nonneg hsF0 _
    calc (executionCost G (tunedParameter G (highFactor G.n c)) δ ω : ℝ)
        ≤ C * (G.q + 1 : ℕ) * Real.rpow (sizeFactor G.n G.q) (1 / (highFactor G.n c - 1)) *
            Real.log (2 / δ) := h
      _ ≤ C * (2 * G.q) * (D0 * Real.rpow (Real.log (G.n : ℝ)) (5 / c)) * Real.log (2 / δ) := by
          gcongr
      _ = _ := by ring
