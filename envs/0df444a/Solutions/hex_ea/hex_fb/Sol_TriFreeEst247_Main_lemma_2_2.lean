-- Prove2me | solution 1 for TriFreeEst247.Main.lemma_2_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:10:50.797568+00:00
-- url     : https://prove2.me/submissions/95172cf9-2262-4d20-9983-28fafe83f8a8

import Mathlib
import Theorems.hex_36.hex_14.Thm_TriFreeEst247_Main_lemma_2_4
import Theorems.hex_01.hex_e1.Thm_TriFreeEst247_Main_lemma_2_5

open scoped ENNReal

namespace TriFreeEst247.FFAux
open TriFreeEst247.Main QAlgorithms

def simT {n : ℕ} {A : Type} (r : Bool → Bool → Bool → (A × A × A → ℝ)) (f : ℝ → ℝ) :
    DecisionTree (Fin n × Fin n × Fin n) (A × A × A → ℝ) ℝ → DecisionTree (Fin n × Fin n) Bool ℝ
  | .leaf a => .leaf (f a)
  | .node p next => .node (p.1, p.2.1) (fun b1 => .node (p.2.1, p.2.2) (fun b2 =>
      .node (p.2.2, p.1) (fun b3 => simT r f (next (r b1 b2 b3)))))

def pull {n : ℕ} {A : Type} (r : Bool → Bool → Bool → (A × A × A → ℝ))
    (O : Fin n × Fin n → Bool) : Fin n × Fin n × Fin n → (A × A × A → ℝ) :=
  fun p => r (O (p.1, p.2.1)) (O (p.2.1, p.2.2)) (O (p.2.2, p.1))

theorem simT_eval {n : ℕ} {A : Type} (r : Bool → Bool → Bool → (A × A × A → ℝ)) (f : ℝ → ℝ)
    (O : Fin n × Fin n → Bool) (t : DecisionTree (Fin n × Fin n × Fin n) (A × A × A → ℝ) ℝ) :
    (simT r f t).eval O = f (t.eval (pull r O)) := by
  induction t with
  | leaf a => rfl
  | node p next ih =>
    simp only [simT, DecisionTree.eval]
    exact ih _

theorem simT_queries {n : ℕ} {A : Type} (r : Bool → Bool → Bool → (A × A × A → ℝ)) (f : ℝ → ℝ)
    (O : Fin n × Fin n → Bool) (t : DecisionTree (Fin n × Fin n × Fin n) (A × A × A → ℝ) ℝ) :
    (simT r f t).queries O = 3 * t.queries (pull r O) := by
  induction t with
  | leaf a => rfl
  | node p next ih =>
    simp only [simT, DecisionTree.queries]
    rw [ih]
    simp only [pull]
    ring

theorem map_true_mono {α : Type} (p : PMF α) (g1 g2 : α → Bool)
    (h : ∀ a, g1 a = true → g2 a = true) : (p.map g1) true ≤ (p.map g2) true := by
  rw [PMF.map_apply, PMF.map_apply]
  refine ENNReal.tsum_le_tsum fun a => ?_
  by_cases h1 : g1 a = true
  · rw [if_pos h1.symm, if_pos (h a h1).symm]
  · rw [if_neg (fun e => h1 e.symm)]
    exact bot_le

theorem outputProb_map_sim {n : ℕ} {A : Type} (r : Bool → Bool → Bool → (A × A × A → ℝ))
    (f : ℝ → ℝ) (alg : CSPAlgorithm n A) (O : Fin n × Fin n → Bool)
    (ev ev' : ℝ → Prop) (h : ∀ z, ev' z → ev (f z)) :
    outputProb alg (pull r O) ev' ≤ outputProb (alg.map (simT r f)) O ev := by
  classical
  unfold outputProb
  simp only [PMF.map_comp]
  apply map_true_mono
  intro t ht
  simp only [Function.comp_apply, decide_eq_true_eq] at ht ⊢
  rw [simT_eval]
  exact h _ ht

theorem triangles_small {n : ℕ} (hn : n < 3) (G : Graph n) : triangles G = 0 := by
  classical
  unfold triangles
  rw [Finset.card_eq_zero]
  refine Finset.eq_empty_of_forall_notMem fun s hs => ?_
  have h1 := (SimpleGraph.mem_cliqueFinset_iff.1 hs).card_eq
  have h2 := s.card_le_univ
  simp at h2
  omega

theorem scoreOpt_small {n : ℕ} (hn : n < 3) (G : Graph n) (lam : ℝ) (hlam : 0 ≤ lam) :
    scoreOpt G lam = 0 := by
  have hnn : ∀ D : EdgeSet n, 0 ≤ score G lam D := by
    intro D
    unfold score edgeDensity triangleDensity
    have : (0 : ℝ) ≤ (triangles (edgeGraph (edges G \ D)) : ℝ) / (n : ℝ) ^ 3 := by positivity
    have : (0 : ℝ) ≤ (D.card : ℝ) / (n : ℝ) ^ 2 := by positivity
    nlinarith
  have h0 : score G lam ∅ = 0 := by
    unfold score edgeDensity triangleDensity
    rw [triangles_small hn]
    simp
  unfold scoreOpt
  have hbdd : BddBelow {r : ℝ | ∃ D : EdgeSet n, D ⊆ edges G ∧ r = score G lam D} := by
    refine ⟨0, ?_⟩
    rintro r ⟨D, _, rfl⟩
    exact hnn D
  have hne : ({r : ℝ | ∃ D : EdgeSet n, D ⊆ edges G ∧ r = score G lam D}).Nonempty :=
    ⟨0, ∅, Finset.empty_subset _, h0.symm⟩
  apply le_antisymm
  · exact csInf_le hbdd ⟨∅, Finset.empty_subset _, h0.symm⟩
  · apply le_csInf hne
    rintro r ⟨D, _, rfl⟩
    exact hnn D

theorem bound_arith (C4 C5 lam ζ η L : ℝ) (d5 : ℕ) (hC4 : 0 < C4) (hC5 : 0 < C5)
    (hlam : 0 ≤ lam) (hζ : 0 < ζ) (hζ1 : ζ < 1) (hη : ζ / 20 ≤ η) (hη0 : 0 < η)
    (hL0 : 0 ≤ L) (hL : L ≤ C4 * (1 + lam) ^ 2 * η⁻¹ ^ 3) :
    C5 * (ζ / (2 * (1 + lam)))⁻¹ ^ d5 * L ^ d5 ≤
      C5 * (16000 * C4) ^ d5 * (1 + lam) ^ (4 * d5) * ζ⁻¹ ^ (4 * d5) := by
  have hl : 1 ≤ 1 + lam := by linarith
  have hx : 1 ≤ ζ⁻¹ := by rw [one_le_inv₀ hζ]; exact hζ1.le
  have hηi : η⁻¹ ≤ 20 * ζ⁻¹ := by
    have : η⁻¹ ≤ (ζ / 20)⁻¹ := inv_anti₀ (by positivity) hη
    rw [inv_div] at this
    rw [div_eq_mul_inv] at this
    linarith
  have hηi0 : 0 ≤ η⁻¹ := by positivity
  have hz : (ζ / (2 * (1 + lam)))⁻¹ = 2 * (1 + lam) * ζ⁻¹ := by
    rw [inv_div]; field_simp
  rw [hz, show C5 * (16000 * C4) ^ d5 * (1 + lam) ^ (4 * d5) * ζ⁻¹ ^ (4 * d5)
      = C5 * (16000 * C4 * ((1 + lam) ^ 4 * ζ⁻¹ ^ 4)) ^ d5 by
        simp only [mul_pow, ← pow_mul]; ring,
    show C5 * (2 * (1 + lam) * ζ⁻¹) ^ d5 * L ^ d5 = C5 * (2 * (1 + lam) * ζ⁻¹ * L) ^ d5 by
        rw [mul_pow (2 * (1 + lam) * ζ⁻¹) L]; ring]
  apply mul_le_mul_of_nonneg_left _ hC5.le
  apply pow_le_pow_left₀ (by positivity)
  have hL' : L ≤ C4 * (1 + lam) ^ 2 * (20 * ζ⁻¹) ^ 3 := by
    calc L ≤ C4 * (1 + lam) ^ 2 * η⁻¹ ^ 3 := hL
      _ ≤ C4 * (1 + lam) ^ 2 * (20 * ζ⁻¹) ^ 3 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact pow_le_pow_left₀ hηi0 hηi 3
  have h1 : 2 * (1 + lam) * ζ⁻¹ * L ≤ 2 * (1 + lam) * ζ⁻¹ * (C4 * (1 + lam) ^ 2 * (20 * ζ⁻¹) ^ 3) :=
    mul_le_mul_of_nonneg_left hL' (by positivity)
  have h2 : (1 + lam) ^ 3 ≤ (1 + lam) ^ 4 := pow_le_pow_right₀ hl (by norm_num)
  have h3 : 0 ≤ ζ⁻¹ ^ 4 := by positivity
  calc 2 * (1 + lam) * ζ⁻¹ * L ≤ 2 * (1 + lam) * ζ⁻¹ * (C4 * (1 + lam) ^ 2 * (20 * ζ⁻¹) ^ 3) := h1
    _ = 16000 * C4 * ((1 + lam) ^ 3 * ζ⁻¹ ^ 4) := by ring
    _ ≤ 16000 * C4 * ((1 + lam) ^ 4 * ζ⁻¹ ^ 4) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_right h2 h3

end TriFreeEst247.FFAux

open TriFreeEst247.Main TriFreeEst247.FFAux QAlgorithms in
theorem solution :
    ∃ C : ℝ, ∃ d : ℕ, 0 < C ∧ ∀ lam ζ : ℝ, 0 ≤ lam → 0 < ζ → ζ < 1 →
      ∃ q : ℕ, (q : ℝ) ≤ C * (1 + lam)^d * ζ⁻¹^d ∧
      ∃ alg : GraphAlgorithm ℝ, hasQueryBound alg q ∧
        ∀ n, 1 ≤ n → ∀ G : Graph n,
          (5 / 6 : ℝ≥0∞) ≤ outputProb (alg n) (graphOracle G) (fun z => |z - scoreOpt G lam| ≤ ζ) := by
  obtain ⟨C4, hC4, h24⟩ := lemma_2_4
  obtain ⟨C5, d5, hC5, h25⟩ := lemma_2_5
  refine ⟨3 * (C5 * (16000 * C4) ^ d5), 4 * d5, by positivity, ?_⟩
  intro lam ζ hlam hζ hζ1
  set η : ℝ := min (ζ / 2) (1 / 20) with hηdef
  have hη0 : 0 < η := lt_min (by linarith) (by norm_num)
  have hη1 : η < 1 / 10 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hη20 : ζ / 20 ≤ η := le_min (by linarith) (by linarith)
  have hηζ : η ≤ ζ / 2 := min_le_left _ _
  obtain ⟨hcard, rule, h24'⟩ := h24 lam η hlam hη0 hη1
  set ζ' : ℝ := ζ / (2 * (1 + lam)) with hζ'def
  have hl : 1 ≤ 1 + lam := by linarith
  have hζ'0 : 0 < ζ' := by positivity
  have hζ'1 : ζ' < 1 := by
    rw [hζ'def, div_lt_one (by positivity)]; linarith
  have hA2 : 2 ≤ Fintype.card (Label lam η) :=
    ((h24' 3 le_rfl (⊥ : Graph 3)).1).2.1
  have hL0 : 0 ≤ Real.log (Fintype.card (Label lam η) : ℝ) := Real.log_natCast_nonneg _
  set B : ℝ := C5 * ζ'⁻¹ ^ d5 * (Real.log (Fintype.card (Label lam η) : ℝ)) ^ d5 with hB
  have hB0 : 0 ≤ B := by positivity
  have hBb := bound_arith C4 C5 lam ζ η _ d5 hC4 hC5 hlam hζ hζ1 hη20 hη0 hL0 hcard
  have halg : ∀ n, 3 ≤ n → ∃ alg : CSPAlgorithm n (Label lam η), RandMakesAtMost alg ⌊B⌋₊ ∧
      ∀ Q : CSP n (Label lam η), isDense Q →
        (5 / 6 : ℝ≥0∞) ≤ outputProb alg (cspOracle Q) (fun z => |z - cspOpt Q| ≤ ζ') := by
    intro n hn
    obtain ⟨q, hq, alg, hmk, hok⟩ := h25 (Label lam η) hA2 n hn ζ' hζ'0 hζ'1
    refine ⟨alg, fun t ht x => (hmk t ht x).trans ?_, hok⟩
    exact Nat.le_floor hq
  choose alg hmk hok using halg
  let r : (n : ℕ) → Bool → Bool → Bool → (Label lam η × Label lam η × Label lam η → ℝ) :=
    fun n b1 b2 b3 abc => localRule lam η n b1 b2 b3 abc.1 abc.2.1 abc.2.2
  let f : ℝ → ℝ := fun S => (1 + lam) * (1 - S)
  let galg : GraphAlgorithm ℝ := fun n =>
    if h : 3 ≤ n then (alg n h).map (simT (r n) f) else PMF.pure (DecisionTree.leaf 0)
  refine ⟨3 * ⌊B⌋₊, ?_, galg, ?_, ?_⟩
  · push_cast
    calc 3 * (⌊B⌋₊ : ℝ) ≤ 3 * B := by
          have := Nat.floor_le hB0; linarith
      _ ≤ 3 * (C5 * (16000 * C4) ^ d5 * (1 + lam) ^ (4 * d5) * ζ⁻¹ ^ (4 * d5)) := by
          have : B ≤ _ := hBb
          linarith
      _ = _ := by ring
  · intro n t ht x
    by_cases hn : 3 ≤ n
    · simp only [galg, dif_pos hn] at ht
      rw [PMF.support_map] at ht
      obtain ⟨t0, ht0, rfl⟩ := ht
      rw [simT_queries]
      have := hmk n hn t0 ht0 (pull (r n) x)
      omega
    · simp only [galg, dif_neg hn, PMF.support_pure, Set.mem_singleton_iff] at ht
      subst ht
      simp [DecisionTree.queries]
  · intro n hn1 G
    by_cases hn : 3 ≤ n
    · simp only [galg, dif_pos hn]
      have hpull : pull (r n) (graphOracle G) = cspOracle (graphCSP G lam η) := by
        funext p a; rfl
      obtain ⟨hdense, ⟨hs1, hs2⟩, -⟩ := h24' n hn G
      refine le_trans (hok n hn (graphCSP G lam η) hdense) ?_
      rw [← hpull]
      apply outputProb_map_sim
      intro z hz
      simp only [f]
      have e1 : |(1 + lam) * (1 - z) - (1 + lam) * (1 - cspOpt (graphCSP G lam η))| ≤ ζ / 2 := by
        rw [show (1 + lam) * (1 - z) - (1 + lam) * (1 - cspOpt (graphCSP G lam η))
            = (1 + lam) * -(z - cspOpt (graphCSP G lam η)) by ring, abs_mul, abs_neg,
          abs_of_pos (by linarith : (0:ℝ) < 1 + lam)]
        calc (1 + lam) * |z - cspOpt (graphCSP G lam η)| ≤ (1 + lam) * ζ' :=
              mul_le_mul_of_nonneg_left hz (by linarith)
          _ = ζ / 2 := by rw [hζ'def]; field_simp
      rw [abs_le] at e1 ⊢
      constructor <;> linarith [e1.1, e1.2]
    · have hn3 : n < 3 := by omega
      simp only [galg, dif_neg hn]
      rw [scoreOpt_small hn3 G lam hlam]
      unfold outputProb
      simp [PMF.pure_map, DecisionTree.eval, hζ.le]
      exact ENNReal.div_le_of_le_mul (by norm_num)
