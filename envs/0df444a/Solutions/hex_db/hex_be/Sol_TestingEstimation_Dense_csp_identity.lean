-- Prove2me | solution 1 for TestingEstimation.Dense.csp_identity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:47:29.122728+00:00
-- url     : https://prove2.me/submissions/cb005d08-7c4a-40d4-a2c6-4c485f82aef4

import Theorems.hex_b9.hex_9e.Thm_TestingEstimation_Dense_affine_edit_cost
import Definitions.hex_0a.hex_66.Def_TestingEstimation_Dense_CSP

open TestingEstimation.Dense

namespace FDcsp
attribute [local instance] Classical.propDecidable

theorem mkEdge_val {n : ℕ} (u w : Fin n) (h : u ≠ w) :
    (mkEdge u w h).val = if u < w then (u, w) else (w, u) := by
  unfold mkEdge; split_ifs <;> rfl

theorem mkEdge_comm {n : ℕ} (u w : Fin n) (h : u ≠ w) :
    mkEdge u w h = mkEdge w u (Ne.symm h) := by
  apply Subtype.ext
  rw [mkEdge_val, mkEdge_val]
  rcases lt_trichotomy u w with h1 | h1 | h1
  · simp [h1, not_lt.mpr h1.le]
  · exact absurd h1 h
  · simp [h1, not_lt.mpr h1.le]

theorem mkEdge_self {n : ℕ} (x : Edge n) :
    mkEdge x.val.1 x.val.2 (ne_of_lt x.property) = x := by
  apply Subtype.ext; rw [mkEdge_val]; simp [x.property]

theorem mapEdge_mkEdge {n m : ℕ} (w : Fin n ↪ Fin m) (u u' : Fin n) (h : u ≠ u') :
    mapEdge w (mkEdge u u' h) = mkEdge (w u) (w u') (fun h' => h (w.injective h')) := by
  unfold mapEdge
  by_cases hl : u < u'
  · have : mkEdge u u' h = ⟨(u, u'), hl⟩ := by unfold mkEdge; simp [hl]
    rw [this]
  · have : mkEdge u u' h = ⟨(u', u), lt_of_le_of_ne (le_of_not_gt hl) (Ne.symm h)⟩ := by
      unfold mkEdge; simp [hl]
    rw [this]; exact mkEdge_comm _ _ _

theorem mapEdge_mapEdge {k n m : ℕ} (v : Fin k ↪ Fin n) (w : Fin n ↪ Fin m) (e : Edge k) :
    mapEdge w (mapEdge v e) = mapEdge (v.trans w) e := by
  have : mapEdge v e = mkEdge (v e.val.1) (v e.val.2)
      (fun h => (ne_of_lt e.property) (v.injective h)) := rfl
  rw [this, mapEdge_mkEdge]; rfl

theorem mapEdge_refl {n : ℕ} (e : Edge n) : mapEdge (Function.Embedding.refl (Fin n)) e = e := by
  unfold mapEdge; exact mkEdge_self e

theorem exists_perm_edge {n : ℕ} (e e' : Edge n) :
    ∃ π : Equiv.Perm (Fin n), mapEdge π.toEmbedding e = e' := by
  obtain ⟨⟨x1, x2⟩, hx⟩ := e
  obtain ⟨⟨y1, y2⟩, hy⟩ := e'
  simp only at hx hy
  set σ1 := Equiv.swap x1 y1
  set z := σ1 x2
  have hz : z ≠ y1 := by
    intro h
    have h' : σ1 x2 = y1 := h
    have : σ1 x2 = σ1 x1 := by rw [h']; simp [σ1]
    exact (ne_of_lt hx) (σ1.injective this).symm
  set σ2 := Equiv.swap z y2
  refine ⟨σ1.trans σ2, ?_⟩
  have h1 : (σ1.trans σ2) x1 = y1 := by
    simp only [Equiv.trans_apply, σ1, Equiv.swap_apply_left, σ2]
    exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hz) (ne_of_lt hy)
  have h2 : (σ1.trans σ2) x2 = y2 := by
    simp only [Equiv.trans_apply]; exact Equiv.swap_apply_left z y2
  unfold mapEdge
  apply Subtype.ext
  rw [mkEdge_val]
  simp only [Equiv.toEmbedding_apply, h1, h2, hy, if_true]

theorem sum_mapEdge {k n : ℕ} (e : Edge k) (F : Edge n → ℝ) :
    (∑ v : Fin k ↪ Fin n, F (mapEdge v e)) * (Fintype.card (Edge n) : ℝ) =
      (Fintype.card (Fin k ↪ Fin n) : ℝ) * ∑ e' : Edge n, F e' := by

  have hfib : ∀ e' e'' : Edge n,
      (Finset.univ.filter (fun v : Fin k ↪ Fin n => mapEdge v e = e')).card =
      (Finset.univ.filter (fun v : Fin k ↪ Fin n => mapEdge v e = e'')).card := by
    intro e' e''
    obtain ⟨π, hπ⟩ := exists_perm_edge e' e''
    apply Finset.card_bij (fun v _ => v.trans π.toEmbedding)
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      rw [← mapEdge_mapEdge, hv, hπ]
    · intro v1 _ v2 _ h
      refine Function.Embedding.ext (fun i => ?_)
      have := congrArg (fun w : Fin k ↪ Fin n => w i) h
      simpa using this
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      refine ⟨w.trans π.symm.toEmbedding, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← mapEdge_mapEdge, hw, ← hπ, mapEdge_mapEdge]
        have : (π.toEmbedding.trans π.symm.toEmbedding) = Function.Embedding.refl _ := by
          refine Function.Embedding.ext (fun i => ?_); simp
        rw [this, mapEdge_refl]
      · refine Function.Embedding.ext (fun i => ?_); simp
  have hsum : ∀ G : Edge n → ℝ, ∑ v : Fin k ↪ Fin n, G (mapEdge v e) =
      ∑ e' : Edge n, ((Finset.univ.filter (fun v : Fin k ↪ Fin n => mapEdge v e = e')).card : ℝ) * G e' := by
    intro G
    rw [← Finset.sum_fiberwise Finset.univ (fun v => mapEdge v e) (fun v => G (mapEdge v e))]
    apply Finset.sum_congr rfl
    intro e' _
    rw [Finset.sum_congr rfl (fun v hv => by
      rw [(Finset.mem_filter.mp hv).2])]
    simp [Finset.sum_const, nsmul_eq_mul]
  by_cases hE : IsEmpty (Edge n)
  · simp
  · rw [not_isEmpty_iff] at hE
    obtain ⟨e0⟩ := hE
    set c : ℝ := ((Finset.univ.filter (fun v : Fin k ↪ Fin n => mapEdge v e = e0)).card : ℝ)
    have hc : ∀ e', ((Finset.univ.filter (fun v : Fin k ↪ Fin n => mapEdge v e = e')).card : ℝ) = c := by
      intro e'; simp only [c]; rw [hfib e' e0]
    have hcard : (Fintype.card (Fin k ↪ Fin n) : ℝ) = c * Fintype.card (Edge n) := by
      have := hsum (fun _ => 1)
      simp only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
      rw [Finset.sum_congr rfl (fun e' _ => hc e')] at this
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
      linarith
    rw [hsum F, Finset.sum_congr rfl (fun e' _ => by rw [hc e']), ← Finset.mul_sum, hcard]
    ring

theorem kernel_symm {a : ℕ} (f : Rule (a+2)) (b : Graph a) (ω ω' : Color a) :
    kernel f b ω ω' = kernel f b ω' ω := by
  rcases ω with _ | ⟨x, y⟩ <;> rcases ω' with _ | ⟨x', y'⟩ <;> simp only [kernel]
  ring

theorem increment_symm {a : ℕ} (f : Rule (a+2)) (g : Bool) (c : Symbol a) (ω ω' : Color a) :
    increment f g c ω ω' = increment f g c ω' ω := by
  rcases c with _ | _ | ⟨σ, b⟩ <;> simp only [increment]
  rw [kernel_symm]

theorem decoder_symm {a : ℕ} (f : Rule (a+2)) (γ : ℝ) (g : Bool) (z z' : Label a γ) :
    decoder f γ g z z' = decoder f γ g z' z := by
  unfold decoder
  have hiff : (∃ l, (z l).1 ≠ (z' l).1) ↔ (∃ l, (z' l).1 ≠ (z l).1) := by
    constructor <;> rintro ⟨l, hl⟩ <;> exact ⟨l, Ne.symm hl⟩
  by_cases h : ∃ l, (z l).1 ≠ (z' l).1
  · rw [if_pos h, if_pos (hiff.mp h)]
  · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]
    have h2 : ∀ l, (z l).1 = (z' l).1 := by
      intro l; by_contra hl; exact h ⟨l, hl⟩
    have : ∀ l, increment f g (z l).1 (z l).2 (z' l).2 = increment f g (z' l).1 (z' l).2 (z l).2 := by
      intro l; rw [h2 l, increment_symm]
    simp only [this]

theorem tupleDecoded_eq {a n : ℕ} (f : Rule (a+2)) (γ : ℝ) (G : Graph n)
    (z : Fin n → Label a γ) (v : Fin (a+2) ↪ Fin n) :
    tupleDecoded f γ G v (fun i => z (v i)) = inducedW (decoded f γ G z) v := by
  funext e
  simp only [tupleDecoded, inducedW, decoded]
  have hv := mkEdge_val (v e.val.1) (v e.val.2) (fun h => (ne_of_lt e.property) (v.injective h))
  have hm : mapEdge v e = mkEdge (v e.val.1) (v e.val.2)
      (fun h => (ne_of_lt e.property) (v.injective h)) := rfl
  rw [hm]
  split_ifs at hv with hlt
  · rw [hv]
  · rw [hv, decoder_symm]

theorem mean_mapEdge {k n : ℕ} (hkn : k ≤ n) (hn : 2 ≤ n) (e : Edge k) (F : Edge n → ℝ) :
    mean (fun v : Fin k ↪ Fin n => F (mapEdge v e)) = mean F := by
  have h := sum_mapEdge e F
  have hE : (0:ℝ) < Fintype.card (Edge n) := by
    have : Nonempty (Edge n) := ⟨⟨((⟨0, by omega⟩ : Fin n), (⟨1, by omega⟩ : Fin n)), by
      simp [Fin.lt_def]⟩⟩
    exact_mod_cast Fintype.card_pos
  have hV : (0:ℝ) < Fintype.card (Fin k ↪ Fin n) := by
    have : Nonempty (Fin k ↪ Fin n) := ⟨Fin.castLEEmb hkn⟩
    exact_mod_cast Fintype.card_pos
  unfold mean
  rw [div_eq_div_iff hV.ne' hE.ne']
  linarith

theorem phi_bounds {s : ℕ} (f : Rule s) (Y : WGraph s) : 0 ≤ phi f Y ∧ phi f Y ≤ 1 := by
  unfold phi roundingExpectation
  have hmass : ∀ J, 0 ≤ roundingMass Y J := by
    intro J; unfold roundingMass
    apply Finset.prod_nonneg; intro e _
    split_ifs
    · exact (Y e).property.1
    · linarith [(Y e).property.2]
  have hsum : ∑ J, roundingMass Y J = 1 := by
    unfold roundingMass
    have := (Fintype.prod_sum (fun (e : Edge s) (b : Bool) =>
      if b then ((Y e : ℝ)) else 1 - (Y e : ℝ))).symm
    rw [this]
    apply Finset.prod_eq_one; intro e _
    simp
  have hf : ∀ J, 0 ≤ ruleValue f J ∧ ruleValue f J ≤ 1 := by
    intro J; unfold ruleValue
    obtain ⟨h0, h1⟩ := f.bounds J
    exact ⟨by exact_mod_cast h0, by exact_mod_cast h1⟩
  constructor
  · exact Finset.sum_nonneg (fun J _ => mul_nonneg (hmass J) (hf J).1)
  · calc ∑ J, roundingMass Y J * ruleValue f J ≤ ∑ J, roundingMass Y J * 1 :=
          Finset.sum_le_sum (fun J _ => mul_le_mul_of_nonneg_left (hf J).2 (hmass J))
      _ = 1 := by simp [hsum]

theorem tupleLoss_bounds {a n : ℕ} (f : Rule (a+2)) (γ : ℝ) (G : Graph n)
    (v : Fin (a+2) ↪ Fin n) (ζ : Fin (a+2) → Label a γ) :
    0 ≤ tupleLoss f γ G v ζ ∧ tupleLoss f γ G v ζ ≤ 3 := by
  unfold tupleLoss
  simp only
  set Y := tupleDecoded f γ G v ζ
  have hterm : ∀ e, 0 ≤ bit (G (mapEdge v e)) * (1 - (Y e : ℝ)) +
      (1 - bit (G (mapEdge v e))) * (Y e : ℝ) ∧ bit (G (mapEdge v e)) * (1 - (Y e : ℝ)) +
      (1 - bit (G (mapEdge v e))) * (Y e : ℝ) ≤ 1 := by
    intro e
    have h0 := (Y e).property.1
    have h1 := (Y e).property.2
    unfold bit; split_ifs <;> constructor <;> linarith
  have hmean : 0 ≤ mean (fun e => bit (G (mapEdge v e)) * (1 - (Y e : ℝ)) +
      (1 - bit (G (mapEdge v e))) * (Y e : ℝ)) ∧ mean (fun e => bit (G (mapEdge v e)) * (1 - (Y e : ℝ)) +
      (1 - bit (G (mapEdge v e))) * (Y e : ℝ)) ≤ 1 := by
    unfold mean
    constructor
    · exact div_nonneg (Finset.sum_nonneg (fun e _ => (hterm e).1)) (by positivity)
    · rcases Nat.eq_zero_or_pos (Fintype.card (Edge (a+2))) with h | h
      · rw [h]; simp
      · rw [div_le_one (by exact_mod_cast h)]
        calc _ ≤ ∑ _e : Edge (a+2), (1:ℝ) := Finset.sum_le_sum (fun e _ => (hterm e).2)
          _ = _ := by simp
  have hp := phi_bounds f Y
  constructor <;> linarith [hmean.1, hmean.2, hp.1, hp.2]

theorem loss_identity {a n : ℕ} (hn : a+2 ≤ n) (f : Rule (a+2)) (γ : ℝ) (G : Graph n)
    (z : Fin n → Label a γ) :
    mean (fun v : Fin (a+2) ↪ Fin n => tupleLoss f γ G v (fun i => z (v i))) =
      energy f G (decoded f γ G z) := by
  set W := decoded f γ G z
  set F : Edge n → ℝ := fun e' => bit (G e') * (1 - (W e' : ℝ)) + (1 - bit (G e')) * (W e' : ℝ)
  have h1 : ∀ v : Fin (a+2) ↪ Fin n, tupleLoss f γ G v (fun i => z (v i)) =
      mean (fun e : Edge (a+2) => F (mapEdge v e)) + 2 * phi f (inducedW W v) := by
    intro v
    unfold tupleLoss
    simp only
    rw [tupleDecoded_eq]
    rfl
  have hswap : mean (fun v : Fin (a+2) ↪ Fin n => mean (fun e : Edge (a+2) => F (mapEdge v e))) =
      mean F := by
    have : mean (fun v : Fin (a+2) ↪ Fin n => mean (fun e : Edge (a+2) => F (mapEdge v e))) =
        mean (fun e : Edge (a+2) => mean (fun v : Fin (a+2) ↪ Fin n => F (mapEdge v e))) := by
      unfold mean
      rw [← Finset.sum_div, ← Finset.sum_div, Finset.sum_comm]
      rw [div_div, div_div, mul_comm]
    rw [this]
    simp only [mean_mapEdge (by omega) (by omega)]
    unfold mean
    rcases Nat.eq_zero_or_pos (Fintype.card (Edge (a+2))) with h | h
    · exfalso
      have : Nonempty (Edge (a+2)) := ⟨⟨((⟨0, by omega⟩ : Fin (a+2)), (⟨1, by omega⟩ : Fin (a+2))), by
        simp [Fin.lt_def]⟩⟩
      have := Fintype.card_pos (α := Edge (a+2)); omega
    · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp
  have hcost : cost G W = mean F := by
    obtain ⟨hc, _, _⟩ := affine_edit_cost (by omega) G
    rw [(hc W).2.2]
    unfold TestingEstimation.Dense.inner mean values
    rw [← add_div, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl; intro e _
    simp only [F]; ring
  unfold energy rejection
  rw [hcost, ← hswap]
  simp only [h1]
  unfold mean
  rw [Finset.sum_add_distrib, add_div, ← Finset.mul_sum, mul_div_assoc]

def card_emb_univ (n k : ℕ) :
    ((Fin k ↪ {u // u ∈ (Finset.univ : Finset (Fin n))}) ≃ (Fin k ↪ Fin n)) :=
  Equiv.embeddingCongr (Equiv.refl _) (Equiv.subtypeUnivEquiv (fun x => Finset.mem_univ x))

theorem score_eq {a n : ℕ} (hn : a+2 ≤ n) (f : Rule (a+2)) (γ : ℝ) (G : Graph n)
    (z : {u // u ∈ (Finset.univ : Finset (Fin n))} → Label a γ) :
    cspScore (graphInstance f γ G) Finset.univ z =
      collisionFactor n (a+2) *
        (1 - energy f G (decoded f γ G (fun x => z ⟨x, Finset.mem_univ x⟩)) / 3) := by
  set z' : Fin n → Label a γ := fun x => z ⟨x, Finset.mem_univ x⟩
  unfold cspScore graphInstance
  simp only
  have hre : ∑ v : Fin (a+2) ↪ {u // u ∈ (Finset.univ : Finset (Fin n))},
      (1 - tupleLoss f γ G (v.trans ⟨Subtype.val, Subtype.val_injective⟩) (fun i => z (v i)) / 3) =
      ∑ w : Fin (a+2) ↪ Fin n, (1 - tupleLoss f γ G w (fun i => z' (w i)) / 3) := by
    apply Fintype.sum_equiv (card_emb_univ n (a+2))
    intro v
    have hv : card_emb_univ n (a+2) v = v.trans ⟨Subtype.val, Subtype.val_injective⟩ :=
      Function.Embedding.ext (fun i => rfl)
    rw [hv]
    rfl
  rw [hre, ← loss_identity hn f γ G z']
  have hcard : (Finset.univ : Finset (Fin n)).card = n := by simp
  rw [hcard]
  unfold collisionFactor mean
  rw [Finset.sum_sub_distrib, ← Finset.sum_div]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [Fintype.card_embedding_eq]
  simp only [Fintype.card_fin]
  have hpos : (0:ℝ) < (n.descFactorial (a+2) : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr hn
  have hn0 : (0:ℝ) < (n:ℝ)^(a+2) := by
    have : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    positivity
  field_simp

end FDcsp

theorem solution {a n : ℕ} (hn : a+2 ≤ n) (f : Rule (a+2))
    (hf : SymmetricRule f) (γ : ℝ) (hγ : 0 < γ) (hγ' : γ < 1) (G : Graph n) :
    (∀ z : Fin n → Label a γ,
      mean (fun v : Fin (a+2) ↪ Fin n => tupleLoss f γ G v (fun i => z (v i))) =
        energy f G (decoded f γ G z)) ∧
    optimum (graphInstance f γ G) = collisionFactor n (a+2) * (1 - labelMinimum f γ G / 3) ∧
    (∀ v ζ, 0 ≤ tupleLoss f γ G v ζ ∧ tupleLoss f γ G v ζ ≤ 3) ∧
    PayoffsIn01 (graphInstance f γ G) ∧
    IsGreatest (Set.range (cspScore (graphInstance f γ G) Finset.univ))
      (optimum (graphInstance f γ G)) := by
  classical

  have hfin : (Set.range (fun z : Fin n → Label a γ => energy f G (decoded f γ G z))).Finite :=
    Set.finite_range _
  have hne : (Set.range (fun z : Fin n → Label a γ => energy f G (decoded f γ G z))).Nonempty :=
    Set.range_nonempty _
  have hLab : IsLeast (Set.range (fun z : Fin n → Label a γ => energy f G (decoded f γ G z)))
      (labelMinimum f γ G) := ⟨hne.csInf_mem hfin, fun x hx => csInf_le hfin.bddBelow hx⟩
  have hcf : 0 ≤ collisionFactor n (a+2) := by unfold collisionFactor; positivity
  have hG : IsGreatest (Set.range (cspScore (graphInstance f γ G) Finset.univ))
      (collisionFactor n (a+2) * (1 - labelMinimum f γ G / 3)) := by
    constructor
    · obtain ⟨z0, hz0⟩ := hLab.1
      refine ⟨fun u => z0 u.val, ?_⟩
      rw [FDcsp.score_eq hn]
      simp only at hz0 ⊢
      rw [hz0]
    · rintro x ⟨z, rfl⟩
      rw [FDcsp.score_eq hn]
      have := hLab.2 ⟨fun x => z ⟨x, Finset.mem_univ x⟩, rfl⟩
      apply mul_le_mul_of_nonneg_left _ hcf
      linarith
  have hopt : optimum (graphInstance f γ G) = collisionFactor n (a+2) * (1 - labelMinimum f γ G / 3) := by
    unfold optimum cspValue
    exact hG.csSup_eq
  refine ⟨fun z => FDcsp.loss_identity hn f γ G z, hopt, fun v ζ => FDcsp.tupleLoss_bounds f γ G v ζ, ?_, ?_⟩
  · intro v ζ
    have := FDcsp.tupleLoss_bounds f γ G v ζ
    show 0 ≤ 1 - tupleLoss f γ G v ζ / 3 ∧ 1 - tupleLoss f γ G v ζ / 3 ≤ 1
    constructor <;> linarith [this.1, this.2]
  · rw [hopt]; exact hG
