-- Prove2me | solution 1 for ClusterDecomp.lemma_3_2
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T11:35:59.838786+00:00
-- url     : https://prove2.me/submissions/14f73d5c-13d9-413e-acbf-7212037ce8ba

import Mathlib
import Definitions.hex_6c.hex_e2.Def_ClusterDecomp_Alg1Run

open Finset
open scoped ENNReal

namespace ClusterDecomp

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem l32_fair_le {W : Type*} [Fintype W] [DecidableEq W] (c : W → W → ℝ) (s t : W)
    (S : Finset W) (α : ℝ) (hα : 0 < α) (hS : IsFairCut c s t S α) :
    ∀ S' : Finset W, s ∈ S' → t ∉ S' → cutCap c S Sᶜ ≤ α * cutCap c S' S'ᶜ := by
  obtain ⟨hs, ht, f, hskew, hfeas, hcons, hfair⟩ := hS
  have key : ∀ S' : Finset W, s ∈ S' → t ∉ S' →
      ∑ u ∈ S', ∑ v ∈ S'ᶜ, f u v = ∑ v, f s v := by
    intro S' hs' ht'
    have h1 : ∑ u ∈ S', ∑ v, f u v = ∑ v, f s v := by
      refine Finset.sum_eq_single_of_mem s hs' (fun x hx hxs => hcons x hxs ?_)
      rintro rfl; exact ht' hx
    have h2 : ∑ u ∈ S', ∑ v ∈ S', f u v = 0 := by
      have : ∑ u ∈ S', ∑ v ∈ S', f u v = -∑ u ∈ S', ∑ v ∈ S', f u v := by
        conv_lhs => rw [Finset.sum_comm]
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun u _ => by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun v _ => hskew v u
      linarith
    have h3 : ∀ u, ∑ v, f u v = ∑ v ∈ S', f u v + ∑ v ∈ S'ᶜ, f u v :=
      fun u => (Finset.sum_add_sum_compl S' (f u)).symm
    have h4 := h3 s
    rw [Finset.sum_congr rfl fun u _ => h3 u, Finset.sum_add_distrib] at h1
    linarith
  intro S' hs' ht'
  have hlow : cutCap c S Sᶜ / α ≤ ∑ v, f s v := by
    rw [← key S hs ht, cutCap, Finset.sum_div]
    refine Finset.sum_le_sum fun u hu => ?_
    rw [Finset.sum_div]
    exact Finset.sum_le_sum fun v hv => hfair u hu v (Finset.mem_compl.mp hv)
  have hup : ∑ v, f s v ≤ cutCap c S' S'ᶜ := by
    rw [← key S' hs' ht', cutCap]
    exact Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => (le_abs_self _).trans (hfeas u v)
  rw [div_le_iff₀ hα] at hlow
  nlinarith

omit [Fintype V] in
lemma l32_sum_backbone (A : Finset V) (S : Finset (↥A ⊕ Bool)) (F : V → ℝ) :
    ∑ v ∈ backboneOf A S, F v = ∑ a : ↥A, if Sum.inl a ∈ S then 0 else F a := by
  unfold backboneOf
  rw [Finset.sum_map, Finset.sum_filter, ← Finset.univ_eq_attach]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> simp_all

lemma l32_sum_compl_backbone (A : Finset V) (S : Finset (↥A ⊕ Bool)) (F : V → ℝ) :
    ∑ v ∈ (backboneOf A S)ᶜ, F v =
      ∑ v ∈ Aᶜ, F v + ∑ a : ↥A, if Sum.inl a ∈ S then F a else 0 := by
  have hA : ∑ v ∈ A, F v = ∑ a : ↥A, F a := by
    rw [← Finset.sum_coe_sort]
  have hB : ∑ v ∈ backboneOf A S, F v + ∑ v ∈ (backboneOf A S)ᶜ, F v = ∑ v, F v :=
    Finset.sum_add_sum_compl _ _
  have hA' : ∑ v ∈ A, F v + ∑ v ∈ Aᶜ, F v = ∑ v, F v := Finset.sum_add_sum_compl _ _
  have hsplit : ∑ a : ↥A, F a =
      (∑ a : ↥A, if Sum.inl a ∈ S then 0 else F a) + ∑ a : ↥A, if Sum.inl a ∈ S then F a else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs <;> simp
  rw [l32_sum_backbone] at hB
  linarith

omit [Fintype V] in
lemma l32_backbone_sub (A : Finset V) (S : Finset (↥A ⊕ Bool)) : backboneOf A S ⊆ A := by
  intro v hv
  unfold backboneOf at hv
  simp only [Finset.mem_map, Finset.mem_filter, Function.Embedding.coe_subtype] at hv
  obtain ⟨a, _, rfl⟩ := hv
  exact a.2

omit [Fintype V] in
lemma l32_sum_diff_backbone (A : Finset V) (S : Finset (↥A ⊕ Bool)) (F : V → ℝ) :
    ∑ v ∈ A \ backboneOf A S, F v = ∑ a : ↥A, if Sum.inl a ∈ S then F a else 0 := by
  have h := Finset.sum_sdiff (l32_backbone_sub A S) (f := F)
  have hA : ∑ v ∈ A, F v = ∑ a : ↥A, F a := by
    rw [← Finset.sum_coe_sort]
  have hsplit : ∑ a : ↥A, F a =
      (∑ a : ↥A, if Sum.inl a ∈ S then 0 else F a) + ∑ a : ↥A, if Sum.inl a ∈ S then F a else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs <;> simp
  rw [l32_sum_backbone] at h
  linarith

theorem l32_eq_2 (G : WGraph V) (A : Finset V) (β : ℝ)
    (S : Finset (↥A ⊕ Bool)) (hs : srcA A ∈ S) (ht : snkA A ∉ S) :
    cutCap (HAcap G A β) S Sᶜ =
      G.cut (backboneOf A S) (backboneOf A S)ᶜ + β * G.vol (A \ backboneOf A S) := by
  have hL : cutCap (HAcap G A β) S Sᶜ =
      ∑ x, ∑ y, if x ∈ S then (if y ∈ S then 0 else HAcap G A β x y) else 0 := by
    unfold cutCap
    simp [Finset.sum_ite, Finset.filter_not, Finset.compl_eq_univ_sdiff]
  rw [hL, Fintype.sum_sum_type]
  simp only [Fintype.sum_sum_type, Fintype.sum_bool, HAcap]
  simp [hs, ht]
  have hcut : G.cut (backboneOf A S) (backboneOf A S)ᶜ = ∑ a : ↥A, if Sum.inl a ∈ S then 0 else
      ((∑ v ∈ Aᶜ, G.w a v) + ∑ b : ↥A, if Sum.inl b ∈ S then G.w a b else 0) := by
    unfold WGraph.cut cutCap
    rw [l32_sum_backbone]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [l32_sum_compl_backbone]
  have hvol : G.vol (A \ backboneOf A S) = ∑ a : ↥A, if Sum.inl a ∈ S then G.deg a else 0 := by
    unfold WGraph.vol
    rw [l32_sum_diff_backbone]
  have hsing : ∀ x : V, G.cut {x} Aᶜ = ∑ v ∈ Aᶜ, G.w x v := by
    intro x
    unfold WGraph.cut cutCap
    rw [Finset.sum_singleton]
  have hcomm : (∑ a : ↥A, if Sum.inl a ∈ S then
        (∑ b : ↥A, if Sum.inl b ∈ S then 0 else G.w a b) else 0) =
      ∑ a : ↥A, if Sum.inl a ∈ S then 0 else ∑ b : ↥A, if Sum.inl b ∈ S then G.w a b else 0 := by
    have e1 : (∑ a : ↥A, if Sum.inl a ∈ S then
        (∑ b : ↥A, if Sum.inl b ∈ S then 0 else G.w a b) else 0) =
        ∑ a : ↥A, ∑ b : ↥A, if Sum.inl a ∈ S ∧ Sum.inl b ∉ S then G.w a b else 0 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases h : Sum.inl a ∈ S
      · simp only [h, if_true, true_and]
        refine Finset.sum_congr rfl fun b _ => ?_
        split_ifs <;> simp_all
      · simp [h]
    have e2 : (∑ a : ↥A, if Sum.inl a ∈ S then 0 else
        ∑ b : ↥A, if Sum.inl b ∈ S then G.w a b else 0) =
        ∑ a : ↥A, ∑ b : ↥A, if Sum.inl b ∈ S ∧ Sum.inl a ∉ S then G.w b a else 0 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases h : Sum.inl a ∈ S
      · simp [h]
      · simp only [h, if_false, not_false_eq_true, and_true]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [G.symm]
    rw [e1, e2, Finset.sum_comm]
  rw [hcut, hvol]
  simp only [hsing, ← Finset.univ_eq_attach]
  have hX : (∑ a : ↥A, if Sum.inl a ∈ S then 0 else
      ((∑ v ∈ Aᶜ, G.w a v) + ∑ b : ↥A, if Sum.inl b ∈ S then G.w a b else 0)) =
      (∑ a : ↥A, if Sum.inl a ∈ S then 0 else ∑ v ∈ Aᶜ, G.w a v) +
        ∑ a : ↥A, if Sum.inl a ∈ S then 0 else ∑ b : ↥A, if Sum.inl b ∈ S then G.w a b else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs <;> simp
  have hZ : (∑ a : ↥A, ((if Sum.inl a ∈ S then
        (∑ b : ↥A, if Sum.inl b ∈ S then 0 else G.w a b) else 0) +
        if Sum.inl a ∈ S then β * G.deg a else 0)) =
      (∑ a : ↥A, if Sum.inl a ∈ S then
        (∑ b : ↥A, if Sum.inl b ∈ S then 0 else G.w a b) else 0) +
        ∑ a : ↥A, if Sum.inl a ∈ S then β * G.deg a else 0 := Finset.sum_add_distrib
  have hM : β * (∑ a : ↥A, if Sum.inl a ∈ S then G.deg a else 0) =
      ∑ a : ↥A, if Sum.inl a ∈ S then β * G.deg a else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs <;> simp
  rw [hX, hZ, hM, hcomm]
  ring

end ClusterDecomp

open ClusterDecomp in
theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : WGraph V) (hG : G.PosDeg) (A : Finset V)
    (ε p : ℝ) (hε : 0 < ε) (hp : 0 < p) (hA : 0 < G.vol A) (hAp : G.phiOut A ≤ p) (B : Finset V)
    (hB : Alg1Run G A ε p B) :
    0 < G.vol B ∧ G.phiOut B ≤ (1 + ε / 16) * p := by
  obtain ⟨S, hS, rfl⟩ := hB
  set α := 1 + ε / 16 with hα_def
  set β := (1 + ε / 10) * p with hβ_def
  have hα : 0 < α := by positivity
  have hs : srcA A ∈ S := hS.1
  have ht : snkA A ∉ S := hS.2.1
  have hle := l32_fair_le _ _ _ S α hα hS {srcA A} (Finset.mem_singleton_self _) (by simp)
  rw [l32_eq_2 G A β S hs ht, l32_eq_2 G A β _ (Finset.mem_singleton_self _) (by simp)] at hle
  have hbs : backboneOf A {srcA A} = A := by
    ext v
    unfold backboneOf
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
      Function.Embedding.coe_subtype, Finset.mem_singleton]
    constructor
    · rintro ⟨a, _, rfl⟩; exact a.2
    · intro hv; exact ⟨⟨v, hv⟩, by simp, rfl⟩
  rw [hbs, Finset.sdiff_self, show G.vol ∅ = 0 by simp [WGraph.vol]] at hle
  set B := backboneOf A S
  have hBA : B ⊆ A := l32_backbone_sub A S
  have hvolA : G.vol A = G.vol B + G.vol (A \ B) := by
    unfold WGraph.vol; rw [add_comm, Finset.sum_sdiff hBA]
  have hvB : 0 ≤ G.vol B := Finset.sum_nonneg fun v _ => (hG v).le
  have hcutA : G.cut A Aᶜ ≤ p * G.vol A := by
    unfold WGraph.phiOut at hAp; rw [div_le_iff₀ hA] at hAp; linarith
  have hcutB : 0 ≤ G.cut B Bᶜ :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => G.nonneg _ _
  have hgap : α * p < β := by rw [hα_def, hβ_def]; nlinarith
  have hD : 0 ≤ G.vol (A \ B) := Finset.sum_nonneg fun v _ => (hG v).le
  have hmain : G.cut B Bᶜ + β * G.vol (A \ B) ≤ α * p * (G.vol B + G.vol (A \ B)) := by
    rw [← hvolA]; nlinarith
  have hvpos : 0 < G.vol B := by
    rcases hvB.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h, zero_add] at hmain
      have : 0 < G.vol (A \ B) := by linarith
      nlinarith
  refine ⟨hvpos, ?_⟩
  unfold WGraph.phiOut
  rw [div_le_iff₀ hvpos]
  nlinarith
