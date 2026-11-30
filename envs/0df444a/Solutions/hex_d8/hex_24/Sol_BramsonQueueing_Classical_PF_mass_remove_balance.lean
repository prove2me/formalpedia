-- Prove2me | solution 1 for BramsonQueueing.Classical.PF.mass_remove_balance
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:15:19.247083+00:00
-- url     : https://prove2.me/submissions/d2c2ec3e-8287-404e-934f-a6f3428e7140

import Definitions.hex_cd.hex_d3.Def_BramsonQueueing_Classical_Stations
open scoped NNReal ENNReal

namespace BramsonQueueing.Classical
namespace PFrb
attribute [local instance] Classical.propDecidable

theorem insertAt_length {A : Type*} (x : List A) (i : ℕ) (a : A) (h : i ≤ x.length) :
    (insertAt x i a).length = x.length + 1 := by
  simp [insertAt, List.length_take, List.length_drop]; omega

theorem insertAt_getElem {A : Type*} (x : List A) (i : ℕ) (a : A) (h : i ≤ x.length)
    (h' : i < (insertAt x i a).length) : (insertAt x i a)[i] = a := by
  simp only [insertAt]
  rw [List.getElem_append_left (by simp; omega)]
  rw [List.getElem_append_right (by simp)]
  simp [Nat.min_eq_left h]

theorem eraseIdx_insertAt {A : Type*} (x : List A) (i : ℕ) (a : A) (h : i ≤ x.length) :
    (insertAt x i a).eraseIdx i = x := by
  rw [List.eraseIdx_eq_take_drop_succ]
  unfold insertAt
  have hl : (List.take i x).length = i := by simp [Nat.min_eq_left h]
  rw [List.append_assoc, List.singleton_append, List.take_left' hl]
  have : List.drop (i+1) (List.take i x ++ a :: List.drop i x) = List.drop i x := by
    rw [← List.drop_drop, List.drop_left' hl]; simp
  rw [this, List.take_append_drop]

theorem insertAt_eraseIdx {A : Type*} (L : List A) (i : ℕ) (h : i < L.length) :
    insertAt (L.eraseIdx i) i L[i] = L := by
  rw [List.eraseIdx_eq_take_drop_succ]
  unfold insertAt
  have hl : (List.take i L).length = i := by simp; omega
  rw [List.take_left' hl, List.drop_left' hl]
  rw [List.append_assoc, List.singleton_append, List.getElem_cons_drop h,
    List.take_append_drop]

theorem insertAt_perm {A : Type*} (x : List A) (i : ℕ) (a : A) :
    (insertAt x i a).Perm (a :: x) := by
  unfold insertAt
  rw [List.append_assoc, List.singleton_append]
  have := (List.perm_middle (a := a) (l₁ := List.take i x) (l₂ := List.drop i x))
  rwa [List.take_append_drop] at this

theorem mem_insertAt {A : Type*} (x : List A) (i : ℕ) (a b : A) (hb : b ∈ insertAt x i a) :
    b = a ∨ b ∈ x := by
  rcases List.mem_cons.1 ((insertAt_perm x i a).mem_iff.1 hb) with h | h
  · exact Or.inl h
  · exact Or.inr h

variable {C : Type*} [Fintype C]

noncomputable def gw (D : Station C) (α : C → ℝ≥0∞) (a : C × ℕ × ℕ) : ℝ≥0∞ :=
  D.prob a.1 a.2.1 * D.meanStage a.1 a.2.1 * α a.1

noncomputable def hw (D : Station C) (n : ℕ) : ℝ≥0∞ :=
  ∏ i ∈ Finset.range n, ((D.phi (i+1) : ℝ≥0∞))⁻¹

theorem mass_eq (D : Station C) (α : C → ℝ≥0∞) (x : D.State) :
    D.mass α x = (D.normalizer α)⁻¹ * ((x.val.map (gw D α)).prod * hw D x.val.length) := by
  unfold Station.mass
  congr 1
  rw [← Fin.prod_univ_fun_getElem x.val (gw D α), hw,
    ← Fin.prod_univ_eq_prod_range (fun i => ((D.phi (i+1) : ℝ≥0∞))⁻¹), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  simp [gw, div_eq_mul_inv, List.get_eq_getElem]

theorem mass_insert (D : Station C) (α : C → ℝ≥0∞) (x x' : D.State) (i : ℕ) (a : C × ℕ × ℕ)
    (hi : i ≤ x.val.length) (hx' : x'.val = insertAt x.val i a) :
    D.mass α x' = D.mass α x * gw D α a * ((D.phi (x.val.length + 1) : ℝ≥0∞))⁻¹ := by
  rw [mass_eq, mass_eq, hx', insertAt_length _ _ _ hi,
    ((insertAt_perm x.val i a).map (gw D α)).prod_eq, List.map_cons, List.prod_cons]
  unfold hw
  rw [Finset.prod_range_succ]
  ring

theorem meanStage_ne_top (D : Station C) (k : C) (s : ℕ) : D.meanStage k s ≠ ⊤ := by
  unfold Station.meanStage; split_ifs <;> simp

theorem remove_eq (D : Station C) (k : C) (x' x : D.State) :
    D.node.remove k x' x = ∑' i : ℕ, if h : i < x'.val.length then
      (if (x'.val[i]).1 = k ∧ (x'.val[i]).2.2 = 1 ∧ x.val = x'.val.eraseIdx i then
        (D.delta (i+1) x'.val.length : ℝ≥0∞) * (D.phi x'.val.length : ℝ≥0∞) /
          D.meanStage (x'.val[i]).1 (x'.val[i]).2.1 else 0) else 0 := by
  unfold Station.node
  simp only [List.get_eq_getElem]
  rw [Finset.sum_fin_eq_sum_range, tsum_eq_sum (s := Finset.range x'.val.length)]
  intro b hb
  rw [Finset.mem_range] at hb
  simp [hb]

end PFrb

theorem PFrb.main {C : Type*} [Fintype C] (D : Station C) (hD : D.Valid)
    (α : C → ℝ≥0∞) (hα : ∀ k, α k ≠ ⊤) (k : C) (hk : k ∈ D.classes) (x : D.State) :
    ∑' x', D.mass α x' * D.node.remove k x' x = α k * D.mass α x := by
  classical
  obtain ⟨_, hφpos, _, hδ, _, _, hcls⟩ := hD
  obtain ⟨hp0, hpsum, hms, _⟩ := hcls k hk
  set n := x.val.length with hn
  have hφ : ((D.phi (n+1) : ℝ≥0∞)) ≠ 0 := by
    have := hφpos (n+1) (Nat.succ_pos _)
    exact ENNReal.coe_ne_zero.2 (ne_of_gt this)
  have hφt : ((D.phi (n+1) : ℝ≥0∞)) ≠ ⊤ := ENNReal.coe_ne_top

  set T : D.State → ℕ → ℝ≥0∞ := fun x' i => if h : i < x'.val.length then
      (if (x'.val[i]).1 = k ∧ (x'.val[i]).2.2 = 1 ∧ x.val = x'.val.eraseIdx i then
        (D.delta (i+1) x'.val.length : ℝ≥0∞) * (D.phi x'.val.length : ℝ≥0∞) /
          D.meanStage (x'.val[i]).1 (x'.val[i]).2.1 else 0) else 0 with hT
  have h1 : ∑' x', D.mass α x' * D.node.remove k x' x =
      ∑' p : D.State × ℕ, D.mass α p.1 * T p.1 p.2 := by
    rw [ENNReal.tsum_prod (f := fun a b => D.mass α a * T a b)]
    congr 1; funext x'
    rw [PFrb.remove_eq, ← ENNReal.tsum_mul_left]

  let γ := {p : Fin (n+1) × ℕ // 0 < D.prob k p.2}
  have hvalid : ∀ c : γ, ∀ b ∈ insertAt x.val c.1.1.val (k, c.1.2, 1), D.jobValid b := by
    intro c b hb
    rcases PFrb.mem_insertAt _ _ _ _ hb with h | h
    · subst h
      refine ⟨hk, c.2, le_refl _, ?_⟩
      show 1 ≤ c.1.2
      rcases Nat.eq_zero_or_pos c.1.2 with h0 | h0
      · have := c.2; rw [h0, hp0] at this; exact absurd this (lt_irrefl _)
      · exact h0
    · exact x.property b h
  let emb : γ → D.State × ℕ := fun c =>
    (⟨insertAt x.val c.1.1.val (k, c.1.2, 1), hvalid c⟩, c.1.1.val)
  have hemb_inj : Function.Injective emb := by
    intro c c' h
    have hL := congrArg (fun p => p.1.val) h
    have h2 := congrArg Prod.snd h
    simp only [emb] at hL h2
    have hi : c.1.1 = c'.1.1 := Fin.ext h2
    have hle : c.1.1.val ≤ x.val.length := Nat.lt_succ_iff.1 c.1.1.isLt
    have hle' : c'.1.1.val ≤ x.val.length := Nat.lt_succ_iff.1 c'.1.1.isLt
    have hlt : c.1.1.val < (insertAt x.val c.1.1.val (k, c.1.2, 1)).length := by
      rw [PFrb.insertAt_length _ _ _ hle]; omega
    have hlt' : c'.1.1.val < (insertAt x.val c'.1.1.val (k, c'.1.2, 1)).length := by
      rw [PFrb.insertAt_length _ _ _ hle']; omega
    have e1 : (insertAt x.val c.1.1.val (k, c.1.2, 1))[c.1.1.val]? = some (k, c.1.2, 1) := by
      rw [List.getElem?_eq_getElem hlt, PFrb.insertAt_getElem _ _ _ hle]
    have e2 : (insertAt x.val c'.1.1.val (k, c'.1.2, 1))[c'.1.1.val]? = some (k, c'.1.2, 1) := by
      rw [List.getElem?_eq_getElem hlt', PFrb.insertAt_getElem _ _ _ hle']
    have hg : (some (k, c.1.2, 1) : Option (C × ℕ × ℕ)) = some (k, c'.1.2, 1) := by
      rw [← e1, ← e2, hL, h2]
    have hs : c.1.2 = c'.1.2 := by
      simp only [Option.some.injEq, Prod.mk.injEq] at hg; exact hg.2.1
    exact Subtype.ext (Prod.ext hi hs)
  have hsupp : Function.support (fun p : D.State × ℕ => D.mass α p.1 * T p.1 p.2) ⊆
      Set.range emb := by
    intro p hp
    rcases p with ⟨x', i⟩
    simp only [Function.mem_support, ne_eq] at hp
    have hT0 : T x' i ≠ 0 := fun h => hp (by rw [h, mul_zero])
    simp only [hT, ne_eq] at hT0
    by_cases hi : i < x'.val.length
    · rw [dif_pos hi] at hT0
      by_cases hc : (x'.val[i]).1 = k ∧ (x'.val[i]).2.2 = 1 ∧ x.val = x'.val.eraseIdx i
      · obtain ⟨hc1, hc2, hc3⟩ := hc
        have hlen : x.val.length + 1 = x'.val.length := by
          rw [hc3, List.length_eraseIdx_of_lt hi]; omega
        have hpv := (x'.property _ (List.getElem_mem hi)).2.1
        rw [hc1] at hpv
        refine ⟨⟨(⟨i, by omega⟩, (x'.val[i]).2.1), hpv⟩, ?_⟩
        refine Prod.ext (Subtype.ext ?_) rfl
        simp only [emb]
        have : (k, (x'.val[i]).2.1, 1) = x'.val[i] := by
          rw [← hc1, ← hc2]
        rw [this, hc3, PFrb.insertAt_eraseIdx _ _ hi]
      · rw [if_neg hc] at hT0; exact absurd rfl hT0
    · rw [dif_neg hi] at hT0; exact absurd rfl hT0
  rw [h1, ← hemb_inj.tsum_eq hsupp]

  let G : Fin (n+1) × ℕ → ℝ≥0∞ := fun p =>
    D.mass α x * α k * (D.prob k p.2 * (D.delta (p.1.val+1) (n+1) : ℝ≥0∞))
  have hterm : ∀ c : γ, D.mass α (emb c).1 * T (emb c).1 (emb c).2 = G c.1 := by
    intro c
    have hle : c.1.1.val ≤ x.val.length := Nat.lt_succ_iff.1 c.1.1.isLt
    have hlen := PFrb.insertAt_length x.val c.1.1.val (k, c.1.2, 1) hle
    have hlt : c.1.1.val < (insertAt x.val c.1.1.val (k, c.1.2, 1)).length := by
      rw [hlen]; exact c.1.1.isLt
    have hget := PFrb.insertAt_getElem x.val c.1.1.val (k, c.1.2, 1) hle hlt
    have hera := PFrb.eraseIdx_insertAt x.val c.1.1.val (k, c.1.2, 1) hle
    simp only [emb, hT]
    rw [dif_pos hlt]
    simp only [hget, hera, hlen, and_self, if_true]
    rw [PFrb.mass_insert D α x ⟨_, hvalid c⟩ c.1.1.val (k, c.1.2, 1) hle rfl]
    simp only [G, PFrb.gw, ← hn]
    have hm0 : D.meanStage k c.1.2 ≠ 0 := ne_of_gt (hms _ c.2)
    have hmt := PFrb.meanStage_ne_top D k c.1.2
    rw [div_eq_mul_inv]
    calc D.mass α x * (D.prob k c.1.2 * D.meanStage k c.1.2 * α k) *
          (↑(D.phi (n + 1)))⁻¹ *
          (↑(D.delta (↑c.1.1 + 1) (n + 1)) * ↑(D.phi (n + 1)) * (D.meanStage k c.1.2)⁻¹)
        = D.mass α x * α k * (D.prob k c.1.2 * ↑(D.delta (↑c.1.1 + 1) (n + 1))) *
          ((↑(D.phi (n + 1)) * (↑(D.phi (n + 1)))⁻¹) *
            (D.meanStage k c.1.2 * (D.meanStage k c.1.2)⁻¹)) := by ring
      _ = _ := by rw [ENNReal.mul_inv_cancel hφ hφt, ENNReal.mul_inv_cancel hm0 hmt]; ring
  simp_rw [hterm]
  rw [show (∑' c : γ, G c.1) = ∑' c : ({p : Fin (n+1) × ℕ | 0 < D.prob k p.2} : Set _), G c.1
    from rfl, tsum_subtype {p : Fin (n+1) × ℕ | 0 < D.prob k p.2} G]
  have hind : ({p : Fin (n+1) × ℕ | 0 < D.prob k p.2} : Set _).indicator G = G := by
    funext p
    by_cases hp : 0 < D.prob k p.2
    · simp [Set.indicator, hp]
    · have : D.prob k p.2 = 0 := by simpa using hp
      simp [Set.indicator, hp, G, this]
  rw [hind]
  simp only [G]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_prod
    (f := fun (i : Fin (n+1)) (s : ℕ) => D.prob k s * (D.delta (i.val+1) (n+1) : ℝ≥0∞))]
  have hδ1 : ∑ i : Fin (n+1), ((D.delta (i.val+1) (n+1) : ℝ≥0) : ℝ≥0∞) = 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => ((D.delta (i+1) (n+1) : ℝ≥0) : ℝ≥0∞)) (n+1),
      ← ENNReal.coe_finset_sum, hδ (n+1) (Nat.succ_pos _)]
    simp
  have : ∑' (i : Fin (n+1)) (s : ℕ), D.prob k s * (D.delta (i.val+1) (n+1) : ℝ≥0∞) = 1 := by
    simp_rw [ENNReal.tsum_mul_right, hpsum, one_mul]
    rw [tsum_fintype]; exact hδ1
  rw [this, mul_one, mul_comm]

end BramsonQueueing.Classical

open BramsonQueueing.Classical

theorem solution {C : Type*} [Fintype C] (D : Station C) (hD : D.Valid)
    (α : C → ℝ≥0∞) (hα : ∀ k, α k ≠ ⊤) (k : C) (hk : k ∈ D.classes) (x : D.State) :
    ∑' x', D.mass α x' * D.node.remove k x' x = α k * D.mass α x :=
  PFrb.main D hD α hα k hk x
