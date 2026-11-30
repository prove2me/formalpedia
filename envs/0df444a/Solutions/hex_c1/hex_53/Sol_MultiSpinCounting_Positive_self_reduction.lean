-- Prove2me | solution 1 for MultiSpinCounting.Positive.self_reduction
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:36:04.656057+00:00
-- url     : https://prove2.me/submissions/8ffb2067-7bfb-46f1-890c-a8ebde7be643

import Mathlib
import Definitions.hex_29.hex_7c.Def_MultiSpinCounting_Positive_Instance

namespace MultiSpinCounting.Positive
namespace SRAux
open Finset Classical

variable {n q : ℕ}

noncomputable def ext (S : Finset (Fin n)) (σ : Fin n → Fin q) (τ : {u // u ∈ S} → Fin q) :
    Fin n → Fin q :=
  fun u => if h : u ∈ S then τ ⟨u, h⟩ else σ u

noncomputable def F (Ψ : Instance n q ℝ) (τ : Fin n → Fin q) : ℝ :=
  (∏ u ∈ Ψ.active, Ψ.field u (τ u)) *
    ∏ u ∈ Ψ.active, ∏ v ∈ Ψ.active,
      if u < v ∧ Ψ.graph.Adj u v then Ψ.interaction u v (τ u) (τ v) else 1

theorem ext_val (S : Finset (Fin n)) (σ : Fin n → Fin q) (τ : {u // u ∈ S} → Fin q)
    (x : {u // u ∈ S}) : ext S σ τ x.val = τ x := by
  simp [ext, x.2]

theorem weight_eq (Ψ : Instance n q ℝ) (σ : Fin n → Fin q) (τ : {u // u ∈ Ψ.active} → Fin q) :
    weight Ψ τ = F Ψ (ext Ψ.active σ τ) := by
  unfold weight F
  simp only [← ext_val Ψ.active σ τ]
  rw [Finset.prod_coe_sort Ψ.active (fun u => Ψ.field u (ext Ψ.active σ τ u))]
  congr 1
  rw [← Finset.prod_coe_sort Ψ.active]
  refine Finset.prod_congr rfl (fun u _ => ?_)
  rw [← Finset.prod_coe_sort Ψ.active]

theorem sum_eq (Ψ : Instance n q ℝ) (σ : Fin n → Fin q) (h : (Fin n → Fin q) → ℝ) :
    ∑ τ : ({u // u ∈ Ψ.active} → Fin q), h (ext Ψ.active σ τ) * weight Ψ τ =
      ∑ τ' ∈ univ.filter (fun τ' : Fin n → Fin q => ∀ u, u ∉ Ψ.active → τ' u = σ u),
        h τ' * F Ψ τ' := by
  simp only [weight_eq Ψ σ]
  refine Finset.sum_nbij' (ext Ψ.active σ) (fun τ' x => τ' x.val) ?_ ?_ ?_ ?_ ?_
  · intro τ _
    simp only [mem_filter, mem_univ, true_and]
    intro u hu
    simp [ext, hu]
  · intro _ _; exact mem_univ _
  · intro τ _
    funext x
    exact ext_val _ _ _ x
  · intro τ' hτ'
    simp only [mem_filter, mem_univ, true_and] at hτ'
    funext u
    by_cases hu : u ∈ Ψ.active
    · simp [ext, hu]
    · simp [ext, hu, hτ' u hu]
  · intro _ _; rfl

noncomputable def C (Φ : Instance n q ℝ) (σ : Fin n → Fin q) (j : ℕ) : ℝ :=
  (∏ u ∈ univ.filter (fun u : Fin n => ¬ j ≤ u.val), Φ.field u (σ u)) *
    ∏ u ∈ univ.filter (fun u : Fin n => ¬ j ≤ u.val),
      ∏ v ∈ univ.filter (fun u : Fin n => ¬ j ≤ u.val),
        if u < v ∧ Φ.graph.Adj u v then Φ.interaction u v (σ u) (σ v) else 1

theorem op_active (Φ : Instance n q ℝ) (σ : Fin n → Fin q) (j : ℕ) :
    (outerPinned Φ σ j).active = Φ.active.filter (fun u => j ≤ u.val) := rfl
theorem op_field (Φ : Instance n q ℝ) (σ : Fin n → Fin q) (j : ℕ) :
    (outerPinned Φ σ j).field = fun u a => Φ.field u a *
      ∏ v ∈ Φ.active.filter (fun v => v.val < j ∧ Φ.graph.Adj v u),
        Φ.interaction v u (σ v) a := rfl
theorem op_inter (Φ : Instance n q ℝ) (σ : Fin n → Fin q) (j : ℕ) :
    (outerPinned Φ σ j).interaction = Φ.interaction := rfl
theorem op_graph (Φ : Instance n q ℝ) (σ : Fin n → Fin q) (j : ℕ) :
    (outerPinned Φ σ j).graph = Φ.graph := rfl

theorem key (Φ : Instance n q ℝ) (hfull : Φ.active = univ) (σ : Fin n → Fin q) (j : ℕ)
    (τ' : Fin n → Fin q) (hτ : ∀ u : Fin n, u.val < j → τ' u = σ u) :
    F (outerPinned Φ σ j) τ' * C Φ σ j = F Φ τ' := by
  unfold F C
  rw [op_active, op_field, op_inter, op_graph, hfull]
  set S := univ.filter (fun u : Fin n => j ≤ u.val) with hS
  set P := univ.filter (fun u : Fin n => ¬ j ≤ u.val) with hP
  set E : Fin n → Fin n → ℝ := fun u v =>
    if u < v ∧ Φ.graph.Adj u v then Φ.interaction u v (τ' u) (τ' v) else 1 with hE
  have hPlt : ∀ u ∈ P, u.val < j := by
    intro u hu; simp only [hP, mem_filter, mem_univ, true_and] at hu; omega
  have hSle : ∀ u ∈ S, j ≤ u.val := by
    intro u hu; simpa only [hS, mem_filter, mem_univ, true_and] using hu
  -- C in terms of τ'
  have hC1 : (∏ u ∈ P, Φ.field u (σ u)) = ∏ u ∈ P, Φ.field u (τ' u) :=
    prod_congr rfl (fun u hu => by rw [hτ u (hPlt u hu)])
  have hC2 : (∏ u ∈ P, ∏ v ∈ P,
      if u < v ∧ Φ.graph.Adj u v then Φ.interaction u v (σ u) (σ v) else 1) =
      ∏ u ∈ P, ∏ v ∈ P, E u v :=
    prod_congr rfl (fun u hu => prod_congr rfl (fun v hv => by
      rw [hE]; dsimp only; rw [hτ u (hPlt u hu), hτ v (hPlt v hv)]))
  rw [hC1, hC2]
  have hL : (∏ u : Fin n, Φ.field u (τ' u)) =
      (∏ u ∈ S, Φ.field u (τ' u)) * ∏ u ∈ P, Φ.field u (τ' u) :=
    (prod_filter_mul_prod_filter_not univ _ _).symm
  have hEE : (∏ u : Fin n, ∏ v : Fin n, E u v) =
      ((∏ u ∈ S, ∏ v ∈ S, E u v) * ∏ u ∈ P, ∏ v ∈ S, E u v) *
      ((∏ u ∈ S, ∏ v ∈ P, E u v) * ∏ u ∈ P, ∏ v ∈ P, E u v) := by
    have h1 : (∏ u : Fin n, ∏ v : Fin n, E u v) =
        ∏ u : Fin n, ((∏ v ∈ S, E u v) * ∏ v ∈ P, E u v) :=
      prod_congr rfl (fun u _ => (prod_filter_mul_prod_filter_not univ _ _).symm)
    rw [h1, prod_mul_distrib, ← prod_filter_mul_prod_filter_not univ (fun u : Fin n => j ≤ u.val),
      ← prod_filter_mul_prod_filter_not univ (fun u : Fin n => j ≤ u.val)]
  have hT3 : (∏ u ∈ S, ∏ v ∈ P, E u v) = 1 := by
    refine prod_eq_one (fun u hu => prod_eq_one (fun v hv => ?_))
    have h1 := hSle u hu
    have h2 := hPlt v hv
    have : ¬ u < v := by rw [Fin.lt_def]; omega
    simp [hE, this]
  have hT2 : (∏ u ∈ P, ∏ v ∈ S, E u v) =
      ∏ v ∈ S, ∏ w ∈ univ.filter (fun w : Fin n => w.val < j ∧ Φ.graph.Adj w v),
        Φ.interaction w v (σ w) (τ' v) := by
    rw [prod_comm]
    refine prod_congr rfl (fun v hv => ?_)
    have hv' := hSle v hv
    rw [hP, prod_filter, prod_filter]
    refine prod_congr rfl (fun w _ => ?_)
    by_cases hw : j ≤ w.val
    · have : ¬ w.val < j := by omega
      simp [hw, this]
    · have hwj : w.val < j := by omega
      have hwv : w < v := by rw [Fin.lt_def]; omega
      simp [hw, hwj, hE, hwv, hτ w hwj]
  have hX : (∏ u ∈ S, Φ.field u (τ' u) *
      ∏ v ∈ univ.filter (fun v : Fin n => v.val < j ∧ Φ.graph.Adj v u),
        Φ.interaction v u (σ v) (τ' u)) =
      (∏ u ∈ S, Φ.field u (τ' u)) * ∏ u ∈ S,
      ∏ v ∈ univ.filter (fun v : Fin n => v.val < j ∧ Φ.graph.Adj v u),
        Φ.interaction v u (σ v) (τ' u) := prod_mul_distrib
  rw [hL, hEE, hT3, hT2, hX]
  ring

noncomputable def Sp (Φ : Instance n q ℝ) (σ : Fin n → Fin q) (j : ℕ) : ℝ :=
  ∑ τ' ∈ univ.filter (fun τ' : Fin n → Fin q => ∀ u : Fin n, u.val < j → τ' u = σ u), F Φ τ'

theorem F_pos (Φ : Instance n q ℝ) (hΦ : IsPositive Φ) (τ : Fin n → Fin q) : 0 < F Φ τ := by
  unfold F
  apply mul_pos
  · exact prod_pos (fun u hu => hΦ.1 u hu (τ u))
  · refine prod_pos (fun u hu => prod_pos (fun v hv => ?_))
    split_ifs with h
    · exact (hΦ.2 u hu v hv h.2).1 _ _
    · exact one_pos

theorem C_pos (Φ : Instance n q ℝ) (hfull : Φ.active = univ) (hΦ : IsPositive Φ)
    (σ : Fin n → Fin q) (j : ℕ) : 0 < C Φ σ j := by
  have hm : ∀ u, u ∈ Φ.active := fun u => hfull ▸ mem_univ u
  unfold C
  apply mul_pos
  · exact prod_pos (fun u _ => hΦ.1 u (hm u) (σ u))
  · refine prod_pos (fun u _ => prod_pos (fun v _ => ?_))
    split_ifs with h
    · exact (hΦ.2 u (hm u) v (hm v) h.2).1 _ _
    · exact one_pos

theorem Sp_pos (Φ : Instance n q ℝ) (hΦ : IsPositive Φ) (σ : Fin n → Fin q) (j : ℕ) :
    0 < Sp Φ σ j :=
  sum_pos (fun τ _ => F_pos Φ hΦ τ) ⟨σ, by simp⟩

theorem part_op (Φ : Instance n q ℝ) (hfull : Φ.active = univ) (σ : Fin n → Fin q) (j : ℕ) :
    partition (outerPinned Φ σ j) * C Φ σ j = Sp Φ σ j := by
  have h := sum_eq (outerPinned Φ σ j) σ (fun _ => 1)
  simp only [one_mul] at h
  unfold partition
  rw [h, sum_mul]
  have hf : univ.filter (fun τ' : Fin n → Fin q => ∀ u, u ∉ (outerPinned Φ σ j).active → τ' u = σ u)
      = univ.filter (fun τ' : Fin n → Fin q => ∀ u : Fin n, u.val < j → τ' u = σ u) := by
    apply filter_congr; intro τ' _
    rw [op_active, hfull]; simp only [mem_filter, mem_univ, true_and, not_le]
  rw [hf]; unfold Sp
  refine sum_congr rfl (fun τ' hτ' => ?_)
  simp only [mem_filter, mem_univ, true_and] at hτ'
  exact key Φ hfull σ j τ' hτ'

theorem num_op (Φ : Instance n q ℝ) (hfull : Φ.active = univ) (σ : Fin n → Fin q) (jj : Fin n) :
    (∑ τ : ({u // u ∈ (outerPinned Φ σ jj.val).active} → Fin q),
      if h : jj ∈ (outerPinned Φ σ jj.val).active then
        (if τ ⟨jj, h⟩ = σ jj then weight (outerPinned Φ σ jj.val) τ else 0) else 0) *
      C Φ σ jj.val = Sp Φ σ (jj.val + 1) := by
  have hmem : jj ∈ (outerPinned Φ σ jj.val).active := by
    rw [op_active, hfull]; simp
  have h1 : (∑ τ : ({u // u ∈ (outerPinned Φ σ jj.val).active} → Fin q),
      if h : jj ∈ (outerPinned Φ σ jj.val).active then
        (if τ ⟨jj, h⟩ = σ jj then weight (outerPinned Φ σ jj.val) τ else 0) else 0) =
      ∑ τ : ({u // u ∈ (outerPinned Φ σ jj.val).active} → Fin q),
        (fun τ' : Fin n → Fin q => if τ' jj = σ jj then (1:ℝ) else 0)
          (ext (outerPinned Φ σ jj.val).active σ τ) * weight (outerPinned Φ σ jj.val) τ := by
    refine sum_congr rfl (fun τ _ => ?_)
    rw [dif_pos hmem]
    have := ext_val (outerPinned Φ σ jj.val).active σ τ ⟨jj, hmem⟩
    simp only at this
    dsimp only
    rw [this]
    split_ifs <;> simp
  rw [h1, sum_eq (outerPinned Φ σ jj.val) σ (fun τ' => if τ' jj = σ jj then (1:ℝ) else 0), sum_mul]
  have hf : univ.filter (fun τ' : Fin n → Fin q =>
      ∀ u, u ∉ (outerPinned Φ σ jj.val).active → τ' u = σ u)
      = univ.filter (fun τ' : Fin n → Fin q => ∀ u : Fin n, u.val < jj.val → τ' u = σ u) := by
    apply filter_congr; intro τ' _
    rw [op_active, hfull]; simp only [mem_filter, mem_univ, true_and, not_le]
  rw [hf]
  have h2 : ∀ τ' ∈ univ.filter (fun τ' : Fin n → Fin q => ∀ u : Fin n, u.val < jj.val → τ' u = σ u),
      (if τ' jj = σ jj then (1:ℝ) else 0) * F (outerPinned Φ σ jj.val) τ' * C Φ σ jj.val =
      if τ' jj = σ jj then F Φ τ' else 0 := by
    intro τ' hτ'
    simp only [mem_filter, mem_univ, true_and] at hτ'
    split_ifs
    · rw [one_mul, key Φ hfull σ jj.val τ' hτ']
    · simp
  rw [sum_congr rfl h2, ← sum_filter, filter_filter]
  unfold Sp
  congr 1
  apply filter_congr
  intro τ' _
  constructor
  · rintro ⟨h1, h2⟩ u hu
    rcases Nat.lt_succ_iff_lt_or_eq.1 hu with h | h
    · exact h1 u h
    · have : u = jj := Fin.ext h
      rw [this]; exact h2
  · intro h
    exact ⟨fun u hu => h u (by omega), h jj (by omega)⟩

theorem tele (s : ℕ → ℝ) (hs : ∀ j, s j ≠ 0) (m : ℕ) :
    ∏ j ∈ range m, (s (j+1) / s j)⁻¹ = s 0 / s m := by
  induction m with
  | zero => simp [div_self (hs 0)]
  | succ m ih =>
    rw [prod_range_succ, ih]
    have := hs m; have := hs (m+1); have := hs 0
    field_simp

theorem saw (Φ : Instance n q ℝ) (σ : Fin n → Fin q) (j r : ℕ) :
    sawMax (outerPinned Φ σ j) r ≤ sawMax Φ r := by
  unfold sawMax
  split_ifs
  · exact le_refl _
  apply Finset.sup_le
  intro v hv
  rw [op_active] at hv
  refine le_trans ?_ (le_sup (mem_filter.1 hv).1)
  unfold sawCount
  apply card_le_card
  intro f
  simp only [mem_filter, mem_univ, true_and, op_active, op_graph]
  rintro ⟨h0, hinj, hact, hadj⟩
  exact ⟨h0, hinj, fun k => (hact k).1, hadj⟩

theorem main {n q : ℕ} (Φ : Instance n q ℝ)
    (hfull : Φ.active = Finset.univ) (hΦ : IsPositive Φ) (σ : Fin n → Fin q) :
    partition Φ = weight Φ (fun u => σ u.val) *
      ∏ j : Fin n, (marginal (outerPinned Φ σ j.val) j (σ j))⁻¹ := by
  have hS0 : partition Φ = Sp Φ σ 0 := by
    have h := sum_eq Φ σ (fun _ => 1)
    simp only [one_mul] at h
    unfold partition; rw [h]; unfold Sp
    congr 1
    apply filter_congr; intro τ' _
    rw [hfull]; simp
  have hW : weight Φ (fun u => σ u.val) = F Φ σ := by
    rw [weight_eq Φ σ]; congr 1; funext u; simp [ext]
  have hSn : Sp Φ σ n = F Φ σ := by
    unfold Sp
    have : univ.filter (fun τ' : Fin n → Fin q => ∀ u : Fin n, u.val < n → τ' u = σ u) = {σ} := by
      ext τ'; simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · intro h; funext u; exact h u u.2
      · rintro rfl u _; rfl
    rw [this, sum_singleton]
  have hmarg : ∀ j : Fin n, marginal (outerPinned Φ σ j.val) j (σ j) =
      Sp Φ σ (j.val + 1) / Sp Φ σ j.val := by
    intro j
    have hC := (C_pos Φ hfull hΦ σ j.val).ne'
    have hP := part_op Φ hfull σ j.val
    have hN := num_op Φ hfull σ j
    unfold marginal
    rw [← hP, ← hN]
    field_simp
  have hs : ∀ j, Sp Φ σ j ≠ 0 := fun j => (Sp_pos Φ hΦ σ j).ne'
  rw [hW]
  simp_rw [hmarg]
  rw [Fin.prod_univ_eq_prod_range (fun j => (Sp Φ σ (j + 1) / Sp Φ σ j)⁻¹) n, tele _ hs n,
    hSn, hS0]
  have := hs n
  rw [← hSn]
  field_simp

end SRAux

open SRAux in
theorem solution_core {n q : ℕ} (_hq : 0 < q) (Φ : Instance n q ℝ)
    (hfull : Φ.active = Finset.univ) (hΦ : IsPositive Φ) (σ : Fin n → Fin q) :
    partition Φ = weight Φ (fun u => σ u.val) *
      ∏ j : Fin n, (marginal (outerPinned Φ σ j.val) j (σ j))⁻¹ ∧
    (∀ (j r : ℕ), sawMax (outerPinned Φ σ j) r ≤ sawMax Φ r) :=
  ⟨SRAux.main Φ hfull hΦ σ, fun j r => SRAux.saw Φ σ j r⟩

end MultiSpinCounting.Positive


open MultiSpinCounting.Positive in
theorem solution {n q : ℕ} (hq : 0 < q) (Φ : Instance n q ℝ)
    (hfull : Φ.active = Finset.univ) (hΦ : IsPositive Φ) (σ : Fin n → Fin q) :
    partition Φ = weight Φ (fun u => σ u.val) *
      ∏ j : Fin n, (marginal (outerPinned Φ σ j.val) j (σ j))⁻¹ ∧
    (∀ (j r : ℕ), sawMax (outerPinned Φ σ j) r ≤ sawMax Φ r) :=
  solution_core hq Φ hfull hΦ σ
