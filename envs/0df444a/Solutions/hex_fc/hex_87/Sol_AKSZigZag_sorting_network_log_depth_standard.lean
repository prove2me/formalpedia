-- Prove2me | solution 1 for AKSZigZag.sorting_network_log_depth_standard
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-11-30T06:47:12.419616+00:00
-- url     : https://prove2.me/submissions/7c4b54b8-61f6-492c-8ded-a4a60bab9ae6

import Mathlib
import Definitions.hex_a7.hex_3d.Def_AKSSorting_Core_ComparatorNetwork
import Definitions.hex_f4.hex_b2.Def_AKSZigZag_IsStandard
import Theorems.hex_d5.hex_ec.Thm_AKSSorting_Core_aks_sorting_network_log_depth

namespace AKSStdAux
open AKSSorting.Core

variable {n : ℕ}

theorem ce_relabel {α : Type} [LinearOrder α] (σ : Equiv.Perm (Fin n)) (i j : Fin n)
    (y : Fin n → α) :
    compareExchange (σ i) (σ j) (y ∘ σ.symm) = compareExchange i j y ∘ σ.symm := by
  funext k
  obtain ⟨k, rfl⟩ := σ.surjective k
  simp only [compareExchange, Function.comp_apply, Equiv.symm_apply_apply,
    Function.update_apply, σ.injective.eq_iff]

theorem ce_swap {α : Type} [LinearOrder α] (i j : Fin n) (hij : i ≠ j) (y : Fin n → α) :
    compareExchange j i y = compareExchange i j y ∘ Equiv.swap i j := by
  funext k
  simp only [compareExchange, Function.comp_apply, Function.update_apply]
  by_cases hi : k = i
  · subst hi; simp [Equiv.swap_apply_left, max_comm]
  · by_cases hj : k = j
    · subst hj; simp [Equiv.swap_apply_right, hi, min_comm]
      try (intro h; subst h; rfl)
    · simp [Equiv.swap_apply_of_ne_of_ne hi hj, hi, hj]

/-- Orient a relabelled comparator so that its first register is the smaller one. -/
def orient (σ : Equiv.Perm (Fin n)) (p : Fin n × Fin n) : Fin n × Fin n :=
  if σ p.1 < σ p.2 then (σ p.1, σ p.2) else (σ p.2, σ p.1)

/-- Update the running relabelling after one comparator (layer-start relabelling `σ`). -/
def step (σ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin n)) (p : Fin n × Fin n) :
    Equiv.Perm (Fin n) :=
  if σ p.1 < σ p.2 then τ else τ.trans (Equiv.swap (σ p.1) (σ p.2))

def endpoints (L : List (Fin n × Fin n)) : List (Fin n) := L.flatMap fun p => [p.1, p.2]

theorem layer_eval {α : Type} [LinearOrder α] (σ : Equiv.Perm (Fin n)) :
    ∀ (L : List (Fin n × Fin n)), (endpoints L).Nodup → (∀ p ∈ L, p.1 ≠ p.2) →
    ∀ (τ : Equiv.Perm (Fin n)) (y : Fin n → α),
      (∀ p ∈ L, τ p.1 = σ p.1 ∧ τ p.2 = σ p.2) →
      ComparatorNetwork.evalLayer (L.map (orient σ)) (y ∘ τ.symm) =
        ComparatorNetwork.evalLayer L y ∘ (L.foldl (step σ) τ).symm
  | [], _, _, τ, y, _ => by simp [ComparatorNetwork.evalLayer]
  | p :: L, hnd, hne, τ, y, hτ => by
    have hnd' : (endpoints (p :: L)).Nodup := hnd
    simp only [endpoints, List.flatMap_cons] at hnd'
    rw [List.nodup_append] at hnd'
    obtain ⟨hp, hL, hdisj⟩ := hnd'
    have hp1 := (hτ p (by simp)).1
    have hp2 := (hτ p (by simp)).2
    have hpne : p.1 ≠ p.2 := hne p (by simp)
    -- one comparator
    have hone : compareExchange (orient σ p).1 (orient σ p).2 (y ∘ τ.symm) =
        compareExchange p.1 p.2 y ∘ (step σ τ p).symm := by
      unfold orient step
      split_ifs with h
      · simp only; rw [← hp1, ← hp2, ce_relabel]
      · simp only
        rw [← hp1, ← hp2, ce_swap (τ p.1) (τ p.2) (fun e => hpne (τ.injective e)), ce_relabel]
        funext k; simp [hp1, hp2]
    have hmemL : ∀ q ∈ L, q.1 ∈ endpoints L ∧ q.2 ∈ endpoints L := by
      intro q hq
      exact ⟨List.mem_flatMap.mpr ⟨q, hq, by simp⟩, List.mem_flatMap.mpr ⟨q, hq, by simp⟩⟩
    have hnot : ∀ x ∈ endpoints L, x ≠ p.1 ∧ x ≠ p.2 := by
      intro x hx
      constructor
      · intro h; subst h; exact (hdisj p.1 (by simp) p.1 hx) rfl
      · intro h; subst h; exact (hdisj p.2 (by simp) p.2 hx) rfl
    have hτ' : ∀ q ∈ L, step σ τ p q.1 = σ q.1 ∧ step σ τ p q.2 = σ q.2 := by
      intro q hq
      have hq1 := (hτ q (by simp [hq])).1
      have hq2 := (hτ q (by simp [hq])).2
      obtain ⟨m1, m2⟩ := hmemL q hq
      obtain ⟨a1, b1⟩ := hnot _ m1
      obtain ⟨a2, b2⟩ := hnot _ m2
      unfold step
      split_ifs
      · exact ⟨hq1, hq2⟩
      · simp only [Equiv.trans_apply, hq1, hq2]
        exact ⟨Equiv.swap_apply_of_ne_of_ne (fun e => a1 (σ.injective e)) (fun e => b1 (σ.injective e)),
          Equiv.swap_apply_of_ne_of_ne (fun e => a2 (σ.injective e)) (fun e => b2 (σ.injective e))⟩
    show ComparatorNetwork.evalLayer (L.map (orient σ))
        (compareExchange (orient σ p).1 (orient σ p).2 (y ∘ τ.symm)) =
      ComparatorNetwork.evalLayer L (compareExchange p.1 p.2 y) ∘ (L.foldl (step σ) (step σ τ p)).symm
    rw [hone]
    exact layer_eval σ L hL (fun q hq => hne q (by simp [hq])) (step σ τ p) _ hτ'

def stdLayers : List (List (Fin n × Fin n)) → Equiv.Perm (Fin n) → List (List (Fin n × Fin n))
  | [], _ => []
  | L :: Ls, σ => L.map (orient σ) :: stdLayers Ls (L.foldl (step σ) σ)

def finalPerm : List (List (Fin n × Fin n)) → Equiv.Perm (Fin n) → Equiv.Perm (Fin n)
  | [], σ => σ
  | L :: Ls, σ => finalPerm Ls (L.foldl (step σ) σ)

theorem net_eval {α : Type} [LinearOrder α] : ∀ (Ls : List (List (Fin n × Fin n))),
    (∀ L ∈ Ls, (endpoints L).Nodup) → (∀ L ∈ Ls, ∀ p ∈ L, p.1 ≠ p.2) →
    ∀ (σ : Equiv.Perm (Fin n)) (y : Fin n → α),
      (stdLayers Ls σ).foldl (fun z L => ComparatorNetwork.evalLayer L z) (y ∘ σ.symm) =
        (Ls.foldl (fun z L => ComparatorNetwork.evalLayer L z) y) ∘ (finalPerm Ls σ).symm
  | [], _, _, σ, y => by simp [stdLayers, finalPerm]
  | L :: Ls, hnd, hne, σ, y => by
    simp only [stdLayers, finalPerm, List.foldl_cons]
    rw [layer_eval σ L (hnd L (by simp)) (hne L (by simp)) σ y (fun p _ => ⟨rfl, rfl⟩)]
    exact net_eval Ls (fun L h => hnd L (by simp [h])) (fun L h => hne L (by simp [h])) _ _

theorem orient_ne (σ : Equiv.Perm (Fin n)) (p : Fin n × Fin n) (h : p.1 ≠ p.2) :
    (orient σ p).1 ≠ (orient σ p).2 := by
  unfold orient
  split_ifs
  · exact fun e => h (σ.injective e)
  · exact fun e => h (σ.injective e.symm)

theorem orient_lt (σ : Equiv.Perm (Fin n)) (p : Fin n × Fin n) (h : p.1 ≠ p.2) :
    (orient σ p).1 < (orient σ p).2 := by
  unfold orient
  split_ifs with h'
  · exact h'
  · exact lt_of_le_of_ne (not_lt.mp h') (fun e => h (σ.injective e.symm))

theorem endpoints_orient (σ : Equiv.Perm (Fin n)) (L : List (Fin n × Fin n)) :
    (endpoints (L.map (orient σ))).Perm ((endpoints L).map σ) := by
  unfold endpoints
  rw [List.flatMap_map, List.map_flatMap]
  apply List.Perm.flatMap_left
  intro p _
  unfold orient
  split_ifs
  · simp
  · simp only [List.map_cons, List.map_nil]; exact List.Perm.swap _ _ _

theorem mem_stdLayers : ∀ (Ls : List (List (Fin n × Fin n))) (σ : Equiv.Perm (Fin n)),
    ∀ L' ∈ stdLayers Ls σ, ∃ L ∈ Ls, ∃ τ : Equiv.Perm (Fin n), L' = L.map (orient τ)
  | [], _ => by simp [stdLayers]
  | L :: Ls, σ => by
    intro L' hL'
    simp only [stdLayers, List.mem_cons] at hL'
    rcases hL' with rfl | h
    · exact ⟨L, by simp, σ, rfl⟩
    · obtain ⟨L₀, h₀, τ, rfl⟩ := mem_stdLayers Ls _ L' h
      exact ⟨L₀, by simp [h₀], τ, rfl⟩

theorem length_stdLayers : ∀ (Ls : List (List (Fin n × Fin n))) (σ : Equiv.Perm (Fin n)),
    (stdLayers Ls σ).map List.length = Ls.map List.length
  | [], _ => rfl
  | L :: Ls, σ => by simp [stdLayers, length_stdLayers Ls]

/-- The standardized network. -/
def stdNet (N : ComparatorNetwork n) : ComparatorNetwork n where
  layers := stdLayers N.layers 1
  ne := by
    intro L' hL' p hp
    obtain ⟨L, hL, τ, rfl⟩ := mem_stdLayers _ _ L' hL'
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact orient_ne τ q (N.ne L hL q hq)
  disjoint := by
    intro L' hL'
    obtain ⟨L, hL, τ, rfl⟩ := mem_stdLayers _ _ L' hL'
    exact (endpoints_orient τ L).nodup_iff.mpr ((N.disjoint L hL).map τ.injective)

theorem stdNet_standard (N : ComparatorNetwork n) : AKSZigZag.IsStandard (stdNet N) := by
  intro L' hL' p hp
  obtain ⟨L, hL, τ, rfl⟩ := mem_stdLayers _ _ L' hL'
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact orient_lt τ q (N.ne L hL q hq)

theorem stdNet_depth (N : ComparatorNetwork n) : (stdNet N).depth = N.depth := by
  have := congrArg List.length (length_stdLayers N.layers 1)
  simpa [ComparatorNetwork.depth, stdNet] using this

theorem stdNet_size (N : ComparatorNetwork n) : (stdNet N).size = N.size := by
  simp [ComparatorNetwork.size, stdNet, length_stdLayers]

theorem ce_mono {α : Type} [LinearOrder α] (i j : Fin n) (hij : i < j) (y : Fin n → α)
    (hy : Monotone y) : compareExchange i j y = y := by
  have h : y i ≤ y j := hy hij.le
  unfold compareExchange
  rw [min_eq_left h, max_eq_right h, Function.update_eq_self, Function.update_eq_self]

theorem layer_mono {α : Type} [LinearOrder α] : ∀ (L : List (Fin n × Fin n)),
    (∀ p ∈ L, p.1 < p.2) → ∀ y : Fin n → α, Monotone y → ComparatorNetwork.evalLayer L y = y
  | [], _, y, _ => rfl
  | p :: L, h, y, hy => by
    show ComparatorNetwork.evalLayer L (compareExchange p.1 p.2 y) = y
    rw [ce_mono p.1 p.2 (h p (by simp)) y hy]
    exact layer_mono L (fun q hq => h q (by simp [hq])) y hy

theorem net_mono {α : Type} [LinearOrder α] : ∀ (Ls : List (List (Fin n × Fin n))),
    (∀ L ∈ Ls, ∀ p ∈ L, p.1 < p.2) → ∀ y : Fin n → α, Monotone y →
      Ls.foldl (fun z L => ComparatorNetwork.evalLayer L z) y = y
  | [], _, y, _ => rfl
  | L :: Ls, h, y, hy => by
    simp only [List.foldl_cons]
    rw [layer_mono L (h L (by simp)) y hy]
    exact net_mono Ls (fun L hL => h L (by simp [hL])) y hy

theorem stdNet_eval (N : ComparatorNetwork n) {α : Type} [LinearOrder α] (y : Fin n → α) :
    (stdNet N).eval y = N.eval y ∘ (finalPerm N.layers 1).symm := by
  have := net_eval (α := α) N.layers (fun L h => N.disjoint L h) (fun L h => N.ne L h) 1 y
  have h1 : (y ∘ ⇑(Equiv.symm (1 : Equiv.Perm (Fin n)))) = y := by funext k; rfl
  rw [h1] at this
  exact this

theorem stdNet_sorts (N : ComparatorNetwork n) (hN : N.Sorts) : (stdNet N).Sorts := by
  intro α _ x
  set π := finalPerm N.layers 1
  -- the standardized network fixes the sorted input `id`
  have hid : (stdNet N).eval (id : Fin n → Fin n) = id :=
    net_mono _ (fun L hL p hp => stdNet_standard N L hL p hp) id monotone_id
  have hπ : N.eval (id : Fin n → Fin n) = π := by
    have h2 := stdNet_eval N (id : Fin n → Fin n)
    rw [hid] at h2
    funext k
    have := congrFun h2 (π k)
    change π k = N.eval id (π.symm (π k)) at this
    rw [Equiv.symm_apply_apply] at this
    exact this.symm
  have hmono : Monotone (π : Fin n → Fin n) := hπ ▸ hN (Fin n) id
  have hsm : StrictMono (π : Fin n → Fin n) := hmono.strictMono_of_injective π.injective
  have hπid : ∀ k, π k = k := by
    intro k
    have := congrArg (fun e : Fin n ≃o Fin n => e k)
      (Subsingleton.elim (StrictMono.orderIsoOfSurjective π hsm π.surjective) (OrderIso.refl _))
    simpa using this
  have hsymm : ∀ k, π.symm k = k := fun k => by
    rw [Equiv.symm_apply_eq, hπid]
  rw [stdNet_eval]
  have : (N.eval x ∘ π.symm) = N.eval x := by funext k; simp [hsymm]
  rw [this]
  exact hN α x

end AKSStdAux

open AKSSorting.Core AKSStdAux in
theorem solution :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, ∃ N : ComparatorNetwork n,
      AKSZigZag.IsStandard N ∧
      (N.depth : ℝ) ≤ c * Real.logb 2 n ∧
      (N.size : ℝ) ≤ c * n * Real.logb 2 n ∧
      N.Sorts := by
  obtain ⟨c, hc, h⟩ := aks_sorting_network_log_depth
  refine ⟨c, hc, fun n => ?_⟩
  by_cases hn : 2 ≤ n
  · obtain ⟨N, hd, hs, hN⟩ := h n hn
    exact ⟨stdNet N, stdNet_standard N, by rw [stdNet_depth]; exact hd,
      by rw [stdNet_size]; exact hs, stdNet_sorts N hN⟩
  · have hlog : Real.logb 2 n = 0 := by
      interval_cases n <;> simp
    refine ⟨⟨[], by simp, by simp⟩, by simp [AKSZigZag.IsStandard], ?_, ?_, ?_⟩
    · simp [ComparatorNetwork.depth, hlog]
    · simp [ComparatorNetwork.size, hlog]
    · intro α _ x a b _
      have : a = b := by
        apply Fin.ext; omega
      rw [this]
