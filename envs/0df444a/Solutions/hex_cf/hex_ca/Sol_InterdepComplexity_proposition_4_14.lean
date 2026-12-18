-- Prove2me | solution 1 for InterdepComplexity.proposition_4_14
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T00:42:57.808483+00:00
-- url     : https://prove2.me/submissions/ade54f17-b974-47fd-ac63-a4ed609a4ffa

import Mathlib
import Definitions.hex_cf.hex_11.Def_InterdepComplexity_Model
import Definitions.hex_2b.hex_84.Def_InterdepComplexity_SignalClasses
import Definitions.hex_7c.hex_0c.Def_InterdepComplexity_TwoAgents

set_option autoImplicit false

namespace InterdepComplexity.P414

variable {k : ℕ}

theorem iSup_two (f : Fin 2 → ℝ) : (⨆ j, f j) = max (f 0) (f 1) := by
  apply le_antisymm
  · apply ciSup_le; intro j; fin_cases j
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact max_le (le_ciSup (Set.finite_range f).bddAbove 0) (le_ciSup (Set.finite_range f).bddAbove 1)

theorem iInf_two (f : Fin 2 → ℝ) : (⨅ j, f j) = min (f 0) (f 1) := by
  apply le_antisymm
  · exact le_min (ciInf_le (Set.finite_range f).bddBelow 0) (ciInf_le (Set.finite_range f).bddBelow 1)
  · apply le_ciInf; intro j; fin_cases j
    · exact min_le_left _ _
    · exact min_le_right _ _

theorem join_upd (i : Fin 2) (t t' : Fin k) (r : Others 2 k i) :
    join i t r = Function.update (join i t' r) i t := by
  funext j; unfold join; by_cases h : j = i
  · subst h; simp
  · simp [h]

theorem join0_1 (t : Fin k) (r : Others 2 k 0) : join 0 t r 1 = r ⟨1, by decide⟩ := by
  simp [join]
theorem join1_0 (t : Fin k) (r : Others 2 k 1) : join 1 t r 0 = r ⟨0, by decide⟩ := by
  simp [join]
theorem join_self' (i : Fin 2) (t : Fin k) (r : Others 2 k i) : join i t r i = t := by
  simp [join]

/-- along `≺` for a relation whose arcs only raise signal 0 / lower signal 1 -/
theorem prec_coord (σ : SignalOrders 2 k)
    (h0 : ∀ r t t', σ 0 r t t' → t ≤ t') (h1 : ∀ r t t', σ 1 r t t' → t ≤ t')
    {a b : Profile 2 k} (h : Relation.TransGen (arc σ) a b) : a 0 ≤ b 0 ∧ b 1 ≤ a 1 := by
  have harc : ∀ a b, arc σ a b → a 0 ≤ b 0 ∧ b 1 ≤ a 1 := by
    rintro a b (⟨r, t, t', hσ, rfl, rfl⟩ | ⟨r, t, t', hσ, rfl, rfl⟩)
    · rw [join_self', join_self', join0_1, join0_1]; exact ⟨h0 r t t' hσ, le_rfl⟩
    · rw [join_self', join_self', join1_0, join1_0]; exact ⟨le_rfl, h1 r t t' hσ⟩
  induction h with
  | single hab => exact harc _ _ hab
  | tail _ hbc ih =>
      have := harc _ _ hbc
      exact ⟨ih.1.trans this.1, this.2.trans ih.2⟩

theorem fin2_ne {i : Fin 2} : i ≠ 0 → i = 1 := by
  intro h; fin_cases i
  · exact absurd rfl h
  · rfl

/-! ### Values -/

theorem val_orders_le (v : Fin 2 → Profile 2 k → ℝ) (hv : IsNondecreasing v) (i : Fin 2) (r t t')
    (h : valueOrders v i r t t') : t ≤ t' := by
  by_contra hc; push Not at hc
  unfold valueOrders at h
  have := hv i i (join i t r) t' t hc.le
  rw [← join_upd i t' t r, ← join_upd i t t r] at this
  linarith

theorem val_bad (v : Fin 2 → Profile 2 k → ℝ) (hpos : ∀ i s, 0 < v i s) (α : ℝ) (hα : 1 ≤ α)
    (i j : Fin 2) (hij : i ≠ j) (s : Profile 2 k) (h : α < 1 / valueRatios v i s) :
    α * v i s < v j s := by
  unfold valueRatios at h
  rw [iSup_two, one_div_div, lt_div_iff₀ (hpos i s)] at h
  have hvi := hpos i s
  have two : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  rcases two i with rfl | rfl <;> rcases two j with rfl | rfl
  · exact absurd rfl hij
  · rcases le_total (v 0 s) (v 1 s) with hh | hh
    · rw [max_eq_right hh] at h; linarith
    · rw [max_eq_left hh] at h; nlinarith
  · rcases le_total (v 0 s) (v 1 s) with hh | hh
    · rw [max_eq_right hh] at h; nlinarith
    · rw [max_eq_left hh] at h; linarith
  · exact absurd rfl hij

theorem part_i (α : ℝ) (hα : 1 ≤ α) (v : Fin 2 → Profile 2 k → ℝ) (hpos : ∀ i s, 0 < v i s)
    (hv : IsNondecreasing v) (hsc : IsSingleCrossingValues α v) :
    ¬ ∃ a b, IsDetConflictPair (valueRatios v) (valueOrders v) α a b := by
  rintro ⟨a, b, ⟨htr, -⟩, hlt⟩
  obtain ⟨ha0, hb1⟩ := prec_coord _ (val_orders_le v hv 0) (val_orders_le v hv 1) htr
  rw [lt_min_iff] at hlt
  have hA := val_bad v hpos α hα 1 0 (by decide) a hlt.1   -- α v1(a) < v0(a)
  have hB := val_bad v hpos α hα 0 1 (by decide) b hlt.2   -- α v0(b) < v1(b)
  -- the corner c = (a0, b1)
  set c : Profile 2 k := Function.update b 0 (a 0) with hc
  have hcb : Function.update c 0 (b 0) = b := by rw [hc]; simp
  have hca : Function.update c 1 (a 1) = a := by
    funext j; fin_cases j <;> simp [hc, Function.update_apply]
  have hc0 : c 0 = a 0 := by simp [hc]
  have hc1 : c 1 = b 1 := by simp [hc]
  have s1 := hsc 0 c (b 0) (by rw [hc0]; exact ha0) 1 (by decide)
  have s2 := hsc 1 c (a 1) (by rw [hc1]; exact hb1) 0 (by decide)
  rw [hcb] at s1; rw [hca] at s2
  have p0 := hpos 0 c; have p1 := hpos 1 c
  nlinarith

/-! ### Costs -/

theorem cost_orders_le (c : Fin 2 → Profile 2 k → ℝ) (hc : IsNonincreasing c) (i : Fin 2) (r t t')
    (h : costOrders c i r t t') : t ≤ t' := by
  by_contra hcon; push Not at hcon
  unfold costOrders at h
  have := hc i i (join i t r) t' t hcon.le
  rw [← join_upd i t' t r, ← join_upd i t t r] at this
  linarith

theorem cost_bad (c : Fin 2 → Profile 2 k → ℝ) (hpos : ∀ i s, 0 < c i s) (α : ℝ) (hα : 1 ≤ α)
    (i j : Fin 2) (hij : i ≠ j) (s : Profile 2 k) (h : α < 1 / costRatios c i s) :
    α * c j s < c i s := by
  unfold costRatios at h
  have hm : 0 < min (c 0 s) (c 1 s) := lt_min (hpos 0 s) (hpos 1 s)
  rw [iInf_two, one_div_div, lt_div_iff₀ hm] at h
  have hci := hpos i s
  have two : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  rcases two i with rfl | rfl <;> rcases two j with rfl | rfl
  · exact absurd rfl hij
  · rcases le_total (c 0 s) (c 1 s) with hh | hh
    · rw [min_eq_left hh] at h; nlinarith
    · rw [min_eq_right hh] at h; linarith
  · rcases le_total (c 0 s) (c 1 s) with hh | hh
    · rw [min_eq_left hh] at h; linarith
    · rw [min_eq_right hh] at h; nlinarith
  · exact absurd rfl hij

theorem part_ii (α : ℝ) (hα : 1 ≤ α) (c : Fin 2 → Profile 2 k → ℝ) (hpos : ∀ i s, 0 < c i s)
    (hc : IsNonincreasing c) (hsc : IsSingleCrossingCosts α c) :
    ¬ ∃ a b, IsDetConflictPair (costRatios c) (costOrders c) α a b := by
  rintro ⟨a, b, ⟨htr, -⟩, hlt⟩
  obtain ⟨ha0, hb1⟩ := prec_coord _ (cost_orders_le c hc 0) (cost_orders_le c hc 1) htr
  rw [lt_min_iff] at hlt
  have hA := cost_bad c hpos α hα 1 0 (by decide) a hlt.1   -- α c0(a) < c1(a)
  have hB := cost_bad c hpos α hα 0 1 (by decide) b hlt.2   -- α c1(b) < c0(b)
  -- the corner d = (b0, a1)
  set d : Profile 2 k := Function.update a 0 (b 0) with hd
  have had : Function.update a 0 (b 0) = d := rfl
  have hbd : Function.update b 1 (a 1) = d := by
    funext j; fin_cases j <;> simp [hd, Function.update_apply]
  have s1 := hsc 0 a (b 0) ha0 1 (by decide)
  have s2 := hsc 1 b (a 1) hb1 0 (by decide)
  rw [had] at s1; rw [hbd] at s2
  have p0 := hpos 0 d; have p1 := hpos 1 d
  nlinarith

/-! ### The example (`n = k = 2`) -/

/-- the paper's example (0-based: agent `0` is the paper's agent 1, signal `0` is signal 1) -/
noncomputable def vEx (α : ℝ) : Fin 2 → Profile 2 2 → ℝ := fun i s =>
  if i = 0 then (if s 1 = 0 then 1 / α else 1)
  else (if s 0 = 0 then 1 / α ^ 2 else if s 1 = 0 then 1 / α else 1)

section ex
variable (α : ℝ) (hα : 1 < α)
include hα

theorem vEx_pos (i s) : 0 < vEx α i s := by
  have : 0 < α := by linarith
  unfold vEx; split_ifs <;> positivity

theorem vEx_ge (s : Profile 2 2) : vEx α 1 s ≤ vEx α 0 s := by
  have h0 : 0 < α := by linarith
  have e1 : 1 / α ≤ 1 := by rw [div_le_one h0]; linarith
  have e2 : 1 / α ^ 2 ≤ 1 / α := by
    apply one_div_le_one_div_of_le h0; nlinarith
  unfold vEx; simp only [one_ne_zero, if_false, if_true]
  split_ifs <;> linarith

theorem vEx_mono_aux (s : Profile 2 2) (j : Fin 2) (t t' : Fin 2) (h : t ≤ t') (m : Fin 2) :
    (Function.update s j t) m ≤ (Function.update s j t') m := by
  by_cases hm : m = j
  · subst hm; simp [h]
  · simp [Function.update_of_ne hm]

theorem vEx_nondec : IsNondecreasing (vEx α) := by
  have h0 : 0 < α := by linarith
  have e1 : 1 / α ≤ 1 := by rw [div_le_one h0]; linarith
  have e2 : 1 / α ^ 2 ≤ 1 / α := by
    apply one_div_le_one_div_of_le h0; nlinarith
  have e3 : 1 / α ^ 2 ≤ 1 := e2.trans e1
  intro i j s t t' h
  have m0 := vEx_mono_aux α hα s j t t' h 0
  have m1 := vEx_mono_aux α hα s j t t' h 1
  set u := Function.update s j t
  set u' := Function.update s j t'
  -- a coordinate that is `≠ 0` stays `≠ 0`
  have z0 : u' 0 = 0 → u 0 = 0 := fun e => by
    have : u 0 ≤ 0 := le_of_le_of_eq m0 e
    exact Fin.le_zero_iff.1 this
  have z1 : u' 1 = 0 → u 1 = 0 := fun e => by
    have : u 1 ≤ 0 := le_of_le_of_eq m1 e
    exact Fin.le_zero_iff.1 this
  unfold vEx
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, if_true]
    by_cases a1 : u' 1 = 0
    · rw [if_pos (z1 a1), if_pos a1]
    · rw [if_neg a1]; split_ifs <;> linarith
  · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, if_false]
    by_cases a0 : u' 0 = 0
    · rw [if_pos (z0 a0), if_pos a0]
    · rw [if_neg a0]
      by_cases a1 : u' 1 = 0
      · rw [if_pos a1, if_pos (z1 a1)]; split_ifs <;> linarith
      · rw [if_neg a1]; split_ifs <;> linarith

theorem vEx_not_sc : ¬ IsSingleCrossingValues α (vEx α) := by
  intro h
  have h0 : 0 < α := by linarith
  have := h 1 (fun _ => 0) 1 (by decide) 0 (by decide)
  simp [vEx, Function.update_apply] at this
  have e1 : 1 / α < 1 := by rw [div_lt_one h0]; exact hα
  rw [one_div] at e1
  linarith

theorem rho0_one (s : Profile 2 2) : valueRatios (vEx α) 0 s = 1 := by
  unfold valueRatios
  rw [iSup_two, max_eq_left (vEx_ge α hα s), div_self (vEx_pos α hα 0 s).ne']

theorem vEx_noconf : ¬ ∃ a b, IsDetConflictPair (valueRatios (vEx α)) (valueOrders (vEx α)) α a b := by
  rintro ⟨a, b, -, hlt⟩
  rw [lt_min_iff, rho0_one α hα b] at hlt
  linarith [hlt.2]

theorem cEx_noninc : IsNonincreasing (fun i s => 1 / vEx α i s) := by
  intro i j s t t' h
  exact one_div_le_one_div_of_le (vEx_pos α hα _ _) (vEx_nondec α hα i j s t t' h)

theorem cEx_not_sc : ¬ IsSingleCrossingCosts α (fun i s => 1 / vEx α i s) := by
  intro h
  have h0 : 0 < α := by linarith
  have := h 1 (fun _ => 0) 1 (by decide) 0 (by decide)
  simp [vEx, Function.update_apply] at this
  linarith

theorem cEx_rho0 (s : Profile 2 2) : costRatios (fun i s => 1 / vEx α i s) 0 s = 1 := by
  unfold costRatios
  have hle : 1 / vEx α 0 s ≤ 1 / vEx α 1 s :=
    one_div_le_one_div_of_le (vEx_pos α hα 1 s) (vEx_ge α hα s)
  rw [iInf_two, min_eq_left hle, div_self (by have := vEx_pos α hα 0 s; positivity)]

theorem cEx_noconf : ¬ ∃ a b, IsDetConflictPair (costRatios (fun i s => 1 / vEx α i s))
    (costOrders (fun i s => 1 / vEx α i s)) α a b := by
  rintro ⟨a, b, -, hlt⟩
  rw [lt_min_iff, cEx_rho0 α hα b] at hlt
  linarith [hlt.2]

end ex

end InterdepComplexity.P414

open InterdepComplexity InterdepComplexity.P414 in
theorem solution :
    (∀ (k : ℕ) (α : ℝ), 1 ≤ α → ∀ v : Fin 2 → Profile 2 k → ℝ, (∀ i s, 0 < v i s) →
      IsNondecreasing v → IsSingleCrossingValues α v →
        ¬ ∃ a b, IsDetConflictPair (valueRatios v) (valueOrders v) α a b) ∧
    (∀ (k : ℕ) (α : ℝ), 1 ≤ α → ∀ c : Fin 2 → Profile 2 k → ℝ, (∀ i s, 0 < c i s) →
      IsNonincreasing c → IsSingleCrossingCosts α c →
        ¬ ∃ a b, IsDetConflictPair (costRatios c) (costOrders c) α a b) ∧
    (∀ α : ℝ, 1 < α → ∃ v : Fin 2 → Profile 2 2 → ℝ, (∀ i s, 0 < v i s) ∧
      IsNondecreasing v ∧ ¬ IsSingleCrossingValues α v ∧
        ¬ ∃ a b, IsDetConflictPair (valueRatios v) (valueOrders v) α a b) ∧
    (∀ α : ℝ, 1 < α → ∃ c : Fin 2 → Profile 2 2 → ℝ, (∀ i s, 0 < c i s) ∧
      IsNonincreasing c ∧ ¬ IsSingleCrossingCosts α c ∧
        ¬ ∃ a b, IsDetConflictPair (costRatios c) (costOrders c) α a b) := by
  refine ⟨fun k α hα v hv hm hsc => part_i α hα v hv hm hsc,
    fun k α hα c hc hm hsc => part_ii α hα c hc hm hsc,
    fun α hα => ⟨vEx α, vEx_pos α hα, vEx_nondec α hα, vEx_not_sc α hα, vEx_noconf α hα⟩,
    fun α hα => ⟨fun i s => 1 / vEx α i s, fun i s => by have := vEx_pos α hα i s; positivity,
      cEx_noninc α hα, cEx_not_sc α hα, cEx_noconf α hα⟩⟩
