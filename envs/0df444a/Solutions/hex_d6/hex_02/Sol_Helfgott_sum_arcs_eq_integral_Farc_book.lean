-- Prove2me | solution 1 for Helfgott.sum_arcs_eq_integral_Farc_book
-- status  : ACCEPTED   (disprove)
-- author  : @Barry Zhou
-- created : 2026-12-12T21:47:21.643751+00:00
-- url     : https://prove2.me/submissions/ac3ef4ab-73d7-4ec4-8d47-cd824959be62

-- Lean disproof by OpenAI Codex for Barry Zhou.
import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_1a.hex_0c.Def_Helfgott_LargeSieveArcs
import Definitions.hex_a9.hex_00.Def_Helfgott_LargeSieveFarc

open MeasureTheory Set Finset
open scoped BigOperators

namespace ArcCounter

open Helfgott

/-- A single nonzero coefficient makes the exponential sum identically one. -/
noncomputable def a (n : ℕ) : ℂ := if n = 0 then 1 else 0

lemma flat (α : AddCircle (1 : ℝ)) : expSum a α = 1 := by
  rw [expSum, tsum_eq_single 0]
  · simp [a]
  · intro n hn
    simp [a,hn]

lemma mods : Qset 1 = {1,2} := by
  rw [Qset, show ⌊2 * (1:ℝ)⌋₊ = 2 by norm_num, show Finset.Icc 1 (2:ℕ) = {1,2} by decide]
  norm_num [Finset.filter_insert, Finset.filter_singleton,
    show qt 1 = 2 by decide, show qt 2 = 2 by decide]

lemma width1 : wrad 2 1 1 1 = 1 := by
  norm_num [wrad, show qt 1 = 2 by decide]

lemma width2 : wrad 2 1 1 2 = 1 := by
  norm_num [wrad, show qt 2 = 2 by decide]

lemma res1 : Bset 1 = {0} := by decide

lemma res2 : Bset 2 = {1} := by decide

/-- Each radius is one, larger than the maximum circle distance of one half. -/
lemma whole (q b : ℕ) (hq : wrad 2 1 1 q = 1) : arc 2 1 1 q b = Set.univ := by
  apply Set.eq_univ_of_forall
  intro α
  have hdist (β : AddCircle (1 : ℝ)) : dist α β < 1 := by
    rw [dist_eq_norm]
    exact lt_of_le_of_lt (AddCircle.norm_le_half_period 1 one_ne_zero) (by norm_num)
  simp only [arc, Set.mem_ofPred_eq, hq]
  exact hdist _

lemma circle (q b : ℕ) (hq : wrad 2 1 1 q = 1) :
    (∫ α in arc 2 1 1 q b, ‖expSum a α‖ ^ 2) = 1 := by
  simp_rw [flat, norm_one, one_pow]
  rw [whole q b hq, setIntegral_const]
  norm_num [Measure.real]

lemma lhs :
    (∑ q ∈ Qset 1, ∑ b ∈ Bset q, ∫ α in arc 2 1 1 q b, ‖expSum a α‖ ^ 2) = 2 := by
  rw [mods, Finset.sum_insert (by decide), Finset.sum_singleton,
    res1,res2,Finset.sum_singleton,Finset.sum_singleton,
    circle 1 0 width1,circle 2 1 width2]
  norm_num

/-- On the real line both residues contribute throughout the open interval
(-1,1), with no identification modulo one. -/
lemma field_eq : Farc a 2 1 1 = (Set.Ioo (-1:ℝ) 1).indicator (fun _ => (2:ℝ)) := by
  funext β
  rw [Farc,mods,Finset.sum_insert (by decide),Finset.sum_singleton,res1,res2,width1,width2]
  simp only [Finset.sum_singleton,flat,norm_one,one_pow]
  by_cases h : |β| < 1
  · rw [Set.indicator_of_mem (show β ∈ Set.Ioo (-1:ℝ) 1 from abs_lt.mp h)]
    norm_num [h]
  · rw [Set.indicator_of_notMem (show β ∉ Set.Ioo (-1:ℝ) 1 from fun hb => h (abs_lt.mpr hb))]
    simp [h]

lemma rhs :
    (∫ β in Set.Ioo (-(2 * 1 / 1 : ℝ)) (2 * 1 / 1), Farc a 2 1 1 β) = 4 := by
  have hs : Set.Ioo (-1:ℝ) 1 ⊆ Set.Ioo (-(2 * 1 / 1 : ℝ)) (2 * 1 / 1) :=
    Set.Ioo_subset_Ioo (by norm_num) (by norm_num)
  rw [field_eq,setIntegral_indicator measurableSet_Ioo,Set.inter_eq_self_of_subset_right hs,
    setIntegral_const,Real.volume_real_Ioo]
  norm_num

end ArcCounter

open Helfgott

theorem solution : ¬ (∀ {δ₀ R x : ℝ} (_hx : 0 < x) (_hδ₀ : 0 < δ₀) (_hR : 0 < R)
    {a : ℕ → ℂ},
    (∑ q ∈ Qset R, ∑ b ∈ Bset q, ∫ α in arc δ₀ R x q b, ‖expSum a α‖ ^ 2)
      = ∫ β in Ioo (-(δ₀ * R / x)) (δ₀ * R / x), Farc a δ₀ R x β) := by
  intro h
  have he := h (δ₀ := 2) (R := 1) (x := 1) (a := ArcCounter.a)
    (by norm_num) (by norm_num) (by norm_num)
  rw [ArcCounter.lhs,ArcCounter.rhs] at he
  norm_num at he
