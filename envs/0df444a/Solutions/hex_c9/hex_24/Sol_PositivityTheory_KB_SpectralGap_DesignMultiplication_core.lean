-- Prove2me | solution 1 for PositivityTheory.KB.SpectralGap.DesignMultiplication.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:04:20.610265+00:00
-- url     : https://prove2.me/submissions/3cb08841-56ad-45b0-a6bb-cdf55658d439

import Mathlib
import Definitions.hex_30.hex_2c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_AEConst
import Definitions.hex_5d.hex_aa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_PDesign
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open scoped BigOperators
namespace PositivityTheory.KB.SpectralGap.DesignMultiplication
open Finset
private theorem core_lemma {G : Type*} [Group G] [Fintype G] (E : Subgroup G) (f : G → ℝ)
    (hf : ∀ e ∈ E, ∀ k, f (e * k) = f k) (x e e' : G) (he : e ∈ E) (he' : e' ∈ E) :
    ∑ k, f (e * x * e' * k) * f k = ∑ k, f (x * k) * f k := by
  have h1 : ∀ k, f (e * x * e' * k) = f (x * (e' * k)) := by
    intro k
    rw [show e * x * e' * k = e * (x * (e' * k)) by group]
    exact hf e he _
  simp_rw [h1]
  calc ∑ k, f (x * (e' * k)) * f k = ∑ k, f (x * (e' * k)) * f (e' * k) :=
        Finset.sum_congr rfl fun k _ => by rw [hf e' he' k]
    _ = ∑ m, f (x * m) * f m :=
        Fintype.sum_equiv (Equiv.mulLeft e') _ _ (fun k => rfl)
end PositivityTheory.KB.SpectralGap.DesignMultiplication
namespace PositivityTheory.KB.SpectralGap
end PositivityTheory.KB.SpectralGap
end
end

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SpectralGap PositivityTheory.KB.SpectralGap.DesignMultiplication
open Finset
namespace PositivityTheory.KB.SpectralGap.DesignMultiplication
theorem _root_.solution {G : Type*} [Group G] [Fintype G] (E E' : Subgroup G)
    (htt : ∀ g, g ∉ E → ∀ g', g' ∉ E → ∃ e ∈ E, ∃ e' ∈ E, g' = e * g * e')
    (f g : G → ℝ) (hf : ∀ e ∈ E, ∀ k, f (e * k) = f k) (hg : ∀ e ∈ E', ∀ k, g (e * k) = g k)
    (h0 : ∑ k, f k = 0) :
    (∑ k, f k * g k) ^ 2 * ((E.subgroupOf E').index : ℝ) ≤ (∑ k, f k ^ 2) * ∑ k, g k ^ 2 := by
  classical
  set c : G → ℝ := fun x => ∑ k, f (x * k) * f k with hc
  have cE : ∀ x ∈ E, c x = ∑ k, f k ^ 2 := by
    intro x hx
    simp only [hc]
    exact Finset.sum_congr rfl fun k _ => by rw [hf x hx k, sq]
  have csum : ∑ x, c x = 0 := by
    simp only [hc]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [← Finset.sum_mul]
    have : ∑ x, f (x * k) = ∑ x, f x := Fintype.sum_equiv (Equiv.mulRight k) _ _ (fun _ => rfl)
    rw [this, h0, zero_mul]
  have cinv : ∀ x e e', e ∈ E → e' ∈ E → c (e * x * e') = c x := fun x e e' he he' =>
    core_lemma E f hf x e e' he he'
  have cneg : ∀ x, x ∉ E → c x ≤ 0 := by
    intro x hx
    have split := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun y => y ∈ E) c)
    rw [csum] at split
    have hpos : 0 ≤ ∑ y ∈ Finset.univ.filter (fun y => y ∈ E), c y :=
      Finset.sum_nonneg fun y hy => by
        rw [cE y (Finset.mem_filter.1 hy).2]
        exact Finset.sum_nonneg fun k _ => sq_nonneg _
    have hconst : ∀ y ∈ Finset.univ.filter (fun y => y ∉ E), c y = c x := by
      intro y hy
      obtain ⟨e, he, e', he', rfl⟩ := htt x hx y (Finset.mem_filter.1 hy).2
      exact cinv x e e' he he'
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul] at split
    have hcard : (0:ℝ) < ((Finset.univ.filter (fun y => y ∉ E)).card : ℝ) := by
      exact_mod_cast Finset.card_pos.2 ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩⟩
    nlinarith
  have key1 : ∀ a : E', ∑ k, f (a * k) * g k = ∑ k, f k * g k := by
    intro a
    refine Fintype.sum_equiv (Equiv.mulLeft (a : G)) _ _ (fun k => ?_)
    show f ((a : G) * k) * g k = f ((a : G) * k) * g ((a : G) * k)
    rw [hg _ a.2 k]
  set n' : ℝ := (Fintype.card E' : ℝ) with hn'
  set F : G → ℝ := fun k => ∑ a : E', f (a * k) with hF
  have hFg : n' * ∑ k, f k * g k = ∑ k, F k * g k := by
    simp only [hF, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [key1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hn']
  have hpair : ∀ a b : E', ∑ k, f (a * k) * f (b * k) = c ((a : G) * (b : G)⁻¹) := by
    intro a b
    refine Fintype.sum_equiv (Equiv.mulLeft (b : G)) _ _ (fun k => ?_)
    show f ((a : G) * k) * f ((b : G) * k) = f ((a : G) * (b : G)⁻¹ * ((b : G) * k)) * f ((b : G) * k)
    rw [show (a : G) * (b : G)⁻¹ * ((b : G) * k) = (a : G) * k by group]
  have hF2 : ∑ k, F k ^ 2 = n' * ∑ a : E', c a := by
    calc ∑ k, F k ^ 2 = ∑ a : E', ∑ b : E', ∑ k, f (a * k) * f (b * k) := by
          simp only [hF, sq, Finset.sum_mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ a : E', ∑ b : E', c ((a : G) * (b : G)⁻¹) := by simp only [hpair]
      _ = ∑ b : E', ∑ a : E', c ((a : G) * (b : G)⁻¹) := Finset.sum_comm
      _ = ∑ b : E', ∑ a : E', c a := by
          refine Finset.sum_congr rfl fun b _ => ?_
          exact Fintype.sum_equiv (Equiv.mulRight b⁻¹) _ _ (fun a => rfl)
      _ = n' * ∑ a : E', c a := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hn']
  set m : ℝ := ((Finset.univ.filter (fun a : E' => (a : G) ∈ E)).card : ℝ) with hm
  have hcE' : ∑ a : E', c a ≤ m * ∑ k, f k ^ 2 := by
    calc ∑ a : E', c a ≤ ∑ a : E', (if (a : G) ∈ E then ∑ k, f k ^ 2 else 0) :=
          Finset.sum_le_sum fun a _ => by
            split_ifs with h
            · exact (cE _ h).le
            · exact cneg _ h
      _ = m * ∑ k, f k ^ 2 := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hidx : ((E.subgroupOf E').index : ℝ) * m = n' := by
    have h1 := Subgroup.card_mul_index (E.subgroupOf E')
    have h2 : Nat.card (E.subgroupOf E') = (Finset.univ.filter (fun a : E' => (a : G) ∈ E)).card := by
      rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]
      exact Fintype.card_congr (Equiv.subtypeEquivRight (fun x => Subgroup.mem_subgroupOf))
    rw [h2, Nat.card_eq_fintype_card] at h1
    rw [hm, hn', ← h1]
    push_cast
    ring
  have hn0 : 0 < n' := by
    rw [hn']
    exact_mod_cast Fintype.card_pos
  have hm0 : 0 < m := by
    rw [hm]
    have h1 : (1 : E') ∈ Finset.univ.filter (fun a : E' => (a : G) ∈ E) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, E.one_mem⟩
    exact_mod_cast Finset.card_pos.2 ⟨1, h1⟩
  have CS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ F g
  rw [← hFg, hF2] at CS
  have hB : 0 ≤ ∑ k, g k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  have h3 : n' * (n' * (∑ k, f k * g k) ^ 2) ≤ n' * (m * (∑ k, f k ^ 2) * ∑ k, g k ^ 2) := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcE' hn0.le) hB
    nlinarith
  have h4 := le_of_mul_le_mul_left h3 hn0
  rw [← hidx] at h4
  have h5 : m * ((∑ k, f k * g k) ^ 2 * ((E.subgroupOf E').index : ℝ)) ≤ m * ((∑ k, f k ^ 2) * ∑ k, g k ^ 2) := by
    nlinarith
  exact le_of_mul_le_mul_left h5 hm0
end PositivityTheory.KB.SpectralGap.DesignMultiplication
