-- Prove2me | solution 1 for FeinbergLiang.ACOE.inventory_relvalue_subseq
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:17:04.338911+00:00
-- url     : https://prove2.me/submissions/ae5b142b-9c20-4cd0-b054-d6eb92876c05

import Mathlib
import Definitions.hex_19.hex_c7.Def_FeinbergLiang_ACOE_MDP
import Definitions.hex_4c.hex_59.Def_FeinbergLiang_ACOE_Inventory
import Theorems.hex_d9.hex_10.Thm_FeinbergLiang_ACOE_arzela_ascoli_seq_real
import Theorems.hex_cc.hex_28.Thm_FeinbergLiang_ACOE_uRel_equicontinuous
import Theorems.hex_ec.hex_5a.Thm_FeinbergLiang_ACOE_inventory_uniform_bounds
import Theorems.hex_4c.hex_6f.Thm_FeinbergLiang_ACOE_inventory_discounted_structure
import Theorems.hex_af.hex_58.Thm_FeinbergLiang_ACOE_liminf_eq_liminf_nhds_of_equicontinuous
open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped ENNReal NNReal

namespace FLA_AA

open FeinbergLiang.ACOE

theorem KConvex_sub_const (K c : ℝ) (f : ℝ → ℝ) (hf : KConvex K f) :
    KConvex K (fun x => f x - c) := by
  intro x y hxy l hl0 hl1
  have := hf x y hxy l hl0 hl1
  simp only
  nlinarith

theorem KConvex_of_tendsto (K : ℝ) (F : ℕ → ℝ → ℝ) (g : ℝ → ℝ) (hF : ∀ k, KConvex K (F k))
    (hg : ∀ x, Tendsto (fun k => F k x) atTop (𝓝 (g x))) : KConvex K g := by
  intro x y hxy l hl0 hl1
  have h1 := hg ((1 - l) * x + l * y)
  have h2 : Tendsto (fun k => (1 - l) * F k x + l * F k y + l * K) atTop
      (𝓝 ((1 - l) * g x + l * g y + l * K)) :=
    (((hg x).const_mul _).add ((hg y).const_mul _)).add tendsto_const_nhds
  exact le_of_tendsto_of_tendsto' h1 h2 (fun k => hF k x y hxy l hl0 hl1)

end FLA_AA

open FeinbergLiang.ACOE FLA_AA in
theorem solution (D : InventoryData) (α : ℕ → ℝ) (hα : IsDiscountSeq α)
    (hα0 : alphaStar D < (α 0 : EReal)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ ℓ : ℝ≥0∞, ℓ ≠ ⊤ ∧
      Tendsto (fun k => ENNReal.ofReal (1 - α (ψ k)) * mDisc (inventoryMDP D) (α (ψ k)))
        atTop (𝓝 ℓ) ∧
      (∀ x, uTilde (inventoryMDP D) (α ∘ ψ) x ≠ ⊤) ∧
      (∀ x, Tendsto (fun k => uRel (inventoryMDP D) (α (ψ k)) x) atTop
        (𝓝 (uTilde (inventoryMDP D) (α ∘ ψ) x))) ∧
      (∀ C : Set ℝ, IsCompact C →
        TendstoUniformlyOn (fun k x => (uRel (inventoryMDP D) (α (ψ k)) x).toReal)
          (fun x => (uTilde (inventoryMDP D) (α ∘ ψ) x).toReal) atTop C) ∧
      Continuous (fun x => (uTilde (inventoryMDP D) (α ∘ ψ) x).toReal) ∧
      KConvex D.K (fun x => (uTilde (inventoryMDP D) (α ∘ ψ) x).toReal) := by
  set M := inventoryMDP D
  obtain ⟨hfin, hequi⟩ := uRel_equicontinuous D α hα hα0
  obtain ⟨b, U, Ub, hb0, hUm, hUbm, hUf, hUbf, hUbi, hUUb, hUu, hm, -⟩ :=
    inventory_uniform_bounds D (α 0) (hα.1 0) hα0
  have hαI : ∀ n, α n ∈ Set.Ico (α 0) 1 := fun n => ⟨hα.2.1 (Nat.zero_le n), (hα.1 n).2⟩
  set f : ℕ → ℝ → ℝ := fun n x => (uRel M (α n) x).toReal with hfdef
  have hfU : ∀ n x, f n x ≤ (U x).toReal := fun n x =>
    ENNReal.toReal_mono (hUf x) (hUu (α n) (hαI n) x)
  have hf0 : ∀ n x, 0 ≤ f n x := fun n x => ENNReal.toReal_nonneg
  have hbdd : ∀ x, BddAbove (Set.range fun n => |f n x|) := fun x =>
    ⟨(U x).toReal, by rintro _ ⟨n, rfl⟩; show |f n x| ≤ _; rw [abs_of_nonneg (hf0 n x)]; exact hfU n x⟩
  obtain ⟨ψ1, hψ1, g, hgc, hgu⟩ := arzela_ascoli_seq_real f hequi hbdd
  -- scalar subsequence
  set a : ℕ → ℝ≥0∞ := fun k => ENNReal.ofReal (1 - α (ψ1 k)) * mDisc M (α (ψ1 k))
  have ha : ∀ k, a k ∈ Set.Icc (0 : ℝ≥0∞) (ENNReal.ofReal b) := fun k =>
    ⟨bot_le, hm _ (hα.1 _)⟩
  obtain ⟨ℓ, hℓ, ψ2, hψ2, hℓt⟩ := (isCompact_Icc).tendsto_subseq ha
  refine ⟨ψ1 ∘ ψ2, hψ1.comp hψ2, ℓ, ne_top_of_le_ne_top ENNReal.ofReal_ne_top hℓ.2, hℓt, ?_⟩
  set ψ := ψ1 ∘ ψ2
  have hgu' : ∀ C : Set ℝ, IsCompact C → TendstoUniformlyOn (fun k => f (ψ k)) g atTop C :=
    fun C hC => (hgu C hC).seq_tendstoUniformlyOn ψ2 hψ2.tendsto_atTop
  have hgpt : ∀ x, Tendsto (fun k => f (ψ k) x) atTop (𝓝 (g x)) := fun x =>
    (hgu' {x} isCompact_singleton).tendsto_at rfl
  have hg0 : ∀ x, 0 ≤ g x := fun x => ge_of_tendsto' (hgpt x) (fun k => hf0 _ x)
  -- identify uTilde
  have hofr : ∀ n x, ENNReal.ofReal (f n x) = uRel M (α n) x := fun n x =>
    ENNReal.ofReal_toReal (hfin n x)
  have huT : ∀ x, uTilde M (α ∘ ψ) x = ENNReal.ofReal (g x) := by
    intro x
    have hL := liminf_eq_liminf_nhds_of_equicontinuous (fun k y => f (ψ k) y)
      (fun k y => hf0 _ y) (fun y => (hequi y).comp ψ)
      (fun y => ⟨(U y).toReal, by rintro _ ⟨n, rfl⟩; exact hfU _ y⟩) x
    have h1 : liminf (fun k => ENNReal.ofReal (f (ψ k) x)) atTop = ENNReal.ofReal (g x) :=
      ((ENNReal.continuous_ofReal.tendsto _).comp (hgpt x)).liminf_eq
    unfold uTilde
    rw [← h1, hL]
    simp only [hofr, Function.comp]
  refine ⟨fun x => by rw [huT]; exact ENNReal.ofReal_ne_top, fun x => ?_, fun C hC => ?_, ?_, ?_⟩
  · rw [huT]
    have := (ENNReal.continuous_ofReal.tendsto _).comp (hgpt x)
    refine this.congr (fun k => ?_)
    simp only [Function.comp, hofr]
  · have hgt : (fun x => (uTilde M (α ∘ ψ) x).toReal) = g := by
      funext x; rw [huT, ENNReal.toReal_ofReal (hg0 x)]
    rw [hgt]; exact hgu' C hC
  · have hgt : (fun x => (uTilde M (α ∘ ψ) x).toReal) = g := by
      funext x; rw [huT, ENNReal.toReal_ofReal (hg0 x)]
    rw [hgt]; exact hgc
  · have hgt : (fun x => (uTilde M (α ∘ ψ) x).toReal) = g := by
      funext x; rw [huT, ENNReal.toReal_ofReal (hg0 x)]
    rw [hgt]
    refine KConvex_of_tendsto D.K (fun k => f (ψ k)) g (fun k => ?_) hgpt
    obtain ⟨hvf, -, hvK, -, -⟩ := inventory_discounted_structure D (α (ψ k)) (hα.1 _)
      (lt_of_lt_of_le hα0 (EReal.coe_le_coe_iff.mpr (hα.2.1 (Nat.zero_le _))))
    have hmle : ∀ x, mDisc M (α (ψ k)) ≤ vOpt M (α (ψ k)) x := fun x => iInf_le _ x
    have hmf : mDisc M (α (ψ k)) ≠ ⊤ := ne_top_of_le_ne_top (hvf 0) (hmle 0)
    have heq : f (ψ k) = fun x => (vOpt M (α (ψ k)) x).toReal - (mDisc M (α (ψ k))).toReal := by
      funext x
      simp only [hfdef, uRel]
      exact ENNReal.toReal_sub_of_le (hmle x) (hvf x)
    rw [heq]
    exact KConvex_sub_const _ _ _ hvK
