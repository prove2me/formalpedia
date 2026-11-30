-- Prove2me | solution 1 for TDudley.integrable_pairwise_sup_of_subGaussian
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:41:32.408417+00:00
-- url     : https://prove2.me/submissions/5541062d-b2f6-4030-bc79-27e8f26da912

import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Cases
import Definitions.hex_8f.hex_89.Def_SLT_TDudley
import Theorems.hex_d8.hex_3d.Thm_IsSubGaussian_integrable
import Theorems.hex_4f.hex_6e.Thm_integrable_ciSup_abs_of_fintype


set_option autoImplicit false
open scoped BigOperators
open scoped Real
open scoped Nat
open scoped Classical
open scoped Pointwise
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Metric Real Topology
variable {α : Type*} [PseudoMetricSpace α]
open TDudley
namespace TDudley
theorem _root_.solution
  {α : Type*} [PseudoMetricSpace α]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {T : Set α} {X : Ω → α → ℝ}
  (h_sg : ∀ x ∈ T, ∀ y ∈ T, IsSubGaussian (fun ω => X ω x - X ω y) (dist x y ^ 2) P)
  {V : Set α} (hV_fin : V.Finite) (hV_subset : V ⊆ T) (hV_nonempty : V.Nonempty) :
  Integrable (fun ω => ⨆ u ∈ V, ⨆ v ∈ V, |X ω u - X ω v|) P := by
    cases' hV_fin.exists_finset_coe with F hF
    have hF_nonempty : F.Nonempty := by
      obtain ⟨v, hv⟩ := hV_nonempty
      exact ⟨v, by simpa [← hF] using hv⟩
    set Y : F × F → Ω → ℝ := fun p ω => X ω p.1 - X ω p.2
    have hY_int : ∀ p : F × F, Integrable (Y p) P := by
      intro p
      exact (h_sg p.1.val (hV_subset (hF.subset p.1.prop))
        p.2.val (hV_subset (hF.subset p.2.prop))).integrable
    haveI : Nonempty (F × F) :=
      ⟨(⟨hF_nonempty.choose, hF_nonempty.choose_spec⟩,
        ⟨hF_nonempty.choose, hF_nonempty.choose_spec⟩)⟩
    have h_int := integrable_ciSup_abs_of_fintype (Y := Y) hY_int
    convert h_int using 1
    rw [← hF]
    congr 1 with ω
    have h_outer_bdd : BddAbove
        (Set.range fun u : (↑F : Set α) =>
          ⨆ v ∈ (↑F : Set α), |X ω u - X ω v|) := by
      exact Finite.bddAbove_range _
    have h_outer_bot : sSup (∅ : Set ℝ) ≤
        (⨆ u : (↑F : Set α), ⨆ v ∈ (↑F : Set α), |X ω u - X ω v|) := by
      simp
      exact Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ =>
        Real.iSup_nonneg fun _ => abs_nonneg _
    rw [← ciSup_subtype_fun h_outer_bdd h_outer_bot]
    rw [ciSup_prod (f := fun p : F × F => |X ω p.1 - X ω p.2|)
      (by exact Finite.bddAbove_range _)]
    congr 1 with u
    have h_inner_bdd : BddAbove
        (Set.range fun v : (↑F : Set α) => |X ω u - X ω v|) := by
      exact Finite.bddAbove_range _
    have h_inner_bot : sSup (∅ : Set ℝ) ≤
        (⨆ v : (↑F : Set α), |X ω u - X ω v|) := by
      refine le_trans ?_ (le_ciSup h_inner_bdd ⟨hF_nonempty.choose, hF_nonempty.choose_spec⟩)
      simp
    rw [← ciSup_subtype_fun h_inner_bdd h_inner_bot]
    simp
end TDudley
