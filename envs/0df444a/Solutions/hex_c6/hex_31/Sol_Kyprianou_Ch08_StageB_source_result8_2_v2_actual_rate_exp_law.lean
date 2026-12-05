-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.source_result8_2_v2_actual_rate_exp_law
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T11:16:01.029073+00:00
-- url     : https://prove2.me/submissions/3fe8350e-0dff-4a98-a025-dcb4a81c22e4

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_3e.hex_de.Thm_Kyprianou_Ch08_StageB_source_result8_2_v2_actual_height_law
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter Topology OrderDual
open scoped ENNReal

private theorem heightTailRadon (n : Measure ℝ) (fin : ∀ x : ℝ, 0 < x → n (Ici x) < ⊤) :
    let F : ℝ → ℝ := fun x => (n (Ioi x)).toReal
    (∀ h : ℝ, 0 < h → 0 ≤ F h) ∧
    AntitoneOn F (Ioi 0) ∧
    (∀ h : ℝ, 0 < h → ContinuousWithinAt F (Ici h) h) ∧
    Tendsto F atTop (𝓝 0) ∧
    (∀ h : ℝ, 0 < h → Function.leftLim F h = (n (Ici h)).toReal) := by
  let F : ℝ → ℝ := fun x => (n (Ioi x)).toReal
  have fno (x : ℝ) (hx : 0 < x) : n (Ioi x) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono Ioi_subset_Ici_self) (fin x hx)).ne
  change (∀ h : ℝ, 0 < h → 0 ≤ F h) ∧ AntitoneOn F (Ioi 0) ∧
    (∀ h : ℝ, 0 < h → ContinuousWithinAt F (Ici h) h) ∧ Tendsto F atTop (𝓝 0) ∧
    (∀ h : ℝ, 0 < h → Function.leftLim F h = (n (Ici h)).toReal)
  refine ⟨fun _ _ => ENNReal.toReal_nonneg, ?_, ?_, ?_, ?_⟩
  · intro x hx y _ hxy
    exact ENNReal.toReal_mono (fno x hx) (measure_mono (fun _ hy => hxy.trans_lt hy))
  · intro h hh
    apply continuousWithinAt_Ioi_iff_Ici.mp
    change Tendsto F (𝓝[>] h) (𝓝 (F h))
    have hr : Tendsto (fun x : ℝ => n (Ioi x)) (𝓝[>] h) (𝓝 (n (Ioi h))) := by
      rw [← map_coe_Ioi_atBot h, tendsto_map'_iff]
      let s : Ioi h → Set ℝ := fun r => Ioi (r : ℝ)
      have hU : (⋃ r, s r) = Ioi h := by
        ext x
        simp only [s, mem_iUnion, mem_Ioi, Subtype.exists]
        constructor
        · rintro ⟨r, hr, hxr⟩
          exact lt_trans hr hxr
        · intro hx
          obtain ⟨r, h1, h2⟩ := exists_between hx
          exact ⟨r, h1, h2⟩
      haveI : IsCountablyGenerated (atBot : Filter (Ioi h)) := by
        rw [← comap_coe_Ioi_nhdsGT h (Order.IsPredPrelimit.of_dense h)]
        infer_instance
      have ht := tendsto_measure_iUnion_atBot (μ := n) (s := s)
        (fun ⦃i j⦄ hij x hx => show (i : ℝ) < x from (show (i : ℝ) ≤ (j : ℝ) from hij).trans_lt hx)
      simpa [hU, s, Function.comp_def] using ht
    exact (ENNReal.tendsto_toReal (fno h hh)).comp hr
  · have hI : (⋂ x : ℝ, Ioi x) = ∅ := by
      ext x
      simp only [mem_iInter, mem_Ioi, mem_empty_iff_false]
      exact ⟨fun h => lt_irrefl x (h x), False.elim⟩
    have ht := tendsto_measure_iInter_atTop (μ := n) (s := fun x : ℝ => Ioi x)
      (fun _ => measurableSet_Ioi.nullMeasurableSet)
      (fun _ _ hxy _ hy => hxy.trans_lt hy) ⟨1, fno 1 zero_lt_one⟩
    rw [hI, measure_empty] at ht
    simpa [F, Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  · intro h hh
    let m := n.restrict (Ici (h / 2))
    let s : ℝᵒᵈ → Set ℝ := fun z => Ioi (ofDual z)
    have hI : (⋂ r > (toDual h : ℝᵒᵈ), s r) = Ici h := by
      ext x
      simp only [s, mem_iInter, mem_Ioi, mem_Ici]
      constructor
      · intro hx
        by_contra hn
        obtain ⟨r, h1, h2⟩ := exists_between (lt_of_not_ge hn)
        exact (not_lt_of_ge h1.le) (hx (toDual r) h2)
      · intro hx r hr
        exact lt_of_lt_of_le hr hx
    have hres (x : ℝ) (hx : h / 2 ≤ x) : m (Ioi x) = n (Ioi x) := by
      rw [show m = n.restrict (Ici (h / 2)) by rfl, Measure.restrict_apply measurableSet_Ioi]
      have hi : Ioi x ⊆ Ici (h / 2) := fun _ hy => hx.trans (le_of_lt hy)
      rw [inter_eq_left.mpr hi]
    have hres' : m (Ici h) = n (Ici h) := by
      rw [show m = n.restrict (Ici (h / 2)) by rfl, Measure.restrict_apply measurableSet_Ici,
        inter_eq_left.mpr (Ici_subset_Ici.mpr (by linarith))]
    have ht := tendsto_measure_biInter_gt (μ := m) (a := (toDual h : ℝᵒᵈ)) (s := s)
      (fun _ _ => measurableSet_Ioi.nullMeasurableSet)
      (fun i j _ hij y hy => lt_of_le_of_lt (show ofDual j ≤ ofDual i from hij) hy)
      ⟨toDual (3 * h / 4), show 3 * h / 4 < h by linarith, by
        change m (Ioi (3 * h / 4)) ≠ ⊤
        exact (hres _ (by linarith)).trans_ne (fno _ (by linarith))⟩
    rw [hI, hres'] at ht
    have hl : Tendsto (fun x : ℝ => n (Ioi x)) (𝓝[<] h) (𝓝 (n (Ici h))) :=
      ht.congr' (((eventually_ge_nhds (show h / 2 < h by linarith)).filter_mono
        nhdsWithin_le_nhds).mono (fun x hx => hres x hx))
    exact leftLim_eq_of_tendsto
      ((ENNReal.tendsto_toReal (fin h hh).ne).comp hl)

open Kyprianou.Ch08 Kyprianou.Ch08.StageB
set_option autoImplicit false

theorem solution
    {Ω : Type} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P)
    (ψ : ℝ → ℝ) (W : ℝ → ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (hW : HasSourceScaleFamily ψ W)
    (q : ℝ) (hq : 0 ≤ q) :
    ∃ F : ℝ → ℝ,
      (∀ h : ℝ, 0 < h → 0 ≤ F h) ∧
      AntitoneOn F (Set.Ioi (0 : ℝ)) ∧
      (∀ h : ℝ, 0 < h → ContinuousWithinAt F (Set.Ici h) h) ∧
      Tendsto F atTop (nhds (0 : ℝ)) ∧
      (∀ a h : ℝ, 0 < a → 0 < h →
        (∫ ω in {ω | NoDrawdownBeforeUpcrossing D.X a h ω},
          Real.exp (Phi ψ q * a) * discountedAt q (tauPlus D.X a ω) ∂P)
          = Real.exp (-a * Function.leftLim F h)) := by
  obtain ⟨n, hn⟩ := source_result8_2_v2_actual_height_law P D ψ W hψ hW q hq
  have hfin (h : ℝ) (hh : 0 < h) : n (Ici h) < ⊤ :=
    (hn.2 1 h zero_lt_one hh).1
  obtain ⟨h0, hm, hc, hz, hl⟩ := heightTailRadon n hfin
  refine ⟨fun h => (n (Ioi h)).toReal, h0, hm, hc, hz, ?_⟩
  intro a h ha hh
  rw [hl h hh]
  exact (hn.2 a h ha hh).2
