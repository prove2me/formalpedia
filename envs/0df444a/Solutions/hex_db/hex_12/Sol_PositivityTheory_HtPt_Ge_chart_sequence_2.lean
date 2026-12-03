-- Prove2me | solution 2 for PositivityTheory.HtPt.Ge.chart_sequence
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T08:10:23.914187+00:00
-- url     : https://prove2.me/submissions/44893690-89df-4f10-8fd5-f3a9404f289f

import Mathlib
import Definitions.hex_17.hex_75.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_HodgeTateNormComparison
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_b4.hex_c0.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GdChartFin
import Definitions.hex_ed.hex_ec.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GcChart
import Definitions.hex_79.hex_64.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RedOmHTBc
import Definitions.hex_ac.hex_79.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_DualUnique
import Definitions.hex_17.hex_d6.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GaSurj
import Definitions.hex_0a.hex_76.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GdSplit
import Definitions.hex_9b.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankDualAndRangeDualMapBaseChange
import Definitions.hex_f5.hex_fc.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FinrankDualEqOfProjective
import Theorems.hex_9a.hex_d1.Thm_PositivityTheory_HtPt_Ge_finrank_dual_eq_of_projective
import Theorems.hex_14.hex_bd.Thm_PositivityTheory_HtPt_Ge_ringOfIntegers_mem_range
import Theorems.hex_78.hex_ed.Thm_PositivityTheory_HtPt_Ga_dual_map
import Theorems.hex_af.hex_de.Thm_PositivityTheory_HtPt_Ga_q_mem
import Theorems.hex_50.hex_37.Thm_PositivityTheory_HtPt_Ga_q_surj
import Theorems.hex_79.hex_20.Thm_PositivityTheory_HtPt_Gb_chart_rank
import Theorems.hex_0d.hex_d3.Thm_PositivityTheory_HtPt_Gc_chart_ii
import Theorems.hex_9b.hex_e4.Thm_PositivityTheory_HtPt_Gd_chart_comp_zero
import Theorems.hex_9a.hex_49.Thm_PositivityTheory_HtPt_Gd_omHT_fg
import Theorems.hex_b3.hex_6c.Thm_PositivityTheory_HtPt_Gd_split_exact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField GlobalTheory.CompanionTheory.Ar.HT TensorProduct
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ge
namespace PositivityTheory.HtPt.Ge
theorem _root_.solution : ChartSequence := by
  intro A K _ _ _ _ _ _ _ _ E _ _ c hc p R N _ Ω _ _ _ _ D κ m hκ htest hproj'
  have hκR : κ ∣ (p : A) ^ R := dvd_trans (dvd_mul_right κ _) hκ
  have h1 := PositivityTheory.HtPt.Gc.chart_ii A K E c hc p R N Ω D κ hκR hproj' htest
  refine ⟨h1, ?_⟩
  intro σ d d' hd hd' hP1 hP2
  have hinj : Function.Injective (algebraMap A K) := IsFractionRing.injective A K
  have hint : ∀ (σ : E →+* K) (a : 𝓞 E), σ (a : E) ∈ (algebraMap A K).range :=
    fun σ a => ringOfIntegers_mem_range A K σ a
  obtain ⟨⟨i, hi⟩, -, hr⟩ :=
    PositivityTheory.HtPt.Ga.dual_map A K hinj E c hc p R N Ω D κ σ d m hint hd hκ h1.2 hP2
  obtain ⟨-, -, hsurj⟩ := PositivityTheory.HtPt.Ga.q_surj A K hinj E c hc p R N Ω D κ σ m (hint σ) hκ h1.2
  have hcz := PositivityTheory.HtPt.Gd.chart_comp_zero A K E c hc p R N Ω D κ σ d d' m i hκ hd hd' h1.2
    hP1 hP2 htest hi
  refine ⟨i, hi, hr i hi, ?_, hsurj⟩
  intro x
  constructor
  · rintro ⟨y, hy, hxy⟩
    by_cases hu : IsUnit (p : A)
    · obtain ⟨u, hu⟩ := hu
      refine ⟨0, (↑u⁻¹ : A) ^ m • x, ?_⟩
      rw [map_zero, zero_add, smul_smul, ← mul_pow, ← hu, Units.mul_inv, one_pow, one_smul]
    · haveI : Module.Finite A (D.omHT σ) := Module.Finite.iff_fg.mpr (PositivityTheory.HtPt.Gd.omHT_fg D σ)
      haveI : Module.Finite A (D.omHT (σ.comp c.toRingHom)) :=
        Module.Finite.iff_fg.mpr (PositivityTheory.HtPt.Gd.omHT_fg D _)
      let q' : (Fin N → A) →ₗ[A] D.omHT σ :=
        (qLin D σ).codRestrict (D.omHT σ) (PositivityTheory.HtPt.Ga.q_mem D σ)
      have hrank : finrank A (Module.Dual A (D.omHT (σ.comp c.toRingHom))) +
          finrank A (D.omHT σ) = N := by
        rw [finrank_dual_eq_of_projective A K (D.omHT (σ.comp c.toRingHom)), add_comm]
        exact PositivityTheory.HtPt.Gb.chart_rank A K E c hc p R N Ω D κ σ d d' hu hκR hd hd' hP1 hP2 htest
      obtain ⟨rr, hrr⟩ := hr i hi
      obtain ⟨w, x', hx⟩ := PositivityTheory.HtPt.Gd.split_exact A
        (Module.Dual A (D.omHT (σ.comp c.toRingHom))) (D.omHT σ) N ((p : A) ^ m) i rr q' hrank hrr
        (fun z => by
          obtain ⟨x0, y', hy', h⟩ := hsurj z.1 z.2
          exact ⟨x0, ⟨y', hy'⟩, Subtype.ext h⟩)
        (fun w => by
          obtain ⟨y0, hy0, h0⟩ := hcz w
          exact ⟨⟨y0, hy0⟩, Subtype.ext h0⟩)
        x ⟨⟨y, hy⟩, Subtype.ext hxy⟩
      exact ⟨w, x', hx⟩
  · rintro ⟨w, x', rfl⟩
    obtain ⟨y0, hy0, h0⟩ := hcz w
    refine ⟨y0 + D.q σ x', (D.omHT σ).add_mem hy0 (PositivityTheory.HtPt.Ga.q_mem D σ x'), ?_⟩
    have hq : ∀ z, D.q σ z = qLin D σ z := fun _ => rfl
    rw [hq, map_add, map_smul, ← hq, ← hq, h0, smul_add]
    all_goals rfl
end PositivityTheory.HtPt.Ge
