-- Prove2me | solution 1 for GlobalTheory.UpTie.indicator_mem_SS_and_domSpan
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:15:10.665573+00:00
-- url     : https://prove2.me/submissions/c0f6ff0e-fc23-4552-9182-819424014edd

import Mathlib
import Definitions.hex_5e.hex_40.Def_Development_AbelianVarietyTheory_Definitions_UpperBounds_CountAt
import Definitions.hex_bd.hex_c0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LocalUnfoldBStatementHolds
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_e6.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_SiegelSpaceAlgebraHolds
import Definitions.hex_90.hex_72.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_BddSecCuspCongr
import Definitions.hex_fc.hex_06.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FourierJacobiCoeffLinearBoundedSections
import Definitions.hex_f0.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_IndicatorMemSSAndDomSpan
import Theorems.hex_b2.hex_27.Thm_GlobalTheory_DomCongr_bddSec_cusp_congr
import Theorems.hex_8d.hex_c6.Thm_GlobalTheory_UpTie_mem_domSpan_iff_of_closed
import Theorems.hex_98.hex_f4.Thm_GlobalTheory_fj_eq_sum_of_eqOn_dom
import Theorems.hex_4a.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_FD_siegelSpaceAlgebra_holds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology GlobalTheory.Shares GlobalTheory.UpTie
open scoped ContDiff ENNReal Matrix
open GlobalTheory GlobalTheory.UpTie
theorem solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (la : Wt X.Ψ r) (c : ℝ), (∀ f ∈ X.SS la, X.dom.indicator f ∈ X.SS la) ∧ (∀ f ∈ X.SSgt la c, X.dom.indicator f ∈ X.SSgt la c) ∧ (∀ g, g ∈ domSpan X (X.SS la) ↔ g ∈ X.SS la ∧ ∀ x ∉ X.dom, g x = 0) ∧ (∀ g, g ∈ domSpan X (X.SSgt la c) ↔ g ∈ X.SSgt la c ∧ ∀ x ∉ X.dom, g x = 0) := by
  intro E _ _ _ r X la c
  have h1 : ∀ f ∈ X.SS la, X.dom.indicator f ∈ X.SS la := fun f hf =>
    (GlobalTheory.DomCongr.bddSec_cusp_congr E r X la f _ (fun x hx => (Set.indicator_of_mem hx _).symm)).2 hf
  have h2 : ∀ f ∈ X.SSgt la c, X.dom.indicator f ∈ X.SSgt la c := by
    intro f hf
    refine ⟨h1 f hf.1, fun ξ hξ ν hν x hx => ?_⟩
    have e := GlobalTheory.fj_eq_sum_of_eqOn_dom E r X la 1 (fun _ => 1) (fun _ => f) (X.dom.indicator f)
      (fun _ => hf.1.1) (fun y hy => by simp [Set.indicator_of_mem hy]) ξ hξ ν x hx
    rw [e]
    simp [hf.2 ξ hξ ν hν x hx]
  obtain ⟨⟨a0, a1, a2⟩, -, ⟨b0, b1, b2⟩, -⟩ := siegelSpaceAlgebra_holds (E := E) r X la la c
  exact ⟨h1, h2, mem_domSpan_iff_of_closed X _ a0 a1 a2 h1, mem_domSpan_iff_of_closed X _ b0 b1 b2 h2⟩
