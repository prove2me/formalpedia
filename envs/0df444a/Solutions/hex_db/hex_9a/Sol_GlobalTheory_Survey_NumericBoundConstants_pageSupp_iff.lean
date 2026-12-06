-- Prove2me | solution 1 for GlobalTheory.Survey.NumericBoundConstants.pageSupp_iff
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:42:28.0274+00:00
-- url     : https://prove2.me/submissions/0143d1eb-7247-4c41-95b2-7b270c159513

import Mathlib
import Definitions.hex_20.hex_df.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroOfRefinedInputs
import Definitions.hex_2c.hex_eb.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_PolyConstantLeZBasePowFour
import Definitions.hex_6d.hex_03.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_LogQdLeRd
import Definitions.hex_0c.hex_3d.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_PageSupportRows
import Theorems.hex_6b.hex_18.Thm_GlobalTheory_Survey_NumericBoundConstants_page_bound_le_of_constants
import Theorems.hex_86.hex_3b.Thm_GlobalTheory_Survey_NumericBoundConstants_row_DF
import Theorems.hex_12.hex_a6.Thm_GlobalTheory_Survey_NumericBoundConstants_row_r
import Theorems.hex_e2.hex_81.Thm_GlobalTheory_Survey_NumericBoundConstants_row_rd
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Gaps.EtaleWeightGaps NumberField IsDedekindDomain Module
open GlobalTheory GlobalTheory.Survey GlobalTheory.Survey.NumericBoundConstants
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
theorem solution {large₂ : SizeData₂ D} {X : PJ D B P j} {K : KAdm} {H : KHyp} {Ch Ah Cq Aq C2 A2 CR Bx CT : ℝ}
    {S : Scal B} {ka wL wF : WeightFamilies.Wt D j} {T nP nW : ℕ} {h0 : ℝ} {nus : HeightOneSpectrum (𝓞 B.KO) → ℝ}
    (hH : HypC large₂ X H C2 A2 CR Bx CT S ka wL wF T nP nW h0 nus) (ht : TieC K H Ch Ah Cq Aq C2 A2 CR)
    (hPg : PageAt large₂ C2 A2) :
    PageSupp D large₂ B C2 A2 nW S wL ↔ ∀ σ : B.KO →+* ℂ,
      (DF wL : ℝ) / 2 * Real.log ((D.host.g 0 : ℝ) * (D.host.g 1 : ℝ)) ≤ Real.log ‖σ (S.sW : B.KO)‖ := by
  refine ⟨fun h => h.2.1, fun h => ⟨?_, h, row_rd D, row_r D, row_DF hH.2.1⟩⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hd⟩ := hH.2.1
  exact page_bound_le_of_constants hPg ht hd
