-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NineStatements_NbarLeviChartReg_analyticAt_disc_bb7de758f467
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:39:43.202133+00:00
-- url     : https://prove2.me/submissions/2f430410-092f-493e-bda5-9126899a83db

import Mathlib
import Definitions.hex_5f.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StRefChartDisc
import Definitions.hex_72.hex_87.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StConeTangentDisc
import Definitions.hex_60.hex_83.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PNbarSmooth
import Definitions.hex_19.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PVertFactorSmooth
import Definitions.hex_68.hex_5b.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_RegularizedCurvature
import Definitions.hex_61.hex_a3.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_HessCEqZeroOfEventuallyEqZero
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_d8.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PNbarLeviChartReg
import Theorems.hex_04.hex_77.Thm_ReciprocityTheory_AnForm_levi_add_smul
import Theorems.hex_7e.hex_cd.Thm_ReciprocityTheory_AnForm_levi_comp
import Theorems.hex_05.hex_8a.Thm_ReciprocityTheory_AnForm_levi_congr
import Theorems.hex_d7.hex_53.Thm_ReciprocityTheory_AnForm_levi_re_analytic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree Filter Topology
open ReciprocityTheory.AnForm (levi levi_comp levi_add_smul levi_re_analytic levi_congr)
open GroundTheory.Heights₂.Heights.NineStatements.NbarLeviChartReg
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {Ω : Type} [Field Ω] [Algebra ℚ Ω]
  {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)] [∀ τ, Module Ω (E τ)]
namespace GroundTheory.Heights₂.Heights.NineStatements.NbarLeviChartReg
theorem _root_.solution {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : ℂ → F}
    (hf : AnalyticAt ℂ f 0) : AnalyticAt ℂ (fun u : Fin 1 → ℂ => f (u 0)) 0 :=
  hf.comp_of_eq ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).analyticAt 0) rfl
end GroundTheory.Heights₂.Heights.NineStatements.NbarLeviChartReg
