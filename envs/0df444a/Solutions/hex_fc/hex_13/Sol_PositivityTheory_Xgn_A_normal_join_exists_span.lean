-- Prove2me | solution 1 for PositivityTheory.Xgn.A_normal_join.exists_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:29:12.405897+00:00
-- url     : https://prove2.me/submissions/ad2d703c-f2c6-4135-b44e-ebaf36a36eaa

import Mathlib
import Definitions.hex_88.hex_8c.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsLatticeFamily
import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
import Definitions.hex_b1.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIntegralClosureOfEssFiniteTypeField
import Definitions.hex_49.hex_fd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XChartNoethFrac
import Definitions.hex_34.hex_01.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XCoherentGens
import Definitions.hex_15.hex_43.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_X_join_model
import Definitions.hex_9d.hex_76.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_X_normal_join
import Theorems.hex_6c.hex_f8.Thm_PositivityTheory_Xgn_A_normal_join_isIntegral_of_mem
import Theorems.hex_71.hex_88.Thm_GroundTheory_Arith_Iwasawa_IsDistinguished_mul
import Theorems.hex_3a.hex_32.Thm_GroundTheory_Arith_Toric_LowerBound_mul
import Theorems.hex_74.hex_55.Thm_PositivityTheory_Xgn_A_chart_noeth_frac_mseg_join
import Theorems.hex_4d.hex_37.Thm_PositivityTheory_Xgn_A_chart_noeth_frac_ratio_eq
import Theorems.hex_9a.hex_3b.Thm_PositivityTheory_Xgn_A_coherent_gens_mem_spanOver
import Theorems.hex_b3.hex_9f.Thm_PositivityTheory_Xgn_A_coherent_gens_spanOver_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Num GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg restrictChart fnField ck rootNum SameGeneric LatLE IsPull IsPullBC)
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.A_normal_join
open PositivityTheory.Xgn.A_coherent_gens (mem_spanOver spanOver_le)
open PositivityTheory.Xgn.A_chart_noeth_frac (mseg_join ratio_eq)
open ReciprocityTheory.ChartRestriction.G.Geo (exists_pow_mul_mem_chartRing div_mem_chartRing)
variable {O : Type} [CommRing O] {Ω : Type} [Field Ω] [Algebra O Ω]
namespace PositivityTheory.Xgn.A_normal_join
theorem _root_.solution (R : Subalgebra O Ω) [h : Module.Finite R (integralClosure R Ω)] :
    ∃ S : Finset Ω, intGrp R = spanOver R (S : Set Ω) := by
  have hfg : (Subalgebra.toSubmodule (integralClosure R Ω)).FG :=
    Module.Finite.iff_fg.1 h
  obtain ⟨S, hS⟩ := hfg
  refine ⟨S, le_antisymm (fun v hv => ?_) (spanOver_le R (fun a ha v hv => ?_) fun e he => ?_)⟩
  · have hv' : v ∈ Submodule.span R (S : Set Ω) := by rw [hS]; exact hv
    obtain ⟨f, hf⟩ := (Submodule.mem_span_finset).1 hv'
    rw [← hf.2]
    exact sum_mem fun e he => AddSubgroup.subset_closure ⟨f e, (f e).2, e, he, rfl⟩
  · exact (isIntegral_of_mem ha).mul hv
  · have he' : e ∈ Submodule.span R (S : Set Ω) := Submodule.subset_span he
    rw [hS] at he'
    exact he'
end PositivityTheory.Xgn.A_normal_join
