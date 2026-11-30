-- Prove2me | solution 1 for Formalism.MainNotions.DIV.size_setting_of_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:42:41.636415+00:00
-- url     : https://prove2.me/submissions/20ee155a-27b7-4eb2-ab02-c5fffc7c9b72

import Mathlib
import Definitions.hex_d5.hex_36.Def_Formalism_SharpRestriction_Divisibility_FlipOneTwo
import Definitions.hex_49.hex_9b.Def_Formalism_DegreeFormula_PointDegree_FlagDeg
import Definitions.hex_b1.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArithmeticCylinders
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_fa.hex_c2.Def_Formalism_SharpRestriction_Divisibility_IntegralModelsLocalData
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData
import Definitions.hex_81.hex_71.Def_Formalism_GelfandTransference_HadamardGelfand_Transference
import Definitions.hex_28.hex_80.Def_Formalism_SharpRestriction_Divisibility_AdmissibleRank_LogDiscriminantLeSquareSizeFamily
import Theorems.hex_ba.hex_6c.Thm_Formalism_MainNotions_DIV_wI_cast_h
import Theorems.hex_0e.hex_6f.Thm_Formalism_MainNotions_DIV_size_tail_bounds_of
import Theorems.hex_88.hex_25.Thm_Formalism_MainNotions_DIV_size_parameter_bounds_of
import Theorems.hex_83.hex_63.Thm_Formalism_MainNotions_DIV_wI_win_of
import Theorems.hex_c8.hex_da.Thm_Formalism_MainNotions_DIV_size_product_bound_of
import Theorems.hex_04.hex_79.Thm_Formalism_MainNotions_DIV_PP_le_t_of_split
import Theorems.hex_6e.hex_7f.Thm_Formalism_MainNotions_DIV_six_le_h0
import Theorems.hex_ad.hex_84.Thm_Formalism_MainNotions_DIV_TT_le_TO
import Theorems.hex_a1.hex_ab.Thm_Formalism_MainNotions_DIV_cloud_entries_bound_of
import Theorems.hex_c6.hex_07.Thm_Formalism_MainNotions_DIV_low_entries_bound_of
import Theorems.hex_21.hex_44.Thm_Formalism_MainNotions_DIV_noncompact_gaps_of
import Theorems.hex_68.hex_5c.Thm_Formalism_MainNotions_DIV_low_entries_apart_of
import Theorems.hex_da.hex_74.Thm_Formalism_MainNotions_DIV_consecutive_entries_gap_of
import Theorems.hex_4d.hex_d8.Thm_Formalism_MainNotions_DIV_one_le_parPP
import Theorems.hex_4e.hex_5b.Thm_Formalism_MainNotions_DIV_one_le_nWn
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV
open Formalism.BasicNotions
namespace Formalism.MainNotions.DIV
theorem _root_.solution (D : D7) (L : SizeData₂ D) (P : ParameterChoice' D L) (T : ParamsT D L P) (hS : Formalism.MainNotions.SizesAt L)
    (hK : DV.KapDef D) (Cs : ℝ) (hSz : placeRankTwoOne.Sizes D L Cs) (Cn CP AP Cq : ℝ) (hCn : P.CYL + 1 ≤ Cn) (hCn1 : 1 ≤ Cn)
    (h0 : 0 ≤ placeRankTwoOne.PP D L CP AP) (hPP : placeRankTwoOne.PP D L CP AP ≤ T.PP) (hCb : L.Ct ≤ T.Cb) (hCq : Cq ≤ 2 * L.Ct + 5)
    (hCP3 : 10 ^ 3 ≤ CP) (hZ : CP ^ 20 ≤ zBase L) (hAP : 12 ≤ AP) (hx4 : 4 ≤ L.sc.x) (hy : 3 ≤ L.sc.x ^ (L.sc.eps / 4)) (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ D.R.m) :
    placeRankTwoOne.SizeSettingLemmaThree D L Cn CP AP Cq j (placeRankTwoOne.wI D j) := by
  have hEta : Formalism.MainNotions.SizeEta L := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hwin := wI_win_of D L Cs hSz hEta j h1 h2
  have hw : ∀ τ, L.sc.w'' D.R.n ≤ DV.wSz D j τ := fun τ => by rw [← wI_cast_h]; exact (hwin τ).1
  have h6 := six_le_h0 D L P
  have ht : placeRankTwoOne.PP D L CP AP ≤ 2 * D.R.t := by
    have := PP_le_t_of_split D L P T CP AP hPP (one_le_parPP D L P T) (one_le_nWn D L P T)
    have h3 : (0 : ℝ) ≤ (D.R.t : ℝ) := Nat.cast_nonneg _
    linarith
  obtain ⟨p1, p2, p3, p4, p5⟩ := size_parameter_bounds_of D L P T CP AP h0 hPP hCb
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := size_tail_bounds_of D L P hS Cn Cq hCn hCq
  refine ⟨h1, h2, ?_, ?_, ?_, hwin, size_product_bound_of D L CP AP ht hS hx4 hy, ?_, ?_, ?_, p1, p2, p3, p4, p5, q1, q2, q3, q4, q5, q6, hCP3, hZ, hAP,
    P, T, hS, hPP, (TT_le_TO D L P T CP AP h0 hPP).2⟩
  · intro τ i hi
    rw [wI_cast_h]
    exact cloud_entries_bound_of D L P hK j h1 h2 Cn hCn1 τ i hi
  · intro τ i hi
    exact low_entries_bound_of D L P hK j h1 h2 Cn hCn1 τ i hi
  · intro τ i l hi hl
    have := noncompact_gaps_of D L P hK j h1 h2 τ (hw τ) i l hi hl
    linarith
  · intro τ i i' hs hne
    exact consecutive_entries_gap_of D L P hK j h1 h2 T CP AP h0 hPP τ (hw τ) i i' hs hne
  · intro τ i i' hi hi' hne hb
    exact low_entries_apart_of D L P hK j h1 h2 τ i i' hi hi' hne hb
  · intro τ i l hi hl
    exact noncompact_gaps_of D L P hK j h1 h2 τ (hw τ) i l hi hl
end Formalism.MainNotions.DIV
