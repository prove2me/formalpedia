-- Prove2me | solution 1 for Formalism.MainNotions.DIV.consecutive_entries_gap_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:03:22.493831+00:00
-- url     : https://prove2.me/submissions/69eaf5f7-ae1b-45cb-99a0-fff6c8bf4de7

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
import Theorems.hex_94.hex_a0.Thm_Formalism_MainNotions_DIV_sgR_step
import Theorems.hex_9e.hex_f1.Thm_Formalism_MainNotions_DIV_kapW_sub_same
import Theorems.hex_40.hex_e1.Thm_Formalism_MainNotions_DIV_minimalGap_le_first_lowerRowParameter
import Theorems.hex_39.hex_d3.Thm_Formalism_MainNotions_DIV_Gc_le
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
variable (D : D7) (L : SizeData₂ D) (P : ParameterChoice' D L) (hK : DV.KapDef D) (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ D.R.m)
include P hK h1 h2
namespace Formalism.MainNotions.DIV
theorem _root_.solution (T : ParamsT D L P) (CP AP : ℝ) (h0 : 0 ≤ placeRankTwoOne.PP D L CP AP) (hPP : placeRankTwoOne.PP D L CP AP ≤ T.PP)
    (τ : D.what₂.Tau) (hw : L.sc.w'' D.R.n ≤ DV.wSz D j τ) (i i' : Fin D.R.r) (hs : i'.1 = i.1 + 1)
    (hne : i'.1 ≠ (D.R.sigW j).1) :
    placeRankTwoOne.Gc D L CP AP ≤ (DV.kapW D j τ i : ℝ) - DV.kapW D j τ i' := by
  obtain ⟨g1, g2⟩ := Gc_le D L P T CP AP h0 hPP
  have s := sgR_step D L P τ (placeRankTwoOne.Gc D L CP AP + 1) g1 g2
    (fun hm => le_trans g2 (minimalGap_le_first_lowerRowParameter D L P j h1 h2 τ hw hm)) i.1 (by have := i'.2; omega)
  rw [kapW_sub_same D hK j h1 h2 τ i i' (by omega), hs]
  push_cast
  linarith
end Formalism.MainNotions.DIV
