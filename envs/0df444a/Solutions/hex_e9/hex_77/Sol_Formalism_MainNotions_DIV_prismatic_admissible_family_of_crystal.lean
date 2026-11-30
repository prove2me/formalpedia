-- Prove2me | solution 1 for Formalism.MainNotions.DIV.prismatic_admissible_family_of_crystal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:51:33.354116+00:00
-- url     : https://prove2.me/submissions/c1d4d173-3890-4560-b2a9-1e4e455d50a1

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
import Theorems.hex_3d.hex_fe.Thm_Formalism_HadamardInequality_P_transference_principle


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
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (Y : sizeConstantAtParamsWeight.LocF Fm)
  (XF : IntegralModelsLocalData.ProvF Fm) (YF : BoundaryLocalData.ProvF Fm (fun x hx i => (XF x hx i).P))
namespace Formalism.MainNotions.DIV
theorem _root_.solution (a : IntegralModelsLocalData.AdmFx Fm XF) (h : IntegralModelsLocalData.familyPoincareExtensionAndPointBounds Fm XF) (lv : BoundaryLocalHypothesesAlongFamily Fm XF YF) :
    BoundaryLocalData.AdmFx Fm (fun x hx i => (XF x hx i).P) YF := by
  intro x hx i
  obtain ⟨-, hC, hNV, hTR, hORD, -⟩ := h x hx i
  obtain ⟨l3, l4, l5, l6, l7, l8, l9, l10, l11, l12⟩ := lv x hx i
  exact ⟨hTR, Formalism.HadamardInequality.P.transference_principle, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, hC, hNV, hORD, (a x hx i).1⟩
end Formalism.MainNotions.DIV
