-- Prove2me | solution 2 for GlobalTheory.MaxCuspKilled.dotForm_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:40:17.976488+00:00
-- url     : https://prove2.me/submissions/5bfa75ef-7cf5-4aef-9c21-a7a2363fc228

import Mathlib
import Definitions.hex_f7.hex_07.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_MaximalCuspKernels_MaxCuspsSt
import Definitions.hex_7d.hex_b8.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_MaximalCuspKernels_MaxCuspsPfA
import Definitions.hex_f5.hex_f9.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_MaximalCuspKernels_MaxCuspsPfB
import Definitions.hex_14.hex_fb.Def_Formalism_LocalToGlobal_ProjectiveLattices_RdOrbIntOfLatZ
import Definitions.hex_ad.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_PeriodLatticeCountable
import Definitions.hex_8a.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CountableOfIsAddFundamentalDomain
import Definitions.hex_53.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CuspFlowEqTorusActionStatement
import Definitions.hex_93.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_MaxCuspKilledCoefficientEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.FD NumberField Formalism.L2.Pj.FJ Formalism.L2.Pj.QAt
open GlobalTheory GlobalTheory.MaxCuspKilled
open MeasureTheory GlobalTheory.TorusFourier
theorem solution {ι : Type} [Fintype ι] (c : ℝ) (v t : ι → ℝ) :
    dotForm c v t = c * ∑ k, v k * t k := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold dotForm; first | rfl | simp_all | ring | omega | grind | aesop)
