-- Prove2me | solution 1 for GlobalTheory.RunNum.Gc_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T22:52:43.357926+00:00
-- url     : https://prove2.me/submissions/17096c36-1e77-431e-b09d-31e1b6140414

import Mathlib
import Definitions.hex_ec.hex_43.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_GrowthConstantBoundGcR
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_GamAt
import Definitions.hex_25.hex_64.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_CarchAt
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_37.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_NoCommonZeroSt
import Definitions.hex_43.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_SupBoundPageRows
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_f5.hex_06.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_InnerEuclideanEmbeddingEqAverage
import Definitions.hex_47.hex_0e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveAsm
import Definitions.hex_c1.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveLocInst
import Definitions.hex_8c.hex_87.Def_Formalism_LocalToGlobal_ProjectiveLattices_RealPtPf
import Definitions.hex_f2.hex_4a.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieInst
import Definitions.hex_ee.hex_92.Def_Formalism_LocalToGlobal_ProjectiveLattices_CombAlgOfCombBound
import Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
import Definitions.hex_76.hex_6a.Def_Formalism_LocalToGlobal_ProjectiveLattices_FullExists
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_c4.hex_32.Def_Formalism_LocalToGlobal_ProjectiveLattices_AxHLAM
import Definitions.hex_2c.hex_eb.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_PolyConstantLeZBasePowFour
import Definitions.hex_38.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PageBoundPolynomialDomination
import Theorems.hex_32.hex_fc.Thm_Formalism_BasicNotions_log_rdE_le_scL
import Theorems.hex_f7.hex_20.Thm_Formalism_HC_Der_finrank_E


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RunNum
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.DIV.Cons Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.RunJoin
open Formalism.MainNotions.Gaps.EtaleWeightGaps.Num.Pm Formalism.BasicNotions.LevelStarExponents
variable {D : D7}
namespace GlobalTheory.RunNum
theorem _root_.solution {large₂ : SizeData₂ D} (Q : ParameterChoice' D large₂) (B : WeightFamilies.Prov D) (h : OPO large₂ B)
    (hg : ∀ i, Real.log (D.host.g i) ≤ 9 * large₂.sc.L + 1) (po : ℕ) (hp : Real.log po ≤ large₂.sc.L) :
    Gc large₂ B (1009 * Zb D large₂) po ≤ 2000 * zBase large₂ ^ 2 := by
  have hZ := one_le_Z large₂
  have hL := L_le_Z large₂
  have h1 := PO_le large₂
  have h2 := lamStar_le Q hg
  have hz2 : zBase large₂ ≤ zBase large₂ ^ 2 := by nlinarith
  have h3 : max
      (Real.log (Module.finrank ℚ B.KO) + Real.log |((NumberField.discr B.KO : ℤ) : ℝ)| / Module.finrank ℚ B.KO)
      (Real.log (Module.finrank ℚ D.host.E) +
        Real.log |((NumberField.discr D.host.E : ℤ) : ℝ)| / Module.finrank ℚ D.host.E) ≤ 434 * zBase large₂ ^ 2 := by
    refine max_le (by linarith [h.1, h.2]) ?_
    rw [finrank_E]
    have e := lrd_eq D
    unfold lrd at e
    rw [e]
    linarith [log_two_f_le large₂, log_rdE_le_scL Q]
  have h4 : 2 * (D.R.f : ℝ) * D.R.r * (lamStar D + 2 * Real.log po) ≤ 46 * zBase large₂ := by
    calc _ ≤ 2 * (D.R.f : ℝ) * D.R.r * (23 * large₂.sc.L) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by unfold zBase; ring
  have eZ : Zb D large₂ = zBase large₂ := rfl
  unfold Gc
  rw [eZ]
  linarith
end GlobalTheory.RunNum
