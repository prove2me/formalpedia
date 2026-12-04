-- Prove2me | solution 1 for GlobalTheory.FinalJoin.RecordRun.DF_wL_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T03:41:31.985193+00:00
-- url     : https://prove2.me/submissions/1d825b57-0c60-4434-b96d-9f2b39d2c851

import Mathlib
import Definitions.hex_56.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_ConclOfInputs4
import Definitions.hex_37.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_NoCommonZeroSt
import Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
import Definitions.hex_25.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_N0LeNs
import Definitions.hex_0e.hex_87.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_NusOffLevel
import Definitions.hex_38.hex_65.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DegreeWeightKappaLePageBound
import Definitions.hex_18.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MulRowsScaledWeightLeKappaRows
import Definitions.hex_0b.hex_77.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsPageRunRecord
import Theorems.hex_4f.hex_61.Thm_GlobalTheory_FinalJoin_RecordRun_DF_ka_le
import Theorems.hex_07.hex_18.Thm_GlobalTheory_FinalJoin_RecordRun_T_DF_le
import Theorems.hex_da.hex_5a.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_Rn_b_pos
import Theorems.hex_d3.hex_de.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_b_pos
import Theorems.hex_c9.hex_f2.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_rn_of
import Theorems.hex_4a.hex_16.Thm_GlobalTheory_RunJoin_InhAll_DF_ka_le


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
open GlobalTheory GlobalTheory.FinalJoin GlobalTheory.FinalJoin.RecordRun
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.DIV.Cons Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj
open Formalism.MainNotions.Gaps.EtaleWeightGaps.Num GlobalTheory.RunJoin GlobalTheory.RunJoin.Inh GlobalTheory.RunJoin.InhAll GlobalTheory.FinalJoin
variable {D : D7} {L : SizeData₂ D} {P : ParameterChoice' D L} {j : ℕ}
variable (T : ParamsT D L P) (hK : DV.KapDef D) (S : SizesAt L) (hZ : 10 ^ 60 ≤ zBase L) (hx : 3 ≤ L.sc.x)
  (h1 : 1 ≤ j) (h2 : j ≤ D.R.m)
include h1 h2
include S hZ hx
namespace GlobalTheory.FinalJoin.RecordRun
theorem _root_.solution : (WeightAlgebra.DF (lR T hK j) : ℝ) ≤ 2 * ((D.R.f : ℝ) * D.R.r) * L.sc.b := by
  have hR := rn_of T S hZ
  have a1 := DF_ka_le T hK hx h1 h2
  have a2 := T_DF_le (j := j) T hK
  have a3 : (2 : ℝ) ≤ T.TO := by linarith [hR.forty_mul_degree_le_order, hR.two_le_degree_alt]
  have a4 := mul_le_mul_of_nonneg_right a3 (Nat.cast_nonneg (α := ℝ) (WeightAlgebra.DF (lR T hK j)))
  have hkr : (D.R.k : ℝ) ≤ D.R.r := by
    have := D.R.two_le_m
    exact_mod_cast (by unfold Ranks.r; omega : D.R.k ≤ D.R.r)
  have hb := hR.b_pos
  have a5 : (D.R.k : ℝ) * D.R.f * L.sc.b ≤ D.R.r * D.R.f * L.sc.b := by gcongr
  linarith
end GlobalTheory.FinalJoin.RecordRun
