-- Prove2me | solution 1 for GlobalTheory.NormMove.ptIn_move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T18:06:17.618103+00:00
-- url     : https://prove2.me/submissions/839cb140-5084-44ee-b7c6-94d8aabd47f5

import Mathlib
import Definitions.hex_56.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_ConclOfInputs4
import Definitions.hex_37.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_NoCommonZeroSt
import Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
import Definitions.hex_63.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsFormFamilyHypothesesChangedSecondNorm
import Theorems.hex_ee.hex_74.Thm_GlobalTheory_NormMove_inCurve_iff
import Theorems.hex_ae.hex_8b.Thm_GlobalTheory_NormMove_inTie_iff
import Theorems.hex_0c.hex_82.Thm_GlobalTheory_NormMove_heights_iff
import Theorems.hex_44.hex_6a.Thm_GlobalTheory_NormMove_combBound_iff
import Theorems.hex_6d.hex_5a.Thm_GlobalTheory_NormMove_inLiftC_of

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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.DIV.Cons Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.RunJoin GlobalTheory.RunIn GlobalTheory.FinalJoin
open GlobalTheory GlobalTheory.NormMove
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} (n : SecNorm B) {X : PJ D B P j} {ka wL wF : WeightFamilies.Wt D j}
variable (G : GlobalFamilyData X ka wL wF) (S : Scal B)
set_option maxHeartbeats 4000000
namespace GlobalTheory.NormMove
theorem _root_.solution (Tn : ℕ) (c Gc PH Prw Pet : ℝ) (nus : HeightOneSpectrum (𝓞 B.KO) → ℝ)
    (h : PtIn S Tn G c Gc PH Prw Pet nus) : PtIn (sT n S) Tn (gT n G) c Gc PH Prw Pet nus := by
  obtain ⟨a1, Qf, a2, a3, a4, a5⟩ := h
  exact ⟨(combBound_iff n G S c nus).2 a1, fun la => qT n (Qf la), fun la => (inCurve_iff n (Qf la)).2 (a2 la),
    fun la => (inTie_iff n S (Qf la)).2 (a3 la), fun la => inLiftC_of n S (Qf la) Gc Prw Tn (a4 la),
    (heights_iff n Qf Gc PH Prw Pet).2 a5⟩
end GlobalTheory.NormMove
