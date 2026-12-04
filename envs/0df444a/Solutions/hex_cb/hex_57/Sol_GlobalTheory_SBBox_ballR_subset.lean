-- Prove2me | solution 1 for GlobalTheory.SBBox.ballR_subset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T14:17:57.128261+00:00
-- url     : https://prove2.me/submissions/4d642fdd-7a2f-4b2d-b74c-a50421bc3510

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_59.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsNatMulIntegralMatricesSubsetOpenAddSubgrou
import Definitions.hex_32.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenSubgroupsIntegers
import Theorems.hex_b0.hex_80.Thm_GlobalTheory_SBBox_mem_ballR
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.SBBox
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.SBBox
theorem _root_.solution (r : 𝓞 F) (v : HeightOneSpectrum (𝓞 F)) :
    (ballR r v : Set (v.adicCompletion F)) ⊆ v.adicCompletionIntegers F := fun x hx => by
  rw [SetLike.mem_coe, HeightOneSpectrum.mem_adicCompletionIntegers]
  exact (mem_ballR.1 hx).trans (v.intValuation_le_one r)
end GlobalTheory.SBBox
