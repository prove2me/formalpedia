-- Prove2me | solution 1 for GlobalTheory.HighWtEmb.rowProj_mul_coefEnd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-14T05:30:32.367902+00:00
-- url     : https://prove2.me/submissions/d563cb36-6cf7-40b1-bd0c-f52dfc315fc2

import Mathlib
import Definitions.hex_15.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefHomGenHomMonomial
import Definitions.hex_41.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JointRowWeightAntitoneOfMaxPotential
import Definitions.hex_34.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApplyCoefEqZeroOfCol
import Theorems.hex_a1.hex_cb.Thm_GlobalTheory_HighWtEmb_coe_coefEnd
import Theorems.hex_92.hex_c4.Thm_GlobalTheory_HighWtEmb_coe_rowProj
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_7a.hex_a6.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_symm
import Theorems.hex_26.hex_31.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_weight
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_5a.hex_ba.Thm_GlobalTheory_GoodCharsCompare_Tr_symm
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_5c.hex_86.Thm_GlobalTheory_HighWtEmb_coeff_genHom_row
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_e3.hex_59.Thm_GlobalTheory_MulSplit_Descends_weight
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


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
open MvPolynomial Formalism.GradedWeylDivisibility GlobalTheory.HighWt GlobalTheory.ExpFrame Formalism.CohomologicalDescent.DepthNonnegative Formalism.CohomologicalDescent.LD
open scoped TensorProduct
open GlobalTheory GlobalTheory.HighWtEmb
variable (O : Type) [CommRing O] (N : ℕ)
namespace GlobalTheory.HighWtEmb
theorem _root_.solution (ν v : Fin N → ℕ) (m : Fin N × Fin N →₀ ℕ) :
    rowProj O N ν v * coefEnd O N ν m = if Finsupp.weight (colW N N) m = v then coefEnd O N ν m else 0 := by
  ext1 f
  apply Subtype.ext
  rw [Module.End.mul_apply, coe_rowProj, coe_coefEnd, weightedHomogeneousComponent_of_mem (coeff_genHom_row O N f m)]
  by_cases h : Finsupp.weight (colW N N) m = v
  · rw [if_pos h, if_pos h.symm]; rfl
  · rw [if_neg h, if_neg (Ne.symm h)]; rfl
end GlobalTheory.HighWtEmb
