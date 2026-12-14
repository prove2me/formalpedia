-- Prove2me | solution 1 for GlobalTheory.HighWtEmb.coefEnd_mul_rowProj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-14T05:30:23.374757+00:00
-- url     : https://prove2.me/submissions/30060386-c6f4-43af-a347-0095e434704b

import Mathlib
import Definitions.hex_15.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefHomGenHomMonomial
import Definitions.hex_41.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JointRowWeightAntitoneOfMaxPotential
import Definitions.hex_34.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApplyCoefEqZeroOfCol
import Theorems.hex_a1.hex_cb.Thm_GlobalTheory_HighWtEmb_coe_coefEnd
import Theorems.hex_92.hex_c4.Thm_GlobalTheory_HighWtEmb_coe_rowProj
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_26.hex_31.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_weight
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_75.hex_b2.Thm_GlobalTheory_HighWtEmb_genHom_component
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_e3.hex_59.Thm_GlobalTheory_MulSplit_Descends_weight
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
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
    coefEnd O N ν m * rowProj O N ν v = if Finsupp.weight (rowW N N) m = v then coefEnd O N ν m else 0 := by
  ext1 f
  apply Subtype.ext
  rw [Module.End.mul_apply, coe_coefEnd, coe_rowProj, genHom_component, coeff_weightedHomogeneousComponent]
  split_ifs <;> rfl
end GlobalTheory.HighWtEmb
