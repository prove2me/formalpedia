-- Prove2me | solution 1 for GlobalTheory.T.real_mult_isogeny_finite_etale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T15:33:33.336618+00:00
-- url     : https://prove2.me/submissions/a4b1ddcf-2697-4190-a1d0-d6cb1b1af18b

import Mathlib
import Definitions.hex_ed.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealMultIsogenyFiniteEtale
import Mathlib
import Definitions.hex_be.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HilbertKodairaSpencer_8676c4eff2219fde
import Definitions.hex_d3.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FracIdExistsTotPos
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_AbelianVarietyTorsionCardEqPowProof
import Definitions.hex_ba.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RelAmpleIffVeryAmpleBy
import Definitions.hex_1f.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_VeryAmpleByPw
import Definitions.hex_a3.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FiniteMonotoneGrowth
import Definitions.hex_98.hex_98.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FinrankSecPullSandwich
import Definitions.hex_5f.hex_18.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FinrankEqCardKernelPointsOfEtale
import Definitions.hex_a1.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CardTorsionPointsAbelianVariety
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_b4.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsAffineOfQuasiAffine
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_bf.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealMultIsogenyFiniteEtaleStatement
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_d4.hex_db.Thm_GlobalTheory_OActFinEtNorm_finite_etale_act_of_norm
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_f8.hex_c2.Thm_ReciprocityTheory_L2DbarEstimates_norm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult
open GlobalTheory.AbLaw GlobalTheory.CechPic
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {F : Type} [Field F] [NumberField F] {𝔠 : FracId F} {Ω : Type} [Field Ω] [IsAlgClosed Ω] (X : Obj F 𝔠 (Sp Ω)) (b : 𝓞 F), ((Algebra.norm ℤ b : ℤ) : Ω) ≠ 0 → IsFinite (X.rm.act b).left ∧ Etale (X.rm.act b).left ∧ Finite {y : 𝟙_ (Over (Sp Ω)) ⟶ X.A // y ≫ X.rm.act b = 1} := by
  first | exact @GlobalTheory.OActFinEtNorm.finite_etale_act_of_norm | exact GlobalTheory.OActFinEtNorm.finite_etale_act_of_norm | (intros; apply GlobalTheory.OActFinEtNorm.finite_etale_act_of_norm <;> assumption)
end _root_.GlobalTheory.T
