-- Prove2me | solution 1 for GlobalTheory.NabBC.invTr_bc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T10:18:37.664577+00:00
-- url     : https://prove2.me/submissions/e9719301-7f17-4659-ba44-a079bc67de36

import Mathlib
import Definitions.hex_df.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NabBaseChange
import Definitions.hex_dd.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TransportedLatticeLocalizationFreeLeCoefficientS
import Definitions.hex_37.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NablaDeltaOperatorLatticePreserved
import Definitions.hex_e4.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TensorLatSpan
import Definitions.hex_90.hex_93.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SpanMapNabKDelK
import Definitions.hex_51.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSmulMemOfLeLocP
import Definitions.hex_7f.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TensorMapDescent
import Definitions.hex_9d.hex_91.Def_Formalism_LocalToGlobal_Columns_CoefModAt
import Definitions.hex_59.hex_71.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP
import Definitions.hex_31.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylLatticeBaseChangeSpanProof
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_1a.hex_a4.Thm_Formalism_L2_DIV_bc_coe
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_3c.hex_ee.Thm_Formalism_UG_P_bc_coe
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_27.hex_c6.Thm_GlobalTheory_ZM_SegreCoord_bc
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
open NumberField IsDedekindDomain Formalism.L2.DIV Formalism.BasicNotions MvPolynomial
open scoped Matrix
open GlobalTheory GlobalTheory.NabBC
variable {K₀ K : Type} [Field K₀] [NumberField K₀] [Field K] [NumberField K]
namespace GlobalTheory.NabBC
theorem _root_.solution {n : ℕ} (f : K₀ →+* K) (C : GL (Fin n) K₀) :
    inside₂ K n (Formalism.UG.bc f C) = Formalism.UG.bc f (inside₂ K₀ n C) := by
  apply Units.ext
  change (((Formalism.UG.bc f C)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ =
    ((Formalism.UG.bc f (inside₂ K₀ n C) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
  rw [← map_inv, bc_coe, bc_coe, ← Matrix.transpose_map]
  rfl
end GlobalTheory.NabBC
