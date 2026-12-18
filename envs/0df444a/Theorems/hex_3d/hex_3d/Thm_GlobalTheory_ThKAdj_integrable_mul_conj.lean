-- Prove2me | Theorems.hex_3d.hex_3d.Thm_GlobalTheory_ThKAdj_integrable_mul_conj
-- name    : GlobalTheory.ThKAdj.integrable_mul_conj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T05:00:32.098428+00:00
-- url     : https://prove2.me/theorems/3d3d418a-2c8a-5498-9fd4-285f0233cb74
-- title:
--   Th KAdj: integrable mul conj
-- statement:
--   The Th KAdj construction uses the integrable mul conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatchedTripleLocalEquivariance.lean#L38-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatchedTripleLocalEquivariance.lean#L38-L50

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_00.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOfMemSpanImage
import Definitions.hex_79.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairThetaExistsDataStatement
import Definitions.hex_25.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairThetaLocalGlobalStatement
import Definitions.hex_0f.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairThetaFinitePlacesStatement
import Definitions.hex_cf.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareIntegrabilityStatement
import Definitions.hex_5a.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleLocalEquivariance
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_1e.hex_59.Thm_GlobalTheory_AutomorphicL2Unitary_MemL2Quotient_integrable_mul_conj
import Theorems.hex_e6.hex_a8.Thm_GlobalTheory_BesselChar_Unip_conj
import Theorems.hex_ef.hex_ac.Thm_GlobalTheory_Grow_IsQuotIntL1_conj
import Theorems.hex_3a.hex_81.Thm_GlobalTheory_Grow_RapidDec_conj
import Theorems.hex_87.hex_89.Thm_GlobalTheory_IdemModTwo_SplitAt_conj
import Theorems.hex_b2.hex_18.Thm_GlobalTheory_Ker_ScalarProduct_integrable_mul_conj
import Theorems.hex_bc.hex_db.Thm_GlobalTheory_LinearModelL2_integrable_mul_conj
import Theorems.hex_d8.hex_24.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_conj
import Theorems.hex_7f.hex_9b.Thm_GlobalTheory_PolarSB_integrable_mul_conj
import Theorems.hex_a4.hex_d8.Thm_GlobalTheory_TensorSquareIntegral_integrable_mul_conj
import Theorems.hex_e2.hex_86.Thm_GlobalTheory_ThetaConj_IsLat_conj
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_18.hex_76.Thm_P2M_GlobalTheory_UnitaryHeckeBaseChange_Comparison__conj_19ccfbdd0c08
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThKAdj
open scoped ComplexConjugate
open MeasureTheory
variable {V Y : Type*} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.ThKAdj.integrable_mul_conj {X : Type*} [MeasurableSpace X] {ν : Measure X} (f g : X → ℂ)
    (h : ∀ c : ℂ, Integrable (fun x => ‖f x + c * g x‖ ^ 2) ν) : Integrable (fun x => f x * conj (g x)) ν := by sorry
