-- Prove2me | solution 2 for GlobalTheory.T.parahoricTypeRC_mul_inv_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T23:25:58.7861+00:00
-- url     : https://prove2.me/submissions/fab584cc-532e-4dcd-8a2f-62d8e599e0f0

import Mathlib
import Definitions.hex_50.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ParahoricTypeRCMulInvMem
import Mathlib
import Definitions.hex_f6.hex_19.Def_Formalism_LocalToGlobal_Divisibility_QLocTied
import Definitions.hex_03.hex_44.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_HostPins
import Definitions.hex_27.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsUnrM
import Definitions.hex_60.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsNrm
import Definitions.hex_b9.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAddHaarCompletionIntegralMatricesVolOne
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_72.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ParahoricTypeRCMulInvMemStatement
import Theorems.hex_1f.hex_b2.Thm_GlobalTheory_ParGroup_parJ_mul_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DoubleCosetMeasures Formalism.L2.Host Formalism.L2.DIV Formalism.L2.DIV.QLoc GlobalTheory.Mem.HD
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] (O : Subring F) (ϖ : F), ϖ ∈ O → ∀ (r c : ℕ) (k k' : GL (Fin (r + c)) F), k ∈ parJ O ϖ r c → k' ∈ parJ O ϖ r c → k * k' ∈ parJ O ϖ r c ∧ k⁻¹ ∈ parJ O ϖ r c := by
  first | exact @GlobalTheory.ParGroup.parJ_mul_inv | exact GlobalTheory.ParGroup.parJ_mul_inv | (intros; apply GlobalTheory.ParGroup.parJ_mul_inv <;> assumption)
end _root_.GlobalTheory.T
