-- Prove2me | solution 1 for GlobalTheory.UnipApprox.adjA_adjA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T06:32:08.171834+00:00
-- url     : https://prove2.me/submissions/568d3aa8-9e81-41a0-9bfc-8878c90300a3

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_fe.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopology
import Definitions.hex_65.hex_93.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_TwoStepUnipotentCompactModSubring
import Definitions.hex_3d.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StrongApproximationUnitaryUnipotentRadical
import Theorems.hex_bc.hex_57.Thm_GlobalTheory_UnipApprox_adj_adj
import Theorems.hex_44.hex_14.Thm_GlobalTheory_UnipApprox_herm_map
import Theorems.hex_dd.hex_5e.Thm_GlobalTheory_UnipApprox_phi_star
import Theorems.hex_06.hex_e0.Thm_GlobalTheory_UnipApprox_adjF_adjF
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.S Matrix NumberField Topology Filter
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.UnipApprox
open Formalism.UG
variable (I : AutInst)
namespace GlobalTheory.UnipApprox
theorem _root_.solution (x : MA I) : adjA I (adjA I x) = x :=
  Prod.ext (funext fun v => adj_adj Complex.conj_conj (herm_map I _ (phi_star I v)) (mul_inv_J_map I _) _)
    (adjF_adjF I _)
end GlobalTheory.UnipApprox
