-- Prove2me | solution 1 for PositivityTheory.ThKF0.LineCore.ne_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:14:06.076513+00:00
-- url     : https://prove2.me/submissions/71a583f1-feb6-41c3-9643-41ef88ed8bf2

import Definitions.hex_79.hex_7c.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_LagrangianUniqueness_RealTest
import Definitions.hex_bb.hex_43.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_LagrangianUniqueness_Imports
import Definitions.hex_f5.hex_e8.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_LagrangianUniqueness_LagAlg
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_4f.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_AdelicCharacterRationalDual
import Definitions.hex_cc.hex_70.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaDistributionHeisenbergInvariantStatement
import Definitions.hex_59.hex_b7.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_LagrangianUniqueness_LineCore
import Theorems.hex_c3.hex_c0.Thm_PositivityTheory_ThKF0_LineCore_q_upI
import Theorems.hex_9d.hex_01.Thm_PositivityTheory_ThKF0_LineCore_p2_upI
import Theorems.hex_c6.hex_1b.Thm_PositivityTheory_ThKF0_LineCore_psi_split
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_9b.hex_c8.Thm_Formalism_L2_Col_CoefPk_finrank_pos
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Matrix
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.HeisSchA
noncomputable section
open PositivityTheory PositivityTheory.ThKF0 PositivityTheory.ThKF0.LineCore
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ] {ψ : AddChar (AF F) ℂ}
namespace PositivityTheory.ThKF0.LineCore
theorem _root_.solution (hψ : IsStd ψ) : ψ ≠ 1 := by
  intro h
  have hn : (Module.finrank ℝ (mixedEmbedding.mixedSpace F) : ℝ) ≠ 0 := by
    rw [mixedEmbedding.finrank]
    exact Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  have h1 := psi_split hψ (upI (algebraMap ℝ _ (-(1 / 2) / Module.finrank ℝ (mixedEmbedding.mixedSpace F))))
  rw [q_upI, p2_upI, AddChar.map_zero_eq_one, Algebra.trace_algebraMap, h, nsmul_eq_mul, mul_div_cancel₀ _ hn,
    show 2 * (Real.pi : ℂ) * Complex.I * ((- -(1 / 2) : ℝ) : ℂ) = Real.pi * Complex.I by push_cast; ring,
    Complex.exp_pi_mul_I] at h1
  norm_num at h1
end PositivityTheory.ThKF0.LineCore
