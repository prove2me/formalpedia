-- Prove2me | solution 1 for Formalism.L2.Th1.B.KFin.norm_b2_div_twelve_le_four
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:15:04.388359+00:00
-- url     : https://prove2.me/submissions/aae21687-4360-406f-99a3-bf1580141dd3

import Definitions.hex_56.hex_6d.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_FinalJ
import Definitions.hex_9a.hex_d1.Def_Formalism_EllipticTorsion_FormalGroupPointsNoTorsion
import Definitions.hex_42.hex_3d.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_Th0FromPhPrime
import Definitions.hex_d9.hex_de.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_GoodModelLattice
import Definitions.hex_80.hex_92.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_StatementK
import Definitions.hex_e5.hex_4e.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_LatticePointInKernelSubgroup
import Theorems.hex_66.hex_69.Thm_Formalism_L2_Th1_B_KFin_norm_two
import Theorems.hex_aa.hex_44.Thm_Formalism_L2_Th1_B_KFin_norm_twelve
import Theorems.hex_aa.hex_ac.Thm_Formalism_L2_Th1_B_KFin_nle_add
import Theorems.hex_18.hex_92.Thm_Formalism_L2_Th1_B_KFin_nle_mul
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_60.hex_30.Thm_Formalism_L2_Th1_D_BrC_norm_two
import Theorems.hex_13.hex_f0.Thm_Formalism_L2_Th1_D_EAux_norm_two
import Theorems.hex_8a.hex_d3.Thm_Formalism_L2_Th1_D_OrbitCoverLemmas_norm_two
import Theorems.hex_fa.hex_96.Thm_Formalism_L2_Th1_E_ScaledModelNorms_norm_two


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.B Formalism.L2.Th1.B.KFin
open Formalism.InvariantFactorPaths.G7 (Simeq)
open Formalism.ELL (InFormalGroupPoints)
open Formalism.L2.Th1.F (MulStable IsKerReps)
open Formalism.L2.Th1.E (Unif ptW inW px py IntCurve OneUnit GaussOne)
variable {L : PeriodPair} {ι : ℂ ≃+* ℂ_[2]} {W : WeierstrassCurve ℂ_[2]}
namespace Formalism.L2.Th1.B.KFin
theorem _root_.solution (hW : IntCurve W) : ‖W.b₂ / 12‖ ≤ 4 := by
  obtain ⟨a1, a2, -⟩ := hW
  have h4 : ‖(4 : ℂ_[2])‖ ≤ 1 := by
    have e : (4 : ℂ_[2]) = 2 * 2 := by norm_num
    rw [e, norm_mul, norm_two]; norm_num
  have hb : ‖W.b₂‖ ≤ 1 := by
    unfold WeierstrassCurve.b₂
    rw [pow_two]
    exact nle_add (nle_mul a1 a1) (nle_mul h4 a2)
  rw [norm_div, norm_twelve]
  rw [div_inv_eq_mul]
  linarith
end Formalism.L2.Th1.B.KFin
