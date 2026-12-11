-- Prove2me | solution 1 for GlobalTheory.AdForm.JetRead.pr_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-11T04:59:17.878707+00:00
-- url     : https://prove2.me/submissions/0d30c07a-df16-4b2b-a213-03fd7c04461b

import Mathlib
import Definitions.hex_dd.hex_88.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SplitPart
import Definitions.hex_2c.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GaussianTwistedRealReadingEntireAndInjectiveStatement
import Definitions.hex_de.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ComplexEmbeddingHermitianQuadrupleSum
import Definitions.hex_f0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EqZeroOfLintegralEqZero
import Definitions.hex_2a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsInverseChart
import Definitions.hex_fb.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FoldrHolDEqIteratedFDeriv
import Definitions.hex_50.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PureTensorOZeroEqJetP
import Theorems.hex_78.hex_01.Thm_GlobalTheory_AdForm_JetRead_pr_add_left
import Theorems.hex_f4.hex_87.Thm_GlobalTheory_AdForm_JetRead_pr_add_right
import Theorems.hex_fa.hex_3f.Thm_GlobalTheory_AdForm_JetRead_pr_smul_left
import Theorems.hex_dd.hex_da.Thm_GlobalTheory_AdForm_JetRead_pr_smul_right
import Theorems.hex_bb.hex_1e.Thm_GlobalTheory_AdForm_JetRead_real_smul_eq
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_de.hex_74.Thm_GlobalTheory_SW_FourierJ_pr_add_left
import Theorems.hex_54.hex_14.Thm_GlobalTheory_SW_FourierJ_pr_smul_left
import Theorems.hex_78.hex_42.Thm_GlobalTheory_SW_Vac_pr_add_left
import Theorems.hex_9a.hex_2c.Thm_GlobalTheory_SW_Vac_pr_add_right
import Theorems.hex_fa.hex_dd.Thm_GlobalTheory_SW_Vac_pr_smul_left
import Theorems.hex_ba.hex_94.Thm_GlobalTheory_SW_Vac_pr_smul_right
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Forms Formalism.L2.Ker Formalism.UG
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixPer GlobalTheory.Core.Rk GlobalTheory.AdForm
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.AdForm GlobalTheory.AdForm.JetRead
open Complex
open scoped ComplexConjugate
variable {ι : Type} [Fintype ι] {a b : ℕ}
namespace GlobalTheory.AdForm.JetRead
theorem _root_.solution (z v : VCx ι a b) (t : ℝ) :
    pr (z + t • v) (z + t • v) = pr z z + (t : ℂ) * (pr z v + pr v z) + (t : ℂ) ^ 2 * pr v v := by
  rw [real_smul_eq, pr_add_left, pr_add_right, pr_add_right, pr_smul_left, pr_smul_left, pr_smul_right,
    pr_smul_right, Complex.conj_ofReal]
  ring
end GlobalTheory.AdForm.JetRead
