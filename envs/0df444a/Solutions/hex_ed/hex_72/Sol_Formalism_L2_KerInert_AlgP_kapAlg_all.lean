-- Prove2me | solution 1 for Formalism.L2.KerInert.AlgP.kapAlg_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:53:44.253294+00:00
-- url     : https://prove2.me/submissions/64e40a71-79d8-4524-853d-aa96d1ec881f

import Mathlib
import Definitions.hex_0c.hex_05.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementAlg
import Definitions.hex_48.hex_73.Def_Formalism_LocalToGlobal_InertKernelTheory_KerTransAll
import Definitions.hex_d9.hex_de.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_GoodModelLattice
import Definitions.hex_e8.hex_a0.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_BaseChangeCompatible
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_77.hex_e4.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_GeneralIntegrality
import Definitions.hex_58.hex_71.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsIntegralOfMemQbar
import Definitions.hex_74.hex_fe.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PStdOK
import Definitions.hex_a7.hex_e3.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsInt
import Definitions.hex_a3.hex_41.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMM
import Definitions.hex_5d.hex_5e.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntStd
import Definitions.hex_83.hex_f9.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FourthTensorThetaEqKernel
import Theorems.hex_ee.hex_ff.Thm_Formalism_L2_KerInert_AlgP_zpow_mem_Qbar
import Theorems.hex_50.hex_35.Thm_Formalism_L2_KerInert_AlgP_phi_mem_Qbar
import Theorems.hex_f1.hex_fe.Thm_Formalism_L2_Ker_classNumber_ne
import Theorems.hex_0d.hex_df.Thm_Formalism_LT_TorsProof_one_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open NumberField Formalism.BasicNotions Classical
open Formalism.L2.KerInert.AlgP
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}
namespace Formalism.L2.KerInert.AlgP
theorem _root_.solution (B : Ker.Base D cc δ) : KapAlg B := by
  have hrt : ∀ q : {p : ℕ // p.Prime ∧ Ker.SplitK D p}, B.kc.rt q ∈ Formalism.MainNotions.TaylorLogMetric.Qbar := by
    intro q
    have h := B.kc.rt_pow q.1 q.2.1 q.2.2
    have hpow : B.kc.rt q ^ (2 * classNumber D.host.K) ∈ Formalism.MainNotions.TaylorLogMetric.Qbar := by
      rw [h]
      exact div_mem (phi_mem_Qbar _) (phi_mem_Qbar _)
    refine mem_algebraicClosure_iff.2 (IsAlgebraic.of_pow (n := 2 * classNumber D.host.K) ?_
      (mem_algebraicClosure_iff.1 hpow))
    exact Nat.mul_pos two_pos (Nat.pos_of_ne_zero (Ker.classNumber_ne D))
  have hQ : B.kappa ∈ Formalism.MainNotions.TaylorLogMetric.Qbar := by
    show (∏ᶠ q : {p : ℕ // p.Prime ∧ Ker.SplitK D p}, B.kc.rt q ^ (-(B.kc.yP q))) ∈ Formalism.MainNotions.TaylorLogMetric.Qbar
    exact finprod_induction (fun x => x ∈ Formalism.MainNotions.TaylorLogMetric.Qbar) (one_mem _) (fun x y hx hy => mul_mem hx hy)
      fun q => zpow_mem_Qbar (hrt q) _
  exact mem_algebraicClosure_iff.1 hQ
end Formalism.L2.KerInert.AlgP
