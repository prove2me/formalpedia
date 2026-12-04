-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestA.link_mean_value
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:17:51.411704+00:00
-- url     : https://prove2.me/submissions/969bd5a6-a701-4718-b071-cf3a1b141504

import Mathlib
import Definitions.hex_fc.hex_2e.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_ConjugateTorsionPointExists
import Definitions.hex_c5.hex_c3.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_LatticeAreaPositivity_LambdaConjLatticeUniform
import Definitions.hex_25.hex_2a.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_LatticeAreaPositivity_TwoTorsionOffKernelsExists
import Definitions.hex_9e.hex_1a.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_LatticeAreaPositivity_ThetaTranslationOperatorApply
import Definitions.hex_40.hex_79.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_QuasiPeriodConstUnique
import Definitions.hex_4a.hex_4f.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SigmaStarUniq
import Definitions.hex_4b.hex_2b.Def_Formalism_LocalToGlobal_GlobalTheory_NormSqLatticeFunctionEq
import Definitions.hex_6d.hex_03.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_LogQdLeRd
import Definitions.hex_c3.hex_84.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_ExistsTorsionPointOfLattice
import Theorems.hex_d2.hex_fd.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_RestA_conjugate_theta_values
import Theorems.hex_65.hex_da.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_RestA_conjugate_torsion_point_exists
import Theorems.hex_c7.hex_32.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_RestA_genus_one_norm_sq_eq
import Theorems.hex_80.hex_9a.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_RestA_one_le_v
import Theorems.hex_bb.hex_fa.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_RestA_sqrtDGammaLeLogV
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_94.hex_ac.Thm_Formalism_L2_Th1_B_Jets_key
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_12.hex_52.Thm_Formalism_MainNotions_StandardLatticesGL3_admissible_self_dual_even
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestA
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Classical Formalism.MainNotions
open Formalism.L2.Th1 (F2.IsLat F2.HasCM)
variable [Fact _root_.Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5.CMConjSetF]
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestA
theorem _root_.solution : LinkMeanE := by
  intro D hn hm cc hcc δ hδ B χ ht C hC Lsc hL N N' L L' hA M _ hD hcoef
  have : NumberField M := NumberField.mk
  have hc : StandardLatticesGL3.Crv D cc δ := ⟨hcc, hδ⟩
  have hex : ∀ ρ : M →ₐ[ℚ] ℂ, ∃ t, GL3Theta.IsTwoTorsionPointUnkilled D (lamConj M ρ (lamOf D cc δ)) t :=
    conjugate_torsion_point_exists D cc hcc δ hδ M hD
  choose t0' ht0' using hex
  let G : (M →ₐ[ℚ] ℂ) → ℂ → ℂ := fun ρ => GL3Theta.th0 (lamConj M ρ (lamOf D cc δ)) (t0' ρ)
  have hG : ∀ ρ, GL3Theta.IsTheta0 D.host.d (lamConj M ρ (lamOf D cc δ)) (G ρ) :=
    fun ρ => conjugate_theta_values D cc hcc δ hδ M hD ρ _ (ht0' ρ)
  have hmean := hm cc δ hcc hδ M hD G hG
  have hnorm : ∀ ρ, normSq D (torConj D (tor0 D cc δ) M ρ) (La D (torConj D (tor0 D cc δ) M ρ) L L')
      (fnConj D M ρ (B.eNat χ N N' L L')) = GL3Theta.normSq1 (lamConj M ρ (lamOf D cc δ)) (G ρ) ^ (fF D * N * N') := by
    intro ρ
    rw [(hn cc δ hc _ B.t0 N N' L L' (StandardLatticesGL3.admissible_self_dual_even hA).1 (StandardLatticesGL3.admissible_self_dual_even hA).2.1 (StandardLatticesGL3.admissible_self_dual_even hA).2.2 _
      (ht _ B.t0 N N' L L' hA) M ρ hD hcoef (t0' ρ) (ht0' ρ)).1, genus_one_norm_sq_eq]
  have key : meanLogNormSq D (tor0 D cc δ) L L' M (B.eNat χ N N' L L') =
      ((fF D * N * N' : ℕ) : ℝ) * ((∑ ρ : M →ₐ[ℚ] ℂ, Real.log (GL3Theta.normSq1 (lamConj M ρ (lamOf D cc δ)) (G ρ))) /
        (Module.finrank ℚ M : ℝ)) := by
    unfold meanLogNormSq
    simp_rw [hnorm, Real.log_pow]
    rw [← Finset.mul_sum, mul_div_assoc]
  rw [key]
  have hv := sqrtDGammaLeLogV D
  unfold SqrtDGammaLeLogV at hv
  have hv0 : 0 ≤ Real.log D.host.v := Real.log_nonneg (one_le_v D)
  have hk : (0 : ℝ) ≤ ((fF D * N * N' : ℕ) : ℝ) := by positivity
  have habs := le_abs_self (logDerivativeAtOne D)
  have habs0 := abs_nonneg (logDerivativeAtOne D)
  have hLsc : 0 ≤ Lsc := by linarith
  have hb : (1 / 2) * (Real.log (Real.sqrt D.host.d) - Real.eulerMascheroniConstant + logDerivativeAtOne D) ≤ C * Lsc := by
    have h1 : (1 / 2) * (Real.log (Real.sqrt D.host.d) - Real.eulerMascheroniConstant + logDerivativeAtOne D) ≤ (1 / 2) * Lsc := by
      linarith
    have h2 : (1 / 2) * Lsc ≤ C * Lsc := mul_le_mul_of_nonneg_right hC hLsc
    linarith
  calc ((fF D * N * N' : ℕ) : ℝ) * ((∑ ρ : M →ₐ[ℚ] ℂ, Real.log (GL3Theta.normSq1 (lamConj M ρ (lamOf D cc δ)) (G ρ))) /
        (Module.finrank ℚ M : ℝ))
      ≤ ((fF D * N * N' : ℕ) : ℝ) * ((1 / 2) * (Real.log (Real.sqrt D.host.d) - Real.eulerMascheroniConstant + logDerivativeAtOne D)) :=
        mul_le_mul_of_nonneg_left hmean hk
    _ ≤ ((fF D * N * N' : ℕ) : ℝ) * (C * Lsc) := mul_le_mul_of_nonneg_left hb hk
    _ = C * (fF D : ℝ) * (N : ℝ) * (N' : ℝ) * Lsc := by push_cast; ring
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestA
