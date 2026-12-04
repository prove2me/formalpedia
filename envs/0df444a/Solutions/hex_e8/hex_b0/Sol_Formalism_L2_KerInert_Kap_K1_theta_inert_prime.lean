-- Prove2me | solution 1 for Formalism.L2.KerInert.Kap.K1_theta_inert_prime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T18:29:42.517487+00:00
-- url     : https://prove2.me/submissions/198f9495-bf8e-4b31-ba74-491ecc55d9ec

import Definitions.hex_fe.hex_3d.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementKap
import Definitions.hex_04.hex_89.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_StdOK
import Definitions.hex_1e.hex_b5.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated
import Definitions.hex_32.hex_46.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharactersFactTer
import Definitions.hex_dd.hex_44.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OneLetterGaussSharpTranslateHolds
import Definitions.hex_d2.hex_0b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitDeterminantRoot_DetMemOfEntries
import Definitions.hex_b7.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitDeterminantRoot_NormLeOneOfRoot
import Definitions.hex_4b.hex_f8.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ChoiceOfModulusAndDiscriminant
import Definitions.hex_80.hex_22.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_KappaSelfDualFourthPowerLattice
import Theorems.hex_ee.hex_50.Thm_Formalism_L2_KerInert_Kap_kappa_K1_hypothesis
import Theorems.hex_93.hex_c4.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_half
import Theorems.hex_f3.hex_a8.Thm_Formalism_L2_Th1_Top_local_kappa_shape_holds
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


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
open NumberField Formalism.BasicNotions Classical
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.Kap
open Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Th1.H Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
open Formalism.L2.Th1.F (cmTheta)
namespace Formalism.L2.KerInert.Kap
theorem _root_.solution : FirstKernelThetaInert := by
  intro D cc δ B hcc hδ a₀ b₀ c₀ ha hd lam hlam hcm hB l _ h5 hj ι
  obtain ⟨g, e, hS, hidx, he, hmem, ht⟩ := kappa_K1_hypothesis D cc δ B hcc hδ a₀ b₀ c₀ ha hd lam hlam hcm hB l h5 hj ι
  refine ⟨g, hS, hidx, fun g2 g3 ε s2 hN hg2 hg3 hD hε hth t N hN0 hlN hNt σ γ B' hF => ?_⟩
  exact Formalism.L2.Th1.Top.local_kappa_shape_holds l h5 B.L ι g2 g3 ε s2 hN hg2 hg3 hD hε hth B.ω₀ hS.per hS.half D.what₂.Tau
    (hOne B.L D.what₂.Tau) B.lamM _ _ g hS hidx e he.le B.thMM hmem ht t N hN0 hlN hNt σ γ B' hF
end Formalism.L2.KerInert.Kap
