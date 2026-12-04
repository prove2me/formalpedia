-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcReal.JX.cont_dlt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T02:14:40.806656+00:00
-- url     : https://prove2.me/submissions/cf14c115-02fc-4492-87b2-b8b52a982741

import Mathlib
import Definitions.hex_cc.hex_6c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXKS
import Definitions.hex_5f.hex_48.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXKL
import Theorems.hex_e8.hex_6a.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_add
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_e0.hex_d0.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_add
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_e0.hex_c6.Thm_Formalism_MainNotions_InterlacingSignCuts_IsPolyG_add
import Theorems.hex_82.hex_76.Thm_Formalism_MainNotions_InterlacingSignCuts_PSDK_add
import Theorems.hex_f5.hex_1e.Thm_Formalism_MainNotions_LevelRaisingOperators_CommF_add
import Theorems.hex_09.hex_11.Thm_Formalism_MainNotions_LevelRaisingOperators_Rep_add
import Theorems.hex_a5.hex_ad.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InLieN_add
import Theorems.hex_38.hex_65.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_add
import Theorems.hex_55.hex_7d.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdHom_comp_e56caf253ac3
import Theorems.hex_a8.hex_91.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdNice_comp_05c907947cd1
import Theorems.hex_f2.hex_83.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdPin_comp_f04e52f7cbd6
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
import Theorems.hex_51.hex_c5.Thm_WlocSk_NB_continuous_cE
import Theorems.hex_be.hex_02.Thm_WlocSk_NB_continuous_cF


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix NumberField Formalism.BasicNotions
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcReal Formalism.L2.SG.Pf.NcReal.JX
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.L2.SG.Pf.WFL Formalism.L2.SG.Pf
  Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates Formalism.L2.SG.RealObj.InfCut
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {r k : ℕ}
namespace Formalism.L2.SG.Pf.NcReal.JX
theorem _root_.solution : Continuous fun mc : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ × (WlocSk.NB.CI k r → ℂ) =>
    WlocSk.NB.dlt mc.1 mc.2 := by
  have hent : ∀ i j : Fin (2 * r + k + 1), Continuous fun mc : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ ×
      (WlocSk.NB.CI k r → ℂ) => mc.1 i j := fun i j =>
    (continuous_apply j).comp ((continuous_apply i).comp continuous_fst)
  have hbB : Continuous fun mc : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ × (WlocSk.NB.CI k r → ℂ) =>
      WlocSk.NB.bB mc.1 := continuous_pi fun a => continuous_pi fun j => hent _ _
  have hbC : Continuous fun mc : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ × (WlocSk.NB.CI k r → ℂ) =>
      WlocSk.NB.bC mc.1 := continuous_pi fun a => continuous_pi fun j => hent _ _
  have hbF : Continuous fun mc : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ × (WlocSk.NB.CI k r → ℂ) =>
      WlocSk.NB.bF mc.1 := continuous_pi fun a => continuous_pi fun j => hent _ _
  have hcE := WlocSk.NB.continuous_cE.comp (continuous_snd (X := Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ)
    (Y := WlocSk.NB.CI k r → ℂ))
  have hcF := WlocSk.NB.continuous_cF.comp (continuous_snd (X := Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ)
    (Y := WlocSk.NB.CI k r → ℂ))
  unfold WlocSk.NB.dlt
  exact hcF.matrix_conjTranspose.matrix_mul (hbF.matrix_conjTranspose.matrix_mul
    ((hbB.matrix_mul hcE).add (hbC.matrix_mul hcF)))
end Formalism.L2.SG.Pf.NcReal.JX
