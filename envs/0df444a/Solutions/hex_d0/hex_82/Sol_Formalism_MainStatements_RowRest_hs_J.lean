-- Prove2me | solution 1 for Formalism.MainStatements.RowRest.hs_J
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T07:04:50.156585+00:00
-- url     : https://prove2.me/submissions/9a19c6fb-bf8d-4870-ae50-149f64b64052

import Definitions.hex_01.hex_d0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AmpWinGlob
import Definitions.hex_2f.hex_7b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocJEqMeas
import Definitions.hex_95.hex_97.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RelPtR
import Definitions.hex_08.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_HsNormSqEqHilbertSchmidtSq
import Definitions.hex_d0.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierEnergyNF
import Definitions.hex_3a.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierEnergyCV
import Definitions.hex_99.hex_81.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierEnergyKM
import Definitions.hex_32.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierEnergyPfLocSec
import Definitions.hex_af.hex_cc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierEnergyConst
import Definitions.hex_4b.hex_5e.Def_Formalism_HermitianCurvature_StatementPN
import Definitions.hex_86.hex_89.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellHermitian
import Definitions.hex_ae.hex_64.Def_CompanionTheory_AutomorphicTheory_UniformLocalFormulas_HilbertSchmidtDiagonalInvariant
import Theorems.hex_8d.hex_b3.Thm_Formalism_MainStatements_RowRest_muG_smap
import Theorems.hex_6f.hex_a1.Thm_Formalism_FourierDecayAlt_P_Dx3_integrand_aesm
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_c2.hex_45.Thm_Formalism_L2_SG_Pf_LTL_hsNormSq_smul
import Theorems.hex_f4.hex_63.Thm_Formalism_L2_SG_Pf_LocJEq_integrand_aesm
import Theorems.hex_ce.hex_23.Thm_Formalism_L2_SG_Pf_LocJEq_locJ_map_eq
import Theorems.hex_5a.hex_05.Thm_Formalism_L2_SG_Pf_OOCoreHilbertSchmidt_hsNormSq_eq_hilbertSchmidt_sq
import Theorems.hex_37.hex_27.Thm_Formalism_MainNotions_BesselShellMomentBounds_hsNormSq_smul
import Theorems.hex_41.hex_df.Thm_Formalism_MainNotions_BigCellDensity_hsNormSq_smul
import Theorems.hex_64.hex_d6.Thm_Formalism_MainNotions_SchurRelationsDiscreteSeries_hsNormSq_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf Formalism.L2.SG.RealObj
  Formalism.L2.SG.RealObj.EnergyCut Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocJEq Formalism.L2.SG.Pf.Carrier
open Formalism Formalism.MainStatements Formalism.MainStatements.RowRest
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D} {θ : ℝ} (C : Choice X θ)
namespace Formalism.MainStatements.RowRest
theorem _root_.solution (hB : WuBessel C) (u u' : D.what₂.Word) (τ : D.what₂.Tau) (γ : Formalism.REAL.UJ (X.B.I.ε (vOf X τ))) :
    hsNormSq ((locS hB u u' τ).J (muGB X (C.Q τ) (C.Qi τ) τ) (trG (C.Q τ) (C.Qi τ) γ)) =
      AmpWin.kap u u' C hB τ * hs2 (JvX X u u' (vOf X τ) γ) := by
  rw [← muG_smap C τ γ, locJ_map_eq C hB u u' τ γ _ (integrand_aesm C hB u u' τ γ _),
    ← OOCoreHilbertSchmidt.hsNormSq_eq_hilbertSchmidt_sq]
  exact LTL.hsNormSq_smul _ _
end Formalism.MainStatements.RowRest
