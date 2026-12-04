-- Prove2me | solution 1 for Formalism.L2.SG.Pf.SzHypFam.midVolumeChain_of_standingHypotheses
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:47:06.065411+00:00
-- url     : https://prove2.me/submissions/17017eee-953d-4711-b729-7ac626a44d34

import Mathlib
import Definitions.hex_00.hex_71.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_SzHypFD
import Definitions.hex_22.hex_78.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_SzHypOf
import Definitions.hex_f5.hex_5b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyCriticalLevelLowerBound
import Definitions.hex_ea.hex_05.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_DegreeRatioFormulaStatement
import Definitions.hex_eb.hex_f6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CriticalLevelLowOfRefined
import Definitions.hex_5d.hex_70.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_MinkowskiDividesFactorialOfBound
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Definitions.hex_b8.hex_6c.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_SiegelMassRatioOfLI
import Definitions.hex_44.hex_e5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_SzHypFam
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_a8.hex_df.Thm_Formalism_L2_SG_Pf_BunEx_Unip_exp
import Theorems.hex_2f.hex_c3.Thm_Formalism_L2_SG_Pf_SzHypFD_vv_eq_vand
import Theorems.hex_f4.hex_c2.Thm_Formalism_MainNotions_BridgeLemma_one_le_L
import Theorems.hex_04.hex_5f.Thm_Formalism_MainNotions_BridgeLemma_szh_anti
import Theorems.hex_73.hex_b5.Thm_Formalism_MainNotions_BridgeLemma_szh_vand_nonneg
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.FourierDecayAlt Finset
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.SzHypFam
variable [Fact Formalism.L2.SG.Pf.SzHypFD.DsigHC]
namespace Formalism.L2.SG.Pf.SzHypFam
theorem _root_.solution {D : D7} {large₂ : SizeData₂ D} {C' Cl Cg cb Cu cT CT ep0 CV : ℝ} (hT : Ties D)
    (hH : StandingHypotheses D large₂ C' Cl Cg cb Cu cT CT) (hCL : 1 ≤ Cl * large₂.sc.L) (he : 0 ≤ ep0) (hCV : 0 ≤ CV) :
    LocalBesselAndTopKernel.MidVolumeChain D large₂ ep0 CV := by
  intro τ
  rw [Formalism.L2.SG.Pf.SzHypFD.vv_eq_vand hT hH hCL τ]
  have h0 : 0 ≤ vand (lamSH D.R (D.hc τ)) := Formalism.MainNotions.BridgeLemma.szh_vand_nonneg _ (Formalism.MainNotions.BridgeLemma.szh_anti hH τ)
  have hL := Formalism.MainNotions.BridgeLemma.one_le_L large₂
  have hx : 0 ≤ CV * D.R.k * D.R.m * large₂.sc.L := by positivity
  have h1 : 1 ≤ Real.exp (CV * D.R.k * D.R.m * large₂.sc.L) := Real.one_le_exp hx
  constructor
  · nlinarith
  · nlinarith
end Formalism.L2.SG.Pf.SzHypFam
