-- Prove2me | Theorems.hex_1c.hex_89.Thm_Formalism_L2_SG_AmpOrbPf_BM_ampOrb0
-- name    : Formalism.L2.SG.AmpOrbPf.BM.ampOrb0
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T14:41:58.250693+00:00
-- url     : https://prove2.me/theorems/1c8983d8-5715-5791-a299-788e68555270
-- title:
--   BM: amp Orb0
-- statement:
--   The BM construction uses the amp Orb0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/LocalBesselUniqueness/BesselModels/AmplitudeOrbitalIntegral.lean#L278-L280
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/LocalBesselUniqueness/BesselModels/AmplitudeOrbitalIntegral.lean#L278-L280

import Definitions.hex_19.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_WeightedGaugeFactors_FactsDS
import Definitions.hex_c0.hex_bc.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_Inputs
import Definitions.hex_b0.hex_4a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_AmpOrbCoef
import Definitions.hex_5b.hex_d9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_MomSchurD
import Definitions.hex_27.hex_55.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_SmoothIrredBK
import Definitions.hex_84.hex_7a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_RowsFinalAmpRoot
import Definitions.hex_0b.hex_25.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_RowsFinalBetaInf
import Definitions.hex_22.hex_d1.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_AmplitudeOrbitalIntegral
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_d3.hex_e7.Thm_Formalism_L2_SG_AmpOrbClosed_ampOrb0
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.dupNamespace false
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal NNReal
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.AmpOrbPf Formalism.L2.SG.AmpOrbPf.BM
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.L2.SG.AmpOrbPf

theorem Formalism.L2.SG.AmpOrbPf.BM.ampOrb0 (hJ : CompanionTheory.Lime.BM.UniqGap) (hKD : Formalism.MainNotions.S.Pv.AmpDD.KDense) (D : D7) (large₂ : SizeData₂ D)
    (C' Cl Cg cb Cu cT CT C0 : ℝ) (hCl : 1000 ≤ Cl) : Formalism.MainNotions.S.Pv.LemmaJ.AmpOrb D large₂ C' Cl Cg cb Cu cT CT C0 0 := by sorry
