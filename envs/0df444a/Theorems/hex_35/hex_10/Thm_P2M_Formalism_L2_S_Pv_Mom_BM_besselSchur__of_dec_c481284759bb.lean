-- Prove2me | Theorems.hex_35.hex_10.Thm_P2M_Formalism_L2_S_Pv_Mom_BM_besselSchur__of_dec_c481284759bb
-- name    : P2M_Formalism_L2_S_Pv_Mom_BM_besselSchur__of_dec_c481284759bb
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T14:40:54.975871+00:00
-- url     : https://prove2.me/theorems/3510056b-baad-5a5b-9ce3-1c34359f36a9
-- title:
--   P2 M Formalism L2 S Pv Mom BM bessel Schur  of dec c481284759bb: P2 M Formalism L2 S Pv Mom BM bessel Schur  of dec c481284759bb
-- statement:
--   The P2 M Formalism L2 S Pv Mom BM bessel Schur  of dec c481284759bb construction uses the P2 M Formalism L2 S Pv Mom BM bessel Schur  of dec c481284759bb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/LocalBesselUniqueness/BesselModels/BesselSchurOfDec.lean#L22-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/LocalBesselUniqueness/BesselModels/BesselSchurOfDec.lean#L22-L174

import Definitions.hex_19.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_WeightedGaugeFactors_FactsDS
import Definitions.hex_c0.hex_bc.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_Inputs
import Definitions.hex_5b.hex_d9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_MomSchurD
import Definitions.hex_52.hex_15.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_BesselSplitLargeGapOfBesselBranching
import Definitions.hex_cc.hex_63.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_SmoothIrreducibility_SmoothVectorsIrreducible
import Definitions.hex_43.hex_86.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_BesselSchurOfDec
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb
import Theorems.hex_86.hex_f3.Thm_P2M_Formalism_L2_S_Pv_Mom_besselSchur__of_dec_8612b0796c5c

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
open Matrix MeasureTheory
open scoped InnerProductSpace ENNReal
noncomputable section
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.Pv Formalism.L2.S.Pv.Mom
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Bridge Formalism.MainNotions.CayleySignature Formalism.L2.SG.BesselSplit
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.S.Pv.Mom.BM

theorem P2M_Formalism_L2_S_Pv_Mom_BM_besselSchur__of_dec_c481284759bb (hJ : CompanionTheory.Lime.BM.UniqGap) (hI : CompanionTheory.D.Upq.BesselFunctionalConstruction.Inputs) (hAt : CompanionTheory.Lime.BM.AtFormAdmOne)
    (hBP : CompanionTheory.Lime.BM.BesselSplitLargeGap) (hSI : Formalism.L2.SG.BesselSplit.SmoothIrred)
    (D : D7) (large₂ : SizeData₂ D) (C' Cl Cg cb Cu cT CT C0 Cn : ℝ)
    (hT : Cnt.Hyp0 D large₂ C' Cl Cg cb Cu cT CT C0 → ParamTieG D Cn) :
    Formalism.MainNotions.S.Pv.Mom.BesselSchur' D large₂ C' Cl Cg cb Cu cT CT C0 Cn := by sorry

alias «Formalism».«L2».«S».«Pv».«Mom».«BM».«besselSchur'_of_dec» := P2M_Formalism_L2_S_Pv_Mom_BM_besselSchur__of_dec_c481284759bb
