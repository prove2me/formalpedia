-- Prove2me | Theorems.hex_1b.hex_b2.Thm_P2M_PositivityTheory_ThKEst_Sq_finrank_pos__6b71badef80b
-- name    : P2M_PositivityTheory_ThKEst_Sq_finrank_pos__6b71badef80b
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:48:51.651553+00:00
-- url     : https://prove2.me/theorems/1bb228e6-488f-5f35-8e7c-c619335bcf2a
-- title:
--   P2 M Positivity Theory Th KEst Sq finrank pos  6b71badef80b: P2 M Positivity Theory Th KEst Sq finrank pos  6b71badef80b
-- statement:
--   The P2 M Positivity Theory Th KEst Sq finrank pos  6b71badef80b construction uses the P2 M Positivity Theory Th KEst Sq finrank pos  6b71badef80b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/InitialPairs/SquareIntegrableOfLatticeTorus.lean#L131-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/InitialPairs/SquareIntegrableOfLatticeTorus.lean#L131-L132

import Definitions.hex_8e.hex_dc.Def_Development_WeilBound_ThetaLifts_FrameEstimates_InitialPairs_SquareIntegrableIntegralHolds
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_b4.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantFinprodSchwartzBruhatFiniteAdel
import Definitions.hex_52.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCompactSupportFinprodSchwartzBruhatFiniteAdel
import Definitions.hex_4d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorPureTensorComponentAtPlace
import Definitions.hex_32.hex_7c.Def_Development_WeilBound_ThetaLifts_FrameEstimates_InitialPairs_SquareIntegrableOfLatticeTorus
import Theorems.hex_b5.hex_e4.Thm_P2M_Formalism_BranchingDeterminantCap_OrthogonalSumAlt_finrank_pos__df67f6332271
import Theorems.hex_1f.hex_bc.Thm_P2M_Formalism_LFunctionChainParameters_slopeLatticeData_finrank_pos__952bcff0eee0
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKEst PositivityTheory.ThKEst.Sq
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKEst
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n d : ℕ} {X : Spc F E n} {W : Spc F E d}

theorem P2M_PositivityTheory_ThKEst_Sq_finrank_pos__6b71badef80b (E : Type) [Field E] [NumberField E] : (0 : ℝ) < Module.finrank ℚ E := by sorry

alias «PositivityTheory».«ThKEst».«Sq».«finrank_pos'» := P2M_PositivityTheory_ThKEst_Sq_finrank_pos__6b71badef80b
