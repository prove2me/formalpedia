-- Prove2me | Theorems.hex_24.hex_84.Thm_P2M_PositivityTheory_ThKW_NormModulusHeisenberg_mfac_pos__65c50f66f5fb
-- name    : P2M_PositivityTheory_ThKW_NormModulusHeisenberg_mfac_pos__65c50f66f5fb
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-09T00:09:26.100575+00:00
-- url     : https://prove2.me/theorems/2484c7bf-ab7e-5cb1-89df-a7eda1453916
-- title:
--   P2 M Positivity Theory Th KW Norm Modulus Heisenberg mfac pos  65c50f66f5fb: P2 M Positivity Theory Th KW Norm Modulus Heisenberg mfac pos  65c50f66f5fb
-- statement:
--   The P2 M Positivity Theory Th KW Norm Modulus Heisenberg mfac pos  65c50f66f5fb construction uses the P2 M Positivity Theory Th KW Norm Modulus Heisenberg mfac pos  65c50f66f5fb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/MfacInvMul.lean#L41-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/MfacInvMul.lean#L41-L48

import Mathlib
import Definitions.hex_d3.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReindexDblIncM
import Definitions.hex_4e.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrInt
import Definitions.hex_db.hex_65.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_Mfac
import Definitions.hex_8b.hex_b2.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_DCdE
import Definitions.hex_85.hex_1a.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_DiagonalLagrangianIntegralSiegelParabolicTransfoAlt
import Definitions.hex_e2.hex_23.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_UnitCoef
import Definitions.hex_aa.hex_d9.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_IntegralMul
import Definitions.hex_89.hex_be.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_PrSingle
import Definitions.hex_24.hex_ee.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_MfacInvMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF
noncomputable section
open PositivityTheory PositivityTheory.ThKW PositivityTheory.ThKW.NormModulusHeisenberg
open PositivityTheory.ThKW.ModulusFactorDefinition PositivityTheory.ThKW.ModulusDerivativeNormalisation
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem P2M_PositivityTheory_ThKW_NormModulusHeisenberg_mfac_pos__65c50f66f5fb {nT : ℕ} (nS : ℕ) (t : GL (Fin nT) (AF F ⊗[F] E)) : 0 < mfac F E nS t := by sorry

alias «PositivityTheory».«ThKW».«NormModulusHeisenberg».«mfac_pos'» := P2M_PositivityTheory_ThKW_NormModulusHeisenberg_mfac_pos__65c50f66f5fb
