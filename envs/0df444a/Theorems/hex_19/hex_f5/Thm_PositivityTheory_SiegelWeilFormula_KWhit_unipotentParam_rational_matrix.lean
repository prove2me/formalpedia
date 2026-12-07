-- Prove2me | Theorems.hex_19.hex_f5.Thm_PositivityTheory_SiegelWeilFormula_KWhit_unipotentParam_rational_matrix
-- name    : PositivityTheory.SiegelWeilFormula.KWhit.unipotentParam_rational_matrix
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T02:11:33.729628+00:00
-- url     : https://prove2.me/theorems/19f5b3f6-dcb1-5dd8-a813-109efd2e398e
-- title:
--   KWhit: unipotent Param rational matrix
-- statement:
--   The KWhit construction uses the unipotent Param rational matrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/ThetaKernels/UnipotentParamRationalMatrix.lean#L52-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/ThetaKernels/UnipotentParamRationalMatrix.lean#L52-L71

import Definitions.hex_49.hex_fc.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerCovolume_ExistsRationalMatrixUnipotent
import Definitions.hex_98.hex_4e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_SplitStab
import Definitions.hex_28.hex_ef.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_IsLatRepL
import Definitions.hex_d2.hex_79.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_SiegelWeilDatumProperties
import Definitions.hex_ab.hex_a3.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_FrameSignEqInvolutionScalar
import Definitions.hex_3c.hex_21.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_SiegelWeilKwhitDict
import Definitions.hex_3c.hex_cf.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_SiegelWeilKwhitRelAlg
import Definitions.hex_31.hex_fb.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_UnipotentParamRationalMatrix
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open scoped TensorProduct NNReal Matrix ComplexOrder
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KWhit
open PositivityTheory.SiegelWeilFormula
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem PositivityTheory.SiegelWeilFormula.KWhit.unipotentParam_rational_matrix (d : _root_.PositivityTheory.SiegelWeilFormula.SD_k σ) (T : nF σ d.Y d.b) : ∃ T₀ : Matrix (Fin d.n) (Fin d.n) E, T.1.1 = incM F T₀ := by sorry
