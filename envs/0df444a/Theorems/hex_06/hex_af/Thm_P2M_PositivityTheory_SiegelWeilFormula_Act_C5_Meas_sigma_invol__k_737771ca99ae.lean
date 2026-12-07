-- Prove2me | Theorems.hex_06.hex_af.Thm_P2M_PositivityTheory_SiegelWeilFormula_Act_C5_Meas_sigma_invol__k_737771ca99ae
-- name    : P2M_PositivityTheory_SiegelWeilFormula_Act_C5_Meas_sigma_invol__k_737771ca99ae
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:44:35.085742+00:00
-- url     : https://prove2.me/theorems/06afe2e6-2913-5540-bd8b-cee821964e6f
-- title:
--   P2 M Positivity Theory Siegel Weil Formula Act C5 Meas sigma invol  k 737771ca99ae: P2 M Positivity Theory Siegel Weil Formula Act C5 Meas sigma invol  k 737771ca99ae
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula Act C5 Meas sigma invol  k 737771ca99ae construction uses the P2 M Positivity Theory Siegel Weil Formula Act C5 Meas sigma invol  k 737771ca99ae property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/ThetaKernels/ExistsNeSigmaK.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/ThetaKernels/ExistsNeSigmaK.lean#L14-L17

import Definitions.hex_ee.hex_17.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_LinearFormAdelic
import Definitions.hex_98.hex_4e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_SplitStab
import Definitions.hex_28.hex_ef.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_IsLatRepL
import Definitions.hex_c3.hex_cd.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_ExistsNeSigmaK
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
open scoped TensorProduct NNReal Matrix Classical ComplexOrder
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Act PositivityTheory.SiegelWeilFormula.Act.C5 PositivityTheory.SiegelWeilFormula.Act.C5.Meas
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem P2M_PositivityTheory_SiegelWeilFormula_Act_C5_Meas_sigma_invol__k_737771ca99ae {B : Base F E} (hB : _root_.UpperTheory.TP.W.GoodK σ B) (x : E) : σ (σ x) = x := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«Act».«C5».«Meas».«sigma_invol'_k» := P2M_PositivityTheory_SiegelWeilFormula_Act_C5_Meas_sigma_invol__k_737771ca99ae
