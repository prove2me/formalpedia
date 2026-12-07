-- Prove2me | Theorems.hex_15.hex_4b.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Fth_exists_test_d86f9d18bf6a
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Fth_exists_test_d86f9d18bf6a
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:30:01.015933+00:00
-- url     : https://prove2.me/theorems/154bcec5-9006-5f74-b094-e8092d1224c3
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  One V Fth exists test d86f9d18bf6a: P2 M Global Theory Companion Theory Hypotheses  One V Fth exists test d86f9d18bf6a
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  One V Fth exists test d86f9d18bf6a construction uses the P2 M Global Theory Companion Theory Hypotheses  One V Fth exists test d86f9d18bf6a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SelfDualTransport.lean#L23-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SelfDualTransport.lean#L23-L23

import Mathlib
import Definitions.hex_b3.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsCovolOne
import Definitions.hex_89.hex_18.Def_GroundTheory_HeightsAndTheta_Theta_AdelicFourier
import Definitions.hex_71.hex_4c.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TraceGramDetNeZero
import Definitions.hex_4d.hex_a3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ExistsEqAdelicCharMul
import Definitions.hex_2a.hex_f2.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CoordinateHomeomorphRankOneTuples
import Definitions.hex_b1.hex_be.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_InfiniteComponentCoordinatesAction
import Definitions.hex_ac.hex_6b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CoordinateBijectionTraceForm
import Definitions.hex_dc.hex_50.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_TupOfCv
import Definitions.hex_f0.hex_76.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsSchwartzBruhatCompactSupportNonzeroStatement
import Definitions.hex_e0.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SelfDualTransport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.OneV GlobalTheory.CompanionTheory.Hypotheses₂.OneV.Fth
open NumberField IsDedekindDomain MeasureTheory
open GroundTheory.Global GroundTheory.Automorphic.GJMatrix GroundTheory.Heights₂.Theta
open scoped TensorProduct ENNReal Matrix NumberField.AdeleRing
variable {F : Type} [Field F] [NumberField F] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Fth_exists_test_d86f9d18bf6a : ∃ f ∈ schwartzBruhatPi F ι, HasCompactSupport f ∧ f 0 ≠ 0 := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«OneV».«Fth».«exists_test» := P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Fth_exists_test_d86f9d18bf6a
