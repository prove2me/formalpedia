-- Prove2me | Theorems.hex_15.hex_bd.Thm_P2M_GlobalTheory_CompanionTheory_SplitPi_det_mul__d5e8bbddcaf0
-- name    : P2M_GlobalTheory_CompanionTheory_SplitPi_det_mul__d5e8bbddcaf0
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:31:56.078161+00:00
-- url     : https://prove2.me/theorems/15bdc39f-c1bb-543e-afaf-c5423738b2a4
-- title:
--   P2 M Global Theory Companion Theory Split Pi det mul  d5e8bbddcaf0: P2 M Global Theory Companion Theory Split Pi det mul  d5e8bbddcaf0
-- statement:
--   The P2 M Global Theory Companion Theory Split Pi det mul  d5e8bbddcaf0 construction uses the P2 M Global Theory Companion Theory Split Pi det mul  d5e8bbddcaf0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SplitInducedRepresentationHypothesis.lean#L105-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SplitInducedRepresentationHypothesis.lean#L105-L106

import Mathlib
import Definitions.hex_44.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WSteps
import Definitions.hex_b4.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitRepresentationHypothesis
import Definitions.hex_38.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitInducedRepresentationHypothesis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SplitPi
open GlobalTheory.CompanionTheory.SplitRep
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F]

theorem P2M_GlobalTheory_CompanionTheory_SplitPi_det_mul__d5e8bbddcaf0 (g h : GL (Fin 2) F) : ((g * h).val).det = (g.val).det * (h.val).det := by sorry

alias «GlobalTheory».«CompanionTheory».«SplitPi».«det_mul'» := P2M_GlobalTheory_CompanionTheory_SplitPi_det_mul__d5e8bbddcaf0
