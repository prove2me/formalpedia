-- Prove2me | Theorems.hex_3d.hex_d9.Thm_GlobalTheory_CompanionTheory_SplitBound_nsg_one
-- name    : GlobalTheory.CompanionTheory.SplitBound.nsg_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:59:44.009485+00:00
-- url     : https://prove2.me/theorems/3dd96f95-a275-517a-baaa-0714dfe8c30e
-- title:
--   Split Bound: nsg one
-- statement:
--   The Split Bound construction uses the nsg one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SplitWhittakerBoundHypothesis.lean#L23-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SplitWhittakerBoundHypothesis.lean#L23-L26

import Mathlib
import Definitions.hex_44.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WSteps
import Definitions.hex_38.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitInducedRepresentationHypothesis
import Definitions.hex_81.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitSmoothnessHypothesis
import Definitions.hex_15.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableModulusPowOnBoundedUnits
import Definitions.hex_fa.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitWhittakerBoundHypothesis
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SplitBound
open scoped Pointwise
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.SplitBound.nsg_one : nsg (F × F) (1 : F) = 1 := by sorry
