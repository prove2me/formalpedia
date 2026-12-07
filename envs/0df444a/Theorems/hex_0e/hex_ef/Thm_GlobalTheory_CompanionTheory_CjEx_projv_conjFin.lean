-- Prove2me | Theorems.hex_0e.hex_ef.Thm_GlobalTheory_CompanionTheory_CjEx_projv_conjFin
-- name    : GlobalTheory.CompanionTheory.CjEx.projv_conjFin
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:39:16.427646+00:00
-- url     : https://prove2.me/theorems/0eef060f-2507-5fb1-a38e-3ef4719cd825
-- title:
--   Cj Ex: projv conj Fin
-- statement:
--   The Cj Ex construction uses the projv conj Fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteConjugacyExists.lean#L27-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteConjugacyExists.lean#L27-L29

import Mathlib
import Definitions.hex_12.hex_a9.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_EulerFactorLevels_LocCompareSplit
import Definitions.hex_a9.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousRetractionOntoUnitaryLocalPoints
import Definitions.hex_3e.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteConjugacyExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CjEx
open PositivityTheory.Rg.BcB.G8.Fin
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.CompanionTheory.CjEx.projv_conjFin (v : PlF E) (x : Af E) :
    projv v (conjFin (IsCMField.complexConj E).toRingEquiv x) = cj v (projv v x) := by sorry
