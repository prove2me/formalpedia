-- Prove2me | Theorems.hex_05.hex_e2.Thm_GlobalTheory_bigCell_vector_aestronglyMeasurable
-- name    : GlobalTheory.bigCell_vector_aestronglyMeasurable
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:52:17.142787+00:00
-- url     : https://prove2.me/theorems/05e24c78-adc4-5a14-8f6a-c65e0c024233
-- title:
--   Global Theory: big Cell vector aestrongly Measurable
-- statement:
--   The Global Theory construction uses the big Cell vector aestrongly Measurable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/BigCellVectorAestronglyMeasurable.lean#L13-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/BigCellVectorAestronglyMeasurable.lean#L13-L48

import Mathlib
import Definitions.hex_06.hex_97.Def_Formalism_HermitianCurvature_StatementTBB
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_4f.hex_94.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheoremPIntegralOfPlaces
import Definitions.hex_d1.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsContinuousFrameSectionStatement
import Definitions.hex_74.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselBigCellPointVectorEqBesselStatement
import Definitions.hex_e0.hex_69.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_AestronglyMeasurableBesselFunctionContinuousFamiStatement
import Definitions.hex_eb.hex_09.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BigCellVectorAestronglyMeasurable
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Filter Topology MeasureTheory
open GlobalTheory

theorem GlobalTheory.bigCell_vector_aestronglyMeasurable :
    ∀ (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
      [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (P : M.Par) (p : KB.Pl P Wp Wq)
      (H : B.Mat P.k P.r → (Wq →L[ℂ] Wp)), ContinuousOn H (B.GPos p.T.base) →
      AEStronglyMeasurable (fun c : Fin (P.r + 1) → ℂ => p.V H (TBB.bigPt P.r c)) volume := by sorry
