-- Prove2me | Theorems.hex_1a.hex_43.Thm_GlobalTheory_T_siegel_haar_integrable_basis
-- name    : GlobalTheory.T.siegel_haar_integrable_basis
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:03:09.406235+00:00
-- url     : https://prove2.me/theorems/1a43eeb5-d761-5626-9e7c-9fd160c36ef2
-- title:
--   T: siegel haar integrable basis
-- statement:
--   The T construction uses the siegel haar integrable basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelHaarIntegrableBasisStatement.lean#L13-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelHaarIntegrableBasisStatement.lean#L13-L18

import Mathlib
import Definitions.hex_90.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelHaarIntegrableBasis
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9d.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AvgFormApply
import Definitions.hex_84.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulIncMLagP
import Definitions.hex_c5.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelHaarIntegrableBasisStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.siegel_haar_integrable_basis : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (n : ℕ)
    (f : (Fin n → AE F E) → ℂ) (μ : @Measure (Fin n → AE F E) (borel _)), GlobalTheory.SiegelAvg.IsHaarB μ →
    (∀ ν : @Measure (Fin n × Fin (Module.finrank F E) → AF F) (borel _), GlobalTheory.SiegelAvg.IsHaarB ν →
      (letI : MeasurableSpace (Fin n × Fin (Module.finrank F E) → AF F) := borel _; Integrable (fun t => f (GlobalTheory.SiegelConv.basisMap F E n t)) ν)) →
    (letI : MeasurableSpace (Fin n → AE F E) := borel _; Integrable f μ) := by sorry
