-- Prove2me | Theorems.hex_29.hex_fc.Thm_GlobalTheory_NsubHaarCovol_exists_haar_covol_one
-- name    : GlobalTheory.NsubHaarCovol.exists_haar_covol_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:17:15.09786+00:00
-- url     : https://prove2.me/theorems/29fc16c3-7db5-58fa-b1c4-61327728683f
-- title:
--   Nsub Haar Covol: exists haar covol one
-- statement:
--   The Nsub Haar Covol construction uses the exists haar covol one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsHaarMeasureUnipotentRadicalCovolumeOne.lean#L12-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsHaarMeasureUnipotentRadicalCovolumeOne.lean#L12-L29

import Mathlib
import Definitions.hex_a8.hex_5c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_Measures
import Definitions.hex_c0.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedMeasureSplitting_T2SpaceGeneralLinearGroup
import Definitions.hex_09.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NsubCocompact
import Definitions.hex_71.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FundamentalDomainCovol
import Definitions.hex_61.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsHaarMeasureUnipotentRadicalCovolumeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures
open scoped TensorProduct ENNReal
open GlobalTheory GlobalTheory.NsubHaarCovol

theorem GlobalTheory.NsubHaarCovol.exists_haar_covol_one : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHermND σ J → ∀ (r : ℕ) (P : Frame E n r) (T : F), P.IsStd σ J T → ∃ μ : Measure (Nsub (AF F) σ J P), μ.IsHaarMeasure ∧ covol μ = 1 := by sorry
