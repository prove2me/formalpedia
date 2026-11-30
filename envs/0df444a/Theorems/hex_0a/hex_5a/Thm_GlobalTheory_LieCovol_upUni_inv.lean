-- Prove2me | Theorems.hex_0a.hex_5a.Thm_GlobalTheory_LieCovol_upUni_inv
-- name    : GlobalTheory.LieCovol.upUni_inv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:31:09.23537+00:00
-- url     : https://prove2.me/theorems/0a5ad2dc-2aa0-5c91-a770-b1ca6e7f59a9
-- title:
--   Lie Covol: up Uni inv
-- statement:
--   The Lie Covol construction uses the up Uni inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GramUnipotentLieLatticeDomainVolumeBound.lean#L373-L388
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GramUnipotentLieLatticeDomainVolumeBound.lean#L373-L388

import Mathlib
import Definitions.hex_cb.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OfRoots
import Definitions.hex_a2.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramUnipotentStabilizerBruhatCellConjRoot
import Definitions.hex_84.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TranslatedLatticeAtInfinityFullCovolumeDual
import Definitions.hex_72.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramUnipotentLieLatticeDomainVolumeBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.MainNotions.S GlobalTheory.LoopV MeasureTheory
open scoped ENNReal Classical
noncomputable section
open GlobalTheory GlobalTheory.LieCovol
variable {K : Type} [Field K] {N : ℕ}

theorem GlobalTheory.LieCovol.upUni_inv {U : Matrix (Fin N) (Fin N) K} (hU : IsUpUni U) : IsUpUni U⁻¹ := by sorry
