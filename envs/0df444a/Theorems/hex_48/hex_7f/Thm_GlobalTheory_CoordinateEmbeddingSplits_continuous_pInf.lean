-- Prove2me | Theorems.hex_48.hex_7f.Thm_GlobalTheory_CoordinateEmbeddingSplits_continuous_pInf
-- name    : GlobalTheory.CoordinateEmbeddingSplits.continuous_pInf
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:35:45.876142+00:00
-- url     : https://prove2.me/theorems/487f9893-61dd-568a-86b0-0256ce9d9aef
-- title:
--   Coordinate Embedding Splits: continuous p Inf
-- statement:
--   The Coordinate Embedding Splits construction uses the continuous p Inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ContinuousOfMem.lean#L88-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ContinuousOfMem.lean#L88-L92

import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_10.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContinuousOfMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.UnitaryBC
open GlobalTheory GlobalTheory.CoordinateEmbeddingSplits
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem GlobalTheory.CoordinateEmbeddingSplits.continuous_pInf : Continuous (pInf E) := by sorry
