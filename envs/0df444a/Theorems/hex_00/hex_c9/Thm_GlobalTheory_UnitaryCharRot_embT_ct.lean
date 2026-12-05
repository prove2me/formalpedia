-- Prove2me | Theorems.hex_00.hex_c9.Thm_GlobalTheory_UnitaryCharRot_embT_ct
-- name    : GlobalTheory.UnitaryCharRot.embT_ct
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:48:40.582479+00:00
-- url     : https://prove2.me/theorems/00c969c2-db06-588d-a15d-ccc7b4bcbd8f
-- title:
--   Unitary Char Rot: emb T ct
-- statement:
--   The Unitary Char Rot construction uses the emb T ct property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IndefiniteUnitaryCharacterEqOneCayleyRotation.lean#L111-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IndefiniteUnitaryCharacterEqOneCayleyRotation.lean#L111-L112

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_d6.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndefiniteUnitaryCharacterEqOneCayleyRotation
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open Formalism.BasicNotions.TH
noncomputable section
open GlobalTheory GlobalTheory.UnitaryCharRot
open Complex
variable {R S : ℕ}
variable (i0 : Fin R) (j0 : Fin S)

theorem GlobalTheory.UnitaryCharRot.embT_ct : ((emb i0 j0)ᵀ)ᴴ = emb i0 j0 := by sorry
