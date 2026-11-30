-- Prove2me | Theorems.hex_47.hex_55.Thm_GlobalTheory_LoopC_FrEqv_map_frameAct
-- name    : GlobalTheory.LoopC.FrEqv.map_frameAct
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T06:37:05.259024+00:00
-- url     : https://prove2.me/theorems/47552d9a-a123-4ca2-ae8a-7e6278f59f8e
-- title:
--   Fr Eqv: map frame Act
-- statement:
--   The Fr Eqv construction uses the map frame Act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/EncardBiUnionLe.lean#L166-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/EncardBiUnionLe.lean#L166-L169

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_7d.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EncardBiUnionLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.FrEqv
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T : E}
  {Λ : Submodule (𝓞 E) S.V} {F : LFlag S r T}

theorem GlobalTheory.LoopC.FrEqv.map_frameAct {k : ℕ} (n : S.V ≃ₗ[E] S.V) (f : Fin k → S.V) (ξ : Matrix (Fin k) (Fin k) (𝓞 E)) :
    (fun a => n (frameAct f ξ a)) = frameAct (fun a => n (f a)) ξ := by sorry
