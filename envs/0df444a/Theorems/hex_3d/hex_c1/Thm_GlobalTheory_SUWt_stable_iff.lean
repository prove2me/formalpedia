-- Prove2me | Theorems.hex_3d.hex_c1.Thm_GlobalTheory_SUWt_stable_iff
-- name    : GlobalTheory.SUWt.stable_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:43:59.99894+00:00
-- url     : https://prove2.me/theorems/3dc10a98-7ab8-51fc-839f-ec1b0be80813
-- title:
--   SUWt: stable iff
-- statement:
--   The SUWt construction uses the stable iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/WeightsOfExtension.lean#L207-L216
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/WeightsOfExtension.lean#L207-L216

import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Definitions.hex_21.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WeightsOfExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.DSSU
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.SUWt
variable {n : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {ε : Fin n → Bool} {m : ℤ} {π' π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}

theorem GlobalTheory.SUWt.stable_iff (hn : 1 ≤ n) (he : Ext ε m π' π) (S : Submodule ℂ H) :
    Stable (Kset ε) π S ↔ Stable (KS ε) π' S := by sorry
