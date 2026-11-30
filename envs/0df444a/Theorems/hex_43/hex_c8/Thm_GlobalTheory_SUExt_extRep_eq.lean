-- Prove2me | Theorems.hex_43.hex_c8.Thm_GlobalTheory_SUExt_extRep_eq
-- name    : GlobalTheory.SUExt.extRep_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:41:53.06825+00:00
-- url     : https://prove2.me/theorems/43c8faef-6f17-59ae-bbf2-bcfa41fea6a9
-- title:
--   SUExt: ext Rep eq
-- statement:
--   The SUExt construction uses the ext Rep eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExtendSpecialUnitaryRep.lean#L70-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExtendSpecialUnitaryRep.lean#L70-L77

import Mathlib
import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Definitions.hex_b8.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryToSpecialUnitaryLocalStatement
import Definitions.hex_41.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExtendSpecialUnitaryRep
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
open GlobalTheory GlobalTheory.SUExt
variable {n : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem GlobalTheory.SUExt.extRep_eq {ε : Fin n → Bool} (hn : 1 ≤ n) (m : ℤ) (π' : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H))
    (hrep : IsURepOn (SUset ε) π')
    (hc : ∀ z : ℂ, z ^ n = 1 → ∀ v, π' (z • (1 : Matrix (Fin n) (Fin n) ℂ)) v = z ^ m • v)
    {g : Matrix (Fin n) (Fin n) ℂ} {z : ℂ} (hz : ‖z‖ = 1) (hg : z⁻¹ • g ∈ SUset ε) :
    extRep ε m π' g = z ^ m • π' (z⁻¹ • g) := by sorry
