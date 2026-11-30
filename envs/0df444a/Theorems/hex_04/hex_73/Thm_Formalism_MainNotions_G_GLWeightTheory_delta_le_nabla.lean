-- Prove2me | Theorems.hex_04.hex_73.Thm_Formalism_MainNotions_G_GLWeightTheory_delta_le_nabla
-- name    : Formalism.MainNotions.G.GLWeightTheory.delta_le_nabla
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:34:12.583482+00:00
-- url     : https://prove2.me/theorems/04730545-0db0-5af0-88ac-7fe5b589366a
-- title:
--   GLWeight Theory: delta le nabla
-- statement:
--   The GLWeight Theory construction uses the delta le nabla property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/ExistsScalarMultipleMemDelta.lean#L17-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/ExistsScalarMultipleMemDelta.lean#L17-L22

import Definitions.hex_ed.hex_36.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DeltaIntegralEnvelopingStable
import Definitions.hex_ef.hex_08.Def_Lemmata_ClearingDenominators_UmonLeUzmon
import Definitions.hex_13.hex_5f.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ExistsScalarMultipleMemDelta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
variable {n : ℕ} {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {V : Type*} [AddCommGroup V] [Module (KK O) V] [Module O V] [IsScalarTower O (KK O) V]

theorem Formalism.MainNotions.G.GLWeightTheory.delta_le_nabla {E : GLOps n (KK O) V} {lam : Fin n → ℤ} {v : V}
    (hK : v ∈ Nabla (O := O) E lam v) : Delta (O := O) E v ≤ NablaSub (O := O) E lam v := by sorry
