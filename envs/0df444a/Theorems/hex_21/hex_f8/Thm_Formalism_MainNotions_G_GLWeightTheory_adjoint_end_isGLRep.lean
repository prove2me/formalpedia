-- Prove2me | Theorems.hex_21.hex_f8.Thm_Formalism_MainNotions_G_GLWeightTheory_adjoint_end_isGLRep
-- name    : Formalism.MainNotions.G.GLWeightTheory.adjoint_end_isGLRep
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:33:28.711105+00:00
-- url     : https://prove2.me/theorems/21f8e2e4-ae51-46e2-aa24-8e55bd351e30
-- title:
--   GLWeight Theory: adjoint end is GLRep
-- statement:
--   The GLWeight Theory construction uses the adjoint end is GLRep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/ExistsIntegralWeightProjections.lean#L155-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/ExistsIntegralWeightProjections.lean#L155-L175

import Definitions.hex_96.hex_e4.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_GlOperatorMemIntegralEnveloping
import Definitions.hex_d7.hex_f3.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ExistsIntegralWeightProjections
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

theorem Formalism.MainNotions.G.GLWeightTheory.adjoint_end_isGLRep [CharZero (KK O)] [FiniteDimensional (KK O) V] {E : GLOps n (KK O) V} (hE : IsGLRep E) :
    IsGLRep (adjointEndAction E) := by sorry
