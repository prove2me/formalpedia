-- Prove2me | solution 3 for Formalism.MainNotions.G.GLWeightTheory.adjointEndAction_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:41:56.014237+00:00
-- url     : https://prove2.me/submissions/55ef6019-6d50-4f7a-b440-2647d90d8d3f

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
theorem solution (E : GLOps n (KK O) V) (a b : Fin n) (f : Module.End (KK O) V) :
    adjointEndAction E a b f = E a b * f - f * E a b := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold adjointEndAction; first | rfl | simp_all | ring | omega | grind | aesop)
