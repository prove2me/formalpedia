-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_gPos_lowT_af9c5566d8d4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T18:30:16.643851+00:00
-- url     : https://prove2.me/submissions/8ef8f875-b282-42ea-bbe9-ccff20dc401e

import Definitions.hex_d4.hex_8b.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevF
import Definitions.hex_90.hex_0d.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_DataForm
import Definitions.hex_ba.hex_3d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevG

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.L2.G.Model Formalism.MainNotions.G.LatticeSystems
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  [CharZero Kf] (P : Places p O Kf)
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution (v : Fin P.nV) (s : Fin (P.n' v)) (A : Matrix (Fin (P.m + 1)) (Fin (P.m + 1)) (P.Qq v))
    (hA : LowT A) : LowT (P.gPos v s A) := fun i j hij => by
  show P.ι v ((P.σ v ^ s.val) (A i j)) = 0
  rw [hA i j hij, map_zero, map_zero]
end Formalism.BasicNotions.Examples₂.NZ
