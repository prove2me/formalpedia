-- Prove2me | solution 1 for Formalism.IndefR.Seed.FrmC.gl_cast_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:33:59.622766+00:00
-- url     : https://prove2.me/submissions/839c4136-d6a5-4cd3-b8ff-941fbdef0cc4

import Definitions.hex_cb.hex_49.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_NormalisedAdaptedVectorZero
import Definitions.hex_6f.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RankRecordRowDimensionZero
import Definitions.hex_11.hex_6e.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_FramesExistOfDiagonalTypePlaces

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mi
open IsDedekindDomain NumberField
open Formalism Formalism.IndefR Formalism.IndefR.Seed Formalism.IndefR.Seed.FrmC
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.IndefR.Seed.FrmC
theorem _root_.solution {D : D7} (j j' : ℕ) (hj : j' = j) (g : GL (Fin (D.sp.Y j').rank) (EAf D))
    (hT : GL (Fin (D.sp.Y j').rank) (EAf D) = GL (Fin (D.sp.Y j).rank) (EAf D)) (r c : Fin (D.sp.Y j).rank) :
    (hT ▸ g : GL (Fin (D.sp.Y j).rank) (EAf D)).val r c =
      g.val ⟨r.val, by subst hj; exact r.isLt⟩ ⟨c.val, by subst hj; exact c.isLt⟩ := by
  subst hj
  rfl
end Formalism.IndefR.Seed.FrmC
