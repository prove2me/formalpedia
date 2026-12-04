-- Prove2me | solution 1 for Formalism.IndefR.Seed.FrmC.intAt_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T11:43:45.892806+00:00
-- url     : https://prove2.me/submissions/3f16234b-f690-4a20-b950-9f71a9d5b27f

import Definitions.hex_cb.hex_49.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_NormalisedAdaptedVectorZero
import Definitions.hex_6f.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RankRecordRowDimensionZero
import Definitions.hex_11.hex_6e.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_FramesExistOfDiagonalTypePlaces
import Theorems.hex_6f.hex_99.Thm_Formalism_IndefR_Seed_FrmC_intAt_iff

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
variable {E : Type} [Field E] [NumberField E]
namespace Formalism.IndefR.Seed.FrmC
theorem _root_.solution (PP : HeightOneSpectrum (𝓞 E)) {x y : E} (hx : IntAt PP x) (hy : IntAt PP y) : IntAt PP (x * y) := by
  rw [intAt_iff] at hx hy ⊢; exact Subring.mul_mem _ hx hy
end Formalism.IndefR.Seed.FrmC
