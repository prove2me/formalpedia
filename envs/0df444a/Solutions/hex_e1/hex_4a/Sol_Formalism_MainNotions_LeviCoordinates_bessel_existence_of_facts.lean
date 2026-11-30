-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.bessel_existence_of_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:00:25.720697+00:00
-- url     : https://prove2.me/submissions/fbc308cd-ffa7-4739-9dff-3796b789bb2c

import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_e1.hex_d7.Def_Formalism_FlagUnipotentLattices_ThirdHeightFromSecond
import Definitions.hex_d0.hex_89.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_BesselExistenceUniformOfFacts
import Theorems.hex_5a.hex_27.Thm_Formalism_MainNotions_LeviCoordinates_bessel_existence_of_ordered

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.CayleySignature
attribute [instance] BData.hN BData.hI BData.hC BData.vN BData.vI BData.vF
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution (D : Formalism.BasicNotions.D7) (C : ℝ) (hS : FunctionalContinuityOrder D C → adm2 D → adm6 D → BesselExistenceFacts) : HodgeTateFromSandwich D C :=
  fun ha h2 h6 => bessel_existence_of_ordered D C ha (hS ha h2 h6)
end Formalism.MainNotions.LeviCoordinates
