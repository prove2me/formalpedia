-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Lemmas.OrbitEntryBounds.orbit_entry_bounds_hold
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:29:26.443136+00:00
-- url     : https://prove2.me/submissions/8ab27d91-5347-4492-997e-dd7f1bf75b75

import Definitions.hex_20.hex_a3.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_OrbAddUp
import Definitions.hex_b4.hex_f3.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_OrbAddOne
import Definitions.hex_1c.hex_28.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_OrbRestr
import Definitions.hex_e3.hex_ef.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_OrbRestrOne
import Definitions.hex_3a.hex_b1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_EntAtD
import Definitions.hex_c7.hex_e1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SumOrbC
import Definitions.hex_17.hex_ab.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_OrbBoundF
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_0b.hex_81.Def_Development_AutomorphicArithmetic_OrbitLabellings_KvalGeThetaOfShape
import Definitions.hex_77.hex_78.Def_Development_AutomorphicArithmetic_OrbitLabellings_FInertSubEatILeOrbitAverageSubErrors
import Definitions.hex_92.hex_cf.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_OrbitEntryBounds
import Theorems.hex_aa.hex_a3.Thm_Formalism_MainNotions_DIV_Lemmas_OrbitEntryBounds_orbit_entry_bounds_of_family
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_a7.hex_eb.Thm_PI_OrbAddOne
import Theorems.hex_6d.hex_84.Thm_PI_OrbAddUp
import Theorems.hex_00.hex_db.Thm_PI_OrbBoundF
import Theorems.hex_34.hex_06.Thm_PI_OrbRestr
import Theorems.hex_43.hex_86.Thm_PI_OrbRestrOne
import Theorems.hex_f7.hex_a4.Thm_PI_SumOrbC


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Lemmas Formalism.MainNotions.DIV.Lemmas.OrbitEntryBounds
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.OrbitPlaces
namespace Formalism.MainNotions.DIV.Lemmas.OrbitEntryBounds
theorem _root_.solution (D : D7) (L : SizeData₂ D) (X : Inst D L) (K : Consts) (Dx : DivX D) (E : OrbitPlaces.Ent D) (ce : ErrC) (C6 C : ℝ)
    (hA : OrbitPlaces.OrbitLetterBoundsAll C6 C) (hs : OrbitPlaces.ThetaKernelShapeAtD E Dx) (hS : OrbitPlaces.Shape D L X E) (hC : OrbitPlaces.CLarge C6 C K ce) :
    OrbitPlaces.Core D L X K Dx E ce C :=
  orbit_entry_bounds_of_family D L X K Dx E ce C6 C (PI.OrbBoundF D L X K ce E C6 C hA hS hC) hs hS hC
end Formalism.MainNotions.DIV.Lemmas.OrbitEntryBounds
