-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.Calc.genPiece_fg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:36:55.311306+00:00
-- url     : https://prove2.me/submissions/88b47d08-1851-419e-870b-6d4dfc6c5f32

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_dd.hex_2b.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_RuleFin
import Theorems.hex_eb.hex_ea.Thm_Formalism_MainNotions_V_Pf_V2_Calc_Std_fg_all

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.V Formalism.MainNotions.V.Pf Formalism.MainNotions.V.Pf.V2 Formalism.MainNotions.V.Pf.V2.Calc
open IsLocalRing Filter
variable {k : ℕ} {B R : Type} [CommRing B] [CommRing R] [Algebra B R]
variable {𝒜 : Deg k → Submodule B R}
namespace Formalism.MainNotions.V.Pf.V2.Calc
theorem _root_.solution [IsLocalRing B] (h : Std 𝒜) (F : GMod B R k) (T : Finset F.M)
    (dg : F.M → Deg k) (m : Deg k) : (genPiece 𝒜 F T dg m).FG :=
  Submodule.fg_biSup T _ fun _ _ => (h.fg_all _).map _
end Formalism.MainNotions.V.Pf.V2.Calc
