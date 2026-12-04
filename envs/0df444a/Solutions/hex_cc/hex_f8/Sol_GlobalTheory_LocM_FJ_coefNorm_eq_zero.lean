-- Prove2me | solution 1 for GlobalTheory.LocM.FJ.coefNorm_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:14:12.827208+00:00
-- url     : https://prove2.me/submissions/91c3588e-7e4b-4892-8a71-8973408b2e0c

import Mathlib
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
import Definitions.hex_ea.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NonnegAdmissibleIffPositiveDefinite

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.FJ
variable {L L' : Type} [AddCommGroup L] [AddCommGroup L'] {K : Type} [NormedField K]
variable {P : Set L} {Val : L → LaurentSeries K → Prop} {χ : Module.Dual ℤ L}
namespace GlobalTheory.LocM.FJ
theorem _root_.solution (h : ¬ Nonneg P χ) : coefNorm P Val χ = 0 := by
  rw [coefNorm, show coefSet P Val χ = ∅ from Set.eq_empty_of_forall_notMem fun _ ⟨_, _, h', _⟩ => h h'.2.1,
    Real.sSup_empty]
end GlobalTheory.LocM.FJ
