-- Prove2me | solution 1 for GlobalTheory.LocM.FJ.coefSet_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:41:53.202149+00:00
-- url     : https://prove2.me/submissions/8aa4f5f5-edf9-45cf-a2f2-b18e6a8abcfb

import Mathlib
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
import Definitions.hex_ea.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NonnegAdmissibleIffPositiveDefinite
import Theorems.hex_54.hex_9a.Thm_GlobalTheory_LocM_FJ_IsFat_exists_isolates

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
theorem _root_.solution [Module.Finite ℤ L] (h : IsFat P) (hne : P.Nonempty) (hV : ∀ γ ∈ P, ∃ r, Val γ r)
    (hχ : Nonneg P χ) : (coefSet P Val χ).Nonempty := by
  obtain ⟨γ, hγ⟩ := h.exists_isolates hne hχ
  obtain ⟨r, hr⟩ := hV γ hγ.1
  exact ⟨_, γ, r, hγ, hr, rfl⟩
end GlobalTheory.LocM.FJ
