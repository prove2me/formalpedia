-- Prove2me | solution 1 for GlobalTheory.LocM.FJ.IsExpansion.coefNorm_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:01:39.773131+00:00
-- url     : https://prove2.me/submissions/bf2bca3d-afc3-4534-b931-b18756d785c2

import Mathlib
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
import Definitions.hex_ea.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NonnegAdmissibleIffPositiveDefinite
import Theorems.hex_b4.hex_7b.Thm_GlobalTheory_LocM_FJ_IsExpansion_coeff_eq
import Theorems.hex_cc.hex_f8.Thm_GlobalTheory_LocM_FJ_coefNorm_eq_zero
import Theorems.hex_c7.hex_22.Thm_GlobalTheory_LocM_FJ_coefSet_nonempty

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
namespace IsExpansion
theorem _root_.solution [Module.Finite ℤ L] {c : Module.Dual ℤ L → K} (hc : IsExpansion P Val c) (h : IsFat P)
    (hne : P.Nonempty) (hV : ∀ γ ∈ P, ∃ r, Val γ r) (χ : Module.Dual ℤ L) : coefNorm P Val χ = ‖c χ‖ := by
  by_cases hχ : Nonneg P χ
  · have : coefSet P Val χ = {‖c χ‖} := (coefSet_nonempty h hne hV hχ).subset_singleton_iff.1 (by
      rintro _ ⟨γ, r, hγ, hr, rfl⟩
      exact congrArg _ (hc.coeff_eq hγ hr))
    rw [coefNorm, this, csSup_singleton]
  · rw [coefNorm_eq_zero hχ, of_not_not fun h0 => hχ (hc.1 χ h0), norm_zero]
end IsExpansion
end GlobalTheory.LocM.FJ
