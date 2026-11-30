-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.Calc.eq_of_le_of_iSup_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:11:26.886343+00:00
-- url     : https://prove2.me/submissions/9f6f7416-7e41-4e47-8134-fa782bc19826

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_dd.hex_2b.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_RuleFin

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
theorem _root_.solution {ι M : Type} [AddCommGroup M] [Module B M]
    {G H : ι → Submodule B M} (hle : ∀ i, G i ≤ H i) (hind : iSupIndep H)
    (htop : ⨆ i, G i = ⊤) (i : ι) : G i = H i := by
  classical
  apply le_antisymm (hle i)
  intro x hx
  have h1 : x ∈ G i ⊔ ⨆ (j) (_ : j ≠ i), G j := by
    have h2 : (⨆ j, G j) ≤ G i ⊔ ⨆ (j) (_ : j ≠ i), G j := iSup_le fun j => by
      by_cases h : j = i
      · subst h; exact le_sup_left
      · exact le_sup_of_le_right (le_iSup₂_of_le j h le_rfl)
    exact h2 (htop ▸ trivial)
  obtain ⟨g, hg, y, hy, rfl⟩ := Submodule.mem_sup.1 h1
  have h2 : y ∈ ⨆ (j) (_ : j ≠ i), H j := (iSup₂_mono fun j _ => hle j) hy
  have h3 : y ∈ H i := by
    have := (H i).sub_mem hx (hle i hg)
    simpa using this
  have h4 : y = 0 := by
    have := (hind i).le_bot ⟨h3, h2⟩
    simpa using this
  rw [h4, add_zero]
  exact hg
end Formalism.MainNotions.V.Pf.V2.Calc
