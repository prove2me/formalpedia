-- Prove2me | solution 1 for Formalism.MainNotions.G.CountingStatementReduction.away_prime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:08:31.114148+00:00
-- url     : https://prove2.me/submissions/793b7643-e2d6-45d9-97cc-20e81fc65da3

import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_5e.hex_ef.Def_Formalism_PolynomialDimension_FinalM
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_7c.hex_50.Def_Lemmata_GeneralBFactLeftBisForm_Imports
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Theorems.hex_f8.hex_df.Thm_Formalism_MainNotions_G_CountingStatementReduction_away_pow_dvd
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CountingStatementReduction
open MvPolynomial Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
variable {R : Type} [CommRing R] [IsDomain R]
attribute [local semireducible] uS

namespace Formalism.MainNotions.G.CountingStatementReduction
theorem _root_.solution (s q : R) (hq : Prime q) (hs : ¬ q ∣ s) : Prime (algebraMap R (Localization.Away s) q) := by
  have hs0 : s ≠ 0 := fun h0 => hs (h0 ▸ dvd_zero q)
  have hinj : Function.Injective (algebraMap R (Localization.Away s)) :=
    IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors hs0)
  have hdvd : ∀ x : R, algebraMap R (Localization.Away s) q ∣ algebraMap R (Localization.Away s) x → q ∣ x := by
    intro x hx
    have := away_pow_dvd s q hq hs 1 x (by rwa [pow_one])
    rwa [pow_one] at this
  refine ⟨fun h0 => hq.ne_zero (hinj (h0.trans (map_zero _).symm)), fun hu => ?_, fun a b hab => ?_⟩
  · have h1 : algebraMap R (Localization.Away s) q ∣ algebraMap R (Localization.Away s) 1 := by
      rw [map_one]; exact hu.dvd
    exact hq.not_isUnit (isUnit_of_dvd_one (hdvd 1 h1))
  · obtain ⟨⟨a0, t1⟩, ha⟩ := IsLocalization.surj (Submonoid.powers s) a
    obtain ⟨⟨b0, t2⟩, hb⟩ := IsLocalization.surj (Submonoid.powers s) b
    have ha' : a * algebraMap R (Localization.Away s) t1 = algebraMap R (Localization.Away s) a0 := ha
    have hb' : b * algebraMap R (Localization.Away s) t2 = algebraMap R (Localization.Away s) b0 := hb
    have hu1 : IsUnit (algebraMap R (Localization.Away s) (t1 : R)) := IsLocalization.map_units _ t1
    have hu2 : IsUnit (algebraMap R (Localization.Away s) (t2 : R)) := IsLocalization.map_units _ t2
    have h1 : algebraMap R (Localization.Away s) q ∣ algebraMap R (Localization.Away s) (a0 * b0) := by
      rw [map_mul, ← ha', ← hb']
      have : a * algebraMap R (Localization.Away s) (t1 : R) * (b * algebraMap R (Localization.Away s) (t2 : R)) =
          a * b * (algebraMap R (Localization.Away s) (t1 : R) * algebraMap R (Localization.Away s) (t2 : R)) := by ring
      rw [this]
      exact Dvd.dvd.mul_right hab _
    rcases hq.dvd_or_dvd (hdvd _ h1) with h | h
    · left
      have h2 : algebraMap R (Localization.Away s) q ∣ a * algebraMap R (Localization.Away s) (t1 : R) := by
        rw [ha']; exact map_dvd _ h
      exact (hu1.dvd_mul_right).1 h2
    · right
      have h2 : algebraMap R (Localization.Away s) q ∣ b * algebraMap R (Localization.Away s) (t2 : R) := by
        rw [hb']; exact map_dvd _ h
      exact (hu2.dvd_mul_right).1 h2
end Formalism.MainNotions.G.CountingStatementReduction
