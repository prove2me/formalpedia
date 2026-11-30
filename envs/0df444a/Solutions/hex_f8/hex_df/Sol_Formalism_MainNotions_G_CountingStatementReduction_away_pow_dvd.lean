-- Prove2me | solution 1 for Formalism.MainNotions.G.CountingStatementReduction.away_pow_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:34:27.751058+00:00
-- url     : https://prove2.me/submissions/a02bbf3a-ff46-447c-87cd-6a35d0b642b7

import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_5e.hex_ef.Def_Formalism_PolynomialDimension_FinalM
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_7c.hex_50.Def_Lemmata_GeneralBFactLeftBisForm_Imports
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
theorem _root_.solution (s q : R) (hq : Prime q) (hs : ¬ q ∣ s) (e : ℕ) (x : R)
    (h : algebraMap R (Localization.Away s) q ^ e ∣ algebraMap R (Localization.Away s) x) : q ^ e ∣ x := by
  have hs0 : s ≠ 0 := fun h0 => hs (h0 ▸ dvd_zero q)
  have hinj : Function.Injective (algebraMap R (Localization.Away s)) :=
    IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors hs0)
  obtain ⟨y, hy⟩ := h
  obtain ⟨⟨z, ⟨t, k, hk⟩⟩, hz⟩ := IsLocalization.surj (Submonoid.powers s) y
  have hz' : y * algebraMap R (Localization.Away s) t = algebraMap R (Localization.Away s) z := hz
  have h1 : x * t = q ^ e * z := by
    apply hinj
    rw [map_mul, hy, mul_assoc, hz', map_mul, map_pow]
  have hk' : s ^ k = t := hk
  have ht : ¬ q ∣ t := by
    rw [← hk']
    exact fun hd => hs (hq.dvd_of_dvd_pow hd)
  exact hq.pow_dvd_of_dvd_mul_right e ht ⟨z, h1⟩
end Formalism.MainNotions.G.CountingStatementReduction
