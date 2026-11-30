-- Prove2me | Theorems.hex_32.hex_90.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_intF
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.BesselPositivity.intF
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:46:56.375739+00:00
-- url     : https://prove2.me/theorems/3290a93c-552e-52ec-9740-577f6c8ddd53
-- title:
--   Bessel Positivity: int F
-- statement:
--   The Bessel Positivity construction uses the int F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JBePosB.lean#L149-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JBePosB.lean#L149-L166

import Definitions.hex_b5.hex_da.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBePosA
import Definitions.hex_8c.hex_23.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBePosB
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.BesselPositivity
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReciprocityTheory.ChartRestriction.DS.Mult1
variable {k r : ℕ}
variable {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
  (D : RealPlaceData k r Wp Wp)

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.BesselPositivity.intF (H : Hyp D) {c : Mat k r → ℂ} {C a : ℝ} (hc : Coef c C a) (ξ : Wp) :
    Integrable (fun w : Mt k r × (Mt k r × Mt k r) =>
      c (Matrix.of w.1 * sP w.2) * star (c (Matrix.of w.1)) * Kf D ξ w.2) (D.μG.prod (D.μW.prod D.μN)) := by sorry
