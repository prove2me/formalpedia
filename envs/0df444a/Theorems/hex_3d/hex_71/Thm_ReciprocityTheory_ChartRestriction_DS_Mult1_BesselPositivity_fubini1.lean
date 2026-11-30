-- Prove2me | Theorems.hex_3d.hex_71.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_fubini1
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.BesselPositivity.fubini1
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:45:21.042802+00:00
-- url     : https://prove2.me/theorems/3d71c435-7242-5202-849c-38120d402ee6
-- title:
--   Bessel Positivity: fubini1
-- statement:
--   The Bessel Positivity construction uses the fubini1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JBePosB.lean#L168-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JBePosB.lean#L168-L180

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

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.BesselPositivity.fubini1 (H : Hyp D) {c : Mat k r → ℂ} {C a : ℝ} (hc : Coef c C a) (ξ : Wp) :
    ∫ p, (∫ g, c (Matrix.of g * sP p) * star (c (Matrix.of g)) ∂D.μG) * Kf D ξ p ∂(D.μW.prod D.μN) =
      ∫ g, phi D c ξ (Matrix.of g) ∂D.μG := by sorry
