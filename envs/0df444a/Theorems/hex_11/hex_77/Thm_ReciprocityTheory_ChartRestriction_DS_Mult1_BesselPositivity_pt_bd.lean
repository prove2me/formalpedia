-- Prove2me | Theorems.hex_11.hex_77.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_pt_bd
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.BesselPositivity.pt_bd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:51:03.004107+00:00
-- url     : https://prove2.me/theorems/11777ad0-012f-5e5f-9e67-7ec1b010a21e
-- title:
--   Bessel Positivity: pt bd
-- statement:
--   The Bessel Positivity construction uses the pt bd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JBePosB.lean#L128-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JBePosB.lean#L128-L147

import Definitions.hex_b5.hex_da.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBePosA
import Definitions.hex_8c.hex_23.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBePosB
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

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.BesselPositivity.pt_bd (H : Hyp D) {c : Mat k r → ℂ} {C a : ℝ} (hc : Coef c C a) (ξ : Wp) {g : Mat k r}
    (hg : g ∈ GV k r) {p : Mt k r × Mt k r} (hp : p ∈ SS D.z) :
    ‖c (g * sP p)‖ * ‖c g‖ * ‖Kf D ξ p‖ ≤
      (C ^ 2 * ‖ξ‖ ^ 2 * (cc k r)⁻¹ ^ (-(a / 2))) * (gN g ^ (-(a / 2)) * gN (sP p) ^ (-(a / 2))) := by sorry
