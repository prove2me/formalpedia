-- Prove2me | Theorems.hex_11.hex_18.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_Pin2_hm_add_right
-- name    : ReciprocityTheory.ChartRestriction.G.PullbackSections.Pin2.hm_add_right
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:26:24.779134+00:00
-- url     : https://prove2.me/theorems/1118d850-c5a5-56a9-aae0-0e205ca39a14
-- title:
--   Pin2: hm add right
-- statement:
--   The Pin2 construction uses the hm add right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/LatticeTraceImaginaryPart.lean#L128-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/LatticeTraceImaginaryPart.lean#L128-L131

import Definitions.hex_91.hex_ce.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_Pin1
import Definitions.hex_4c.hex_f9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_LatticeTraceImaginaryPart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections
open NumberField ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Complex ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.I2
open scoped ComplexConjugate
open ReciprocityTheory.ChartRestriction.G.PullbackSections.Pin2
variable {g : ℕ}

theorem ReciprocityTheory.ChartRestriction.G.PullbackSections.Pin2.hm_add_right (Hm : Matrix (Fin g) (Fin g) ℂ) (z w w' : Fin g → ℂ) :
    hermForm Hm z (w + w') = hermForm Hm z w + hermForm Hm z w' := by sorry
