-- Prove2me | Theorems.hex_24.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_I2_soPsi_zero
-- name    : ReciprocityTheory.ChartRestriction.G.I2.soPsi_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-25T10:32:00.957395+00:00
-- url     : https://prove2.me/theorems/24b80a5e-989c-4b2f-9000-59a56b4fb80a
-- title:
--   I2: so Psi zero
-- statement:
--   The I2 construction uses the so Psi zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/SplitO.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/SplitO.lean#L21-L22

import Definitions.hex_c9.hex_41.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_SplitC
import Definitions.hex_33.hex_e7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_SplitOA
import Definitions.hex_fa.hex_54.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TransferenceMinima
import Definitions.hex_e7.hex_2a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_SplitO
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open NumberField Complex
open scoped InnerProductSpace
noncomputable section
variable {E : Type} [Field E] [NumberField E]

theorem ReciprocityTheory.ChartRestriction.G.I2.soPsi_zero : soPsi (0 : E) = 0 := by sorry
