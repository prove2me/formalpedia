-- Prove2me | Theorems.hex_32.hex_1b.Thm_ReciprocityTheory_ChartRestriction_G_I2_ZM_z_rsmul
-- name    : ReciprocityTheory.ChartRestriction.G.I2.ZM.z_rsmul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T11:28:35.528166+00:00
-- url     : https://prove2.me/theorems/321b0d03-be6f-59a8-85b4-da16edf97fb4
-- title:
--   ZM: z rsmul
-- statement:
--   The ZM construction uses the z rsmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/ZmGAddI.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/ZmGAddI.lean#L17-L19

import Definitions.hex_2a.hex_a4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_IKDiscrete
import Definitions.hex_3e.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ZmGAddI
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open NumberField MeasureTheory Col
noncomputable section
variable {E : Type} [Field E] [NumberField E]
open ReciprocityTheory.ChartRestriction.G.I2.ZM

theorem ReciprocityTheory.ChartRestriction.G.I2.ZM.z_rsmul {ι : Type} [Fintype ι] (K : Submodule ℝ (EuclideanSpace ℂ ι)) (k : Fin (dK K))
    (t : ℝ) (v : EuclideanSpace ℂ ι) : z K k (t • v) = t * z K k v := by sorry
