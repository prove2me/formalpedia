-- Prove2me | Theorems.hex_09.hex_ea.Thm_ReciprocityTheory_ChartRestriction_G_I2_nA_HC_sub_right
-- name    : ReciprocityTheory.ChartRestriction.G.I2.nA_HC_sub_right
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T16:57:25.153817+00:00
-- url     : https://prove2.me/theorems/09ea1510-dee0-4bb5-b4f4-8c1caceef9f4
-- title:
--   I2: n A HC sub right
-- statement:
--   The I2 construction uses the n A HC sub right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/LemmaNA.lean#L54-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/LemmaNA.lean#L54-L55

import Definitions.hex_d7.hex_66.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GCauchyStatement
import Definitions.hex_7f.hex_d8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_LemmaNA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open Complex
noncomputable section
variable {ι : Type} [Fintype ι]
variable {n : ℕ}

theorem ReciprocityTheory.ChartRestriction.G.I2.nA_HC_sub_right (u v w : Fin n → EuclideanSpace ℂ ι) : HC u (v - w) = HC u v - HC u w := by sorry
