-- Prove2me | Theorems.hex_40.hex_2c.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_gauss_height_additivity
-- name    : ReciprocityTheory.MultiplicativeHeights.Closed.gauss_height_additivity
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T14:50:33.621855+00:00
-- url     : https://prove2.me/theorems/402cda23-5ad9-4e82-ac5f-ea7e36944190
-- title:
--   Closed: gauss height additivity
-- statement:
--   The Closed construction uses the gauss height additivity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/SemistableReduction/TorusL2CauchyInequality.lean#L21-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/SemistableReduction/TorusL2CauchyInequality.lean#L21-L21

import Definitions.hex_26.hex_45.Def_ReciprocityTheory_SemistableReduction_SJCore
import Definitions.hex_89.hex_c3.Def_ReciprocityTheory_SemistableReduction_SjHolds
import Definitions.hex_02.hex_9e.Def_ReciprocityTheory_SemistableReduction_LagrangeIdealLiftsFact
import Definitions.hex_a5.hex_f4.Def_ReciprocityTheory_SemistableReduction_HeightLowerBound
import Definitions.hex_50.hex_f4.Def_ReciprocityTheory_SemistableReduction_IntCores
import Definitions.hex_f4.hex_30.Def_ReciprocityTheory_SemistableReduction_TorusMean
import Definitions.hex_8b.hex_7f.Def_ReciprocityTheory_SemistableReduction_TorusLex
import Definitions.hex_32.hex_9c.Def_ReciprocityTheory_SemistableReduction_GramOfLinearOrder
import Definitions.hex_0b.hex_4a.Def_ReciprocityTheory_SemistableReduction_SphereTorus
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.MultiplicativeHeights ReciprocityTheory.MultiplicativeHeights.Closed
open ReciprocityTheory.MultiplicativeHeights

theorem ReciprocityTheory.MultiplicativeHeights.Closed.gauss_height_additivity : HeightAdditiveStatement := by sorry
