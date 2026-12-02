-- Prove2me | Theorems.hex_39.hex_b5.Thm_GlobalTheory_NetMulti_one_le_absDisc
-- name    : GlobalTheory.NetMulti.one_le_absDisc
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T18:12:41.91161+00:00
-- url     : https://prove2.me/theorems/39b5dd29-a3e8-55d2-86e8-b09ba50a7f20
-- title:
--   Net Multi: one le abs Disc
-- statement:
--   The Net Multi construction uses the one le abs Disc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ExistsNetAllComponents.lean#L22-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ExistsNetAllComponents.lean#L22-L25

import Mathlib
import Definitions.hex_88.hex_fa.Def_Formalism_LocalToGlobal_ProjectiveLattices_JFDFree
import Definitions.hex_74.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MaxBoundPf
import Definitions.hex_e6.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_SiegelSpaceAlgebraHolds
import Definitions.hex_26.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsNetOfThickPoints
import Definitions.hex_0e.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_NetSizeCubic
import Definitions.hex_88.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsNetAllComponents
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.PjFree
open GlobalTheory GlobalTheory.NetMulti

theorem GlobalTheory.NetMulti.one_le_absDisc (E : Type) [Field E] [NumberField E] [IsCMField E] : 1 ≤ dE E := by sorry
