-- Prove2me | Theorems.hex_08.hex_4b.Thm_ReciprocityTheory_ChartRestriction_L1_good_norm_four
-- name    : ReciprocityTheory.ChartRestriction.L1.good_norm_four
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:27:52.872843+00:00
-- url     : https://prove2.me/theorems/084b6df0-4a45-57ec-9fcf-d50ba1d5038c
-- title:
--   L1: good norm four
-- statement:
--   The L1 construction uses the good norm four property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/UnramifiedIntegrals/TorBasic.lean#L38-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/UnramifiedIntegrals/TorBasic.lean#L38-L39

import Mathlib
import Definitions.hex_65.hex_64.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_TorDefs
import Definitions.hex_9a.hex_d1.Def_Formalism_EllipticTorsion_FormalGroupPointsNoTorsion
import Definitions.hex_4e.hex_26.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_NonsingularNorm
import Definitions.hex_56.hex_21.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_CubeThreeR
import Definitions.hex_65.hex_7e.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_NormNatCastClOfNotDvd
import Definitions.hex_2d.hex_bc.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_TorBasic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.L1
open Formalism.L2.Th1.CM Formalism.ELL WeierstrassCurve
open Formalism.L2.Th1.E (px py IntCurve)
open Formalism.L2.Th1.A (shortW)
variable {l : ℕ} [Fact l.Prime] {g2 g3 : ℂ_[l]}

theorem ReciprocityTheory.ChartRestriction.L1.good_norm_four (h : GoodPair l g2 g3) : ‖(4 : ℂ_[l])‖ = 1 := by sorry
