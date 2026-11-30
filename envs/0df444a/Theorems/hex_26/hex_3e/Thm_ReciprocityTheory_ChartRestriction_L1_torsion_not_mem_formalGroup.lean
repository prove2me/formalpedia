-- Prove2me | Theorems.hex_26.hex_3e.Thm_ReciprocityTheory_ChartRestriction_L1_torsion_not_mem_formalGroup
-- name    : ReciprocityTheory.ChartRestriction.L1.torsion_not_mem_formalGroup
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T05:18:02.574049+00:00
-- url     : https://prove2.me/theorems/263e0b31-89ae-42ab-9be8-71ffefa8fab9
-- title:
--   L1: torsion not mem formal Group
-- statement:
--   The L1 construction uses the torsion not mem formal Group property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/UnramifiedIntegrals/TorBasic.lean#L101-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/UnramifiedIntegrals/TorBasic.lean#L101-L103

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

theorem ReciprocityTheory.ChartRestriction.L1.torsion_not_mem_formalGroup (h : GoodPair l g2 g3) (P : (shortW g2 g3).toAffine.Point) (N : ℕ) (hN : ¬ l ∣ N)
    (hNP : N • P = 0) (hP0 : P ≠ 0) : ¬ InFormalGroupPoints P := by sorry
