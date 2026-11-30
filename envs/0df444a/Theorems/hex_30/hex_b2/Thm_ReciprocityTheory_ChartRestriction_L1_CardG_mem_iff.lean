-- Prove2me | Theorems.hex_30.hex_b2.Thm_ReciprocityTheory_ChartRestriction_L1_CardG_mem_iff
-- name    : ReciprocityTheory.ChartRestriction.L1.CardG.mem_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T10:43:10.415522+00:00
-- url     : https://prove2.me/theorems/30b26501-621d-5685-afb1-c122882cc20a
-- title:
--   Card G: mem iff
-- statement:
--   The Card G construction uses the mem iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/UnramifiedIntegrals/RedCardG.lean#L79-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/UnramifiedIntegrals/RedCardG.lean#L79-L93

import Mathlib
import Definitions.hex_d5.hex_93.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_RedHalf
import Definitions.hex_cf.hex_b1.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_MulStableIntegral
import Definitions.hex_2f.hex_20.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_RedCardG
import Theorems.hex_49.hex_35.Thm_Formalism_L2_Th1_F_Cm1_mem_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical
open Formalism.L2.Th1.CM Formalism.L2.Th1.F
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.L1
open ReciprocityTheory.ChartRestriction.L1.CardG

theorem ReciprocityTheory.ChartRestriction.L1.CardG.mem_iff (L : PeriodPair) (p : ℕ) (hp : p ≠ 0) {z : ℂ} {m n : ℤ}
    (h : (m : ℂ) * L.ω₁ + n * L.ω₂ = p * z) :
    z ∈ L.lattice ↔ (m : ZMod p) = 0 ∧ (n : ZMod p) = 0 := by sorry
