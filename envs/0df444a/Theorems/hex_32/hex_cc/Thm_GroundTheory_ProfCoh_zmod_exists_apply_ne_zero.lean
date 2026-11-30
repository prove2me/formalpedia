-- Prove2me | Theorems.hex_32.hex_cc.Thm_GroundTheory_ProfCoh_zmod_exists_apply_ne_zero
-- name    : GroundTheory.ProfCoh.zmod_exists_apply_ne_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:45:20.91399+00:00
-- url     : https://prove2.me/theorems/32cca330-d6ba-549c-a86c-5f9bd0efdb1c
-- title:
--   Prof Coh: zmod exists apply ne zero
-- statement:
--   The Prof Coh construction uses the zmod exists apply ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincareDuality/Torsion.lean#L83-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincareDuality/Torsion.lean#L83-L88

import Mathlib
import Definitions.hex_07.hex_64.Def_GroundTheory_ProfiniteCohomology_TorsionDualFinite
import Definitions.hex_22.hex_eb.Def_GroundTheory_ProfiniteCohomology_ClassFormations_IsIsoCohomologyMapAlongResSubgroupOfHom
import Definitions.hex_ec.hex_0f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Torsion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open Function
variable {n : ℕ}
variable [NeZero n]

theorem GroundTheory.ProfCoh.zmod_exists_apply_ne_zero {A : Type*} [AddCommGroup A] (hA : ∀ a : A, n • a = 0)
    {a : A} (ha : a ≠ 0) : ∃ χ : A →+ ZMod n, χ a ≠ 0 := by sorry
