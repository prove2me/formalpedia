-- Prove2me | Theorems.hex_1d.hex_15.Thm_GroundTheory_ProfCoh_bijective_of_injective_of_injective_flip
-- name    : GroundTheory.ProfCoh.bijective_of_injective_of_injective_flip
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T21:37:56.367152+00:00
-- url     : https://prove2.me/theorems/1d156e84-620f-55f2-a4cd-aff15bf67e2c
-- title:
--   Prof Coh: bijective of injective of injective flip
-- statement:
--   The Prof Coh construction uses the bijective of injective of injective flip property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseFormal.lean#L44-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseFormal.lean#L44-L52

import Mathlib
import Definitions.hex_fd.hex_fb.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_Natural
import Definitions.hex_f2.hex_58.Def_GroundTheory_ProfiniteCohomology_CupProducts_Graded
import Definitions.hex_55.hex_7f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Induced
import Definitions.hex_ec.hex_0f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Torsion
import Definitions.hex_c6.hex_16.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseFormal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory
universe u
attribute [local instance 2000] Rep.hV2
variable {n : ℕ} [NeZero n]

theorem GroundTheory.ProfCoh.bijective_of_injective_of_injective_flip {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup Z] [Finite X] [Finite Y] (β : X →+ Y →+ Z) (t : Z →+ ZMod n)
    (hX : Function.Injective fun x : X => t.comp (β x))
    (hY : Function.Injective fun y : Y => t.comp (β.flip y)) :
    Function.Bijective fun x : X => t.comp (β x) := by sorry
