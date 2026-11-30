-- Prove2me | Theorems.hex_3d.hex_6f.Thm_P2M_GroundTheory_ProfCoh_ideleClassRep___apply_7a9b0b51af30
-- name    : P2M_GroundTheory_ProfCoh_ideleClassRep___apply_7a9b0b51af30
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:26:38.258713+00:00
-- url     : https://prove2.me/theorems/3d6ff3a2-c4f8-541a-8f31-b3f14de5dfc0
-- title:
--   P2 M Ground Theory Prof Coh idele Class Rep   apply 7a9b0b51af30: P2 M Ground Theory Prof Coh idele Class Rep   apply 7a9b0b51af30
-- statement:
--   The P2 M Ground Theory Prof Coh idele Class Rep   apply 7a9b0b51af30 construction uses the P2 M Ground Theory Prof Coh idele Class Rep   apply 7a9b0b51af30 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/LevelDefs.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/LevelDefs.lean#L18-L20

import Mathlib
import Definitions.hex_82.hex_5c.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Action
import Definitions.hex_fe.hex_c0.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LevelDefs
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
open GroundTheory.Global NumberField
variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
variable {K L}
omit [NumberField K]

theorem P2M_GroundTheory_ProfCoh_ideleClassRep___apply_7a9b0b51af30 (σ : Gal(L/K)) (x : Additive (IdeleClassGroup L)) :
    (ideleClassRep K L).ρ σ x = Additive.ofMul (σ • Additive.toMul x) := by sorry

alias «GroundTheory».«ProfCoh».«ideleClassRep_ρ_apply» := P2M_GroundTheory_ProfCoh_ideleClassRep___apply_7a9b0b51af30
