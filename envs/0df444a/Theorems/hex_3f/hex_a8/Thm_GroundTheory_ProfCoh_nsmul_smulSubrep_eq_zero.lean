-- Prove2me | Theorems.hex_3f.hex_a8.Thm_GroundTheory_ProfCoh_nsmul_smulSubrep_eq_zero
-- name    : GroundTheory.ProfCoh.nsmul_smulSubrep_eq_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:48:19.665837+00:00
-- url     : https://prove2.me/theorems/3fa84856-046a-5b91-a696-942d068115c9
-- title:
--   Prof Coh: nsmul smul Subrep eq zero
-- statement:
--   The Prof Coh construction uses the nsmul smul Subrep eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoitouTate/Primary.lean#L127-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoitouTate/Primary.lean#L127-L133

import Mathlib
import Definitions.hex_c3.hex_6c.Def_GroundTheory_ProfiniteCohomology_PoincarePairs
import Definitions.hex_fd.hex_36.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_SubsingletonCohomologyOfPrimaryOfFinite
import Definitions.hex_b6.hex_48.Def_GroundTheory_ProfiniteCohomology_PoitouTate_Primary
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
variable {G : Type u} [Group G]

theorem GroundTheory.ProfCoh.nsmul_smulSubrep_eq_zero {M : Rep.{u} (ULift.{u} ℤ) G} {a b : ℕ}
    (hM : ∀ m : M, (a * b) • m = 0) (β : ℤ) (x : smulSubrep M ((β * b : ℤ) : ULift.{u} ℤ)) :
    a • x = 0 := by sorry
