-- Prove2me | Theorems.hex_37.hex_1d.Thm_P2M_GroundTheory_ProfCoh_zmodRepOfTorsion___apply_1e5056481ed1
-- name    : P2M_GroundTheory_ProfCoh_zmodRepOfTorsion___apply_1e5056481ed1
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T10:24:11.245163+00:00
-- url     : https://prove2.me/theorems/371d2989-cbfa-5782-9e3e-12428b3b0a75
-- title:
--   P2 M Ground Theory Prof Coh zmod Rep Of Torsion   apply 1e5056481ed1: P2 M Ground Theory Prof Coh zmod Rep Of Torsion   apply 1e5056481ed1
-- statement:
--   The P2 M Ground Theory Prof Coh zmod Rep Of Torsion   apply 1e5056481ed1 construction uses the P2 M Ground Theory Prof Coh zmod Rep Of Torsion   apply 1e5056481ed1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalEulerCharacteristic/Scalars.lean#L199-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalEulerCharacteristic/Scalars.lean#L199-L201

import Mathlib
import Definitions.hex_00.hex_dc.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_ConjAction
import Definitions.hex_84.hex_22.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_Scalars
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
open CategoryTheory groupCohomology
universe u
variable {G : Type} [Group G] (l : ℕ) (A : Rep.{0} (ULift.{0} ℤ) G)
  (hA : ∀ a : A, l • a = 0)

theorem P2M_GroundTheory_ProfCoh_zmodRepOfTorsion___apply_1e5056481ed1 (g : G) (a : A) :
    (zmodRepOfTorsion l A hA).ρ g a = A.ρ g a := by sorry

alias «GroundTheory».«ProfCoh».«zmodRepOfTorsion_ρ_apply» := P2M_GroundTheory_ProfCoh_zmodRepOfTorsion___apply_1e5056481ed1
