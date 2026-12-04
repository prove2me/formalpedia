-- Prove2me | Theorems.hex_47.hex_f5.Thm_GroundTheory_ProfCoh_tensorHom_unitHom_comp
-- name    : GroundTheory.ProfCoh.tensorHom_unitHom_comp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T09:42:12.70308+00:00
-- url     : https://prove2.me/theorems/47f53977-13ca-51fd-ae9e-bee33d4bcf75
-- title:
--   Prof Coh: tensor Hom unit Hom comp
-- statement:
--   The Prof Coh construction uses the tensor Hom unit Hom comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseFormal.lean#L135-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseFormal.lean#L135-L140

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
variable {k K : Type u} [CommRing k] [Group K] {A B C : Rep.{u} k K}

theorem GroundTheory.ProfCoh.tensorHom_unitHom_comp (μ : A ⊗ B ⟶ C) (b : B) (hb : ∀ g : K, B.ρ g b = b) :
    (𝟙 A ⊗ₘ unitHom B b hb) ≫ μ = (ρ_ A).hom ≫ pairWith μ b hb := by sorry
