-- Prove2me | Theorems.hex_21.hex_2b.Thm_GroundTheory_ProfCoh_zmodToCyclic_tensor_zmodMulPairingRight
-- name    : GroundTheory.ProfCoh.zmodToCyclic_tensor_zmodMulPairingRight
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T09:42:56.965539+00:00
-- url     : https://prove2.me/theorems/212bea63-98ba-598f-a90f-6bf8eabae371
-- title:
--   Prof Coh: zmod To Cyclic tensor zmod Mul Pairing Right
-- statement:
--   The Prof Coh construction uses the zmod To Cyclic tensor zmod Mul Pairing Right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseFormal.lean#L274-L286
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseFormal.lean#L274-L286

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
variable {G : Type u} [Group G] {n : ℕ} (D : Rep.{u} (ULift.{u} ℤ) G) (e : D ≃+ ZMod n)
  (htriv : ∀ (g : G) (d : D), D.ρ g d = d)
variable (hD : ∀ d : D, n • d = 0)

theorem GroundTheory.ProfCoh.zmodToCyclic_tensor_zmodMulPairingRight [NeZero n] :
    (zmodToCyclic D e htriv ⊗ₘ 𝟙 (zmodRep.{u} G n)) ≫ zmodMulPairingRight n D hD =
      (𝟙 (zmodRep.{u} G n) ⊗ₘ zmodToCyclic D e htriv) ≫ zmodMulPairing n D hD := by sorry
