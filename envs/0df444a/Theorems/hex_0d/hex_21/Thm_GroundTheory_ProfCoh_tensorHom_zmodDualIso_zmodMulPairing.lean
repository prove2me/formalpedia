-- Prove2me | Theorems.hex_0d.hex_21.Thm_GroundTheory_ProfCoh_tensorHom_zmodDualIso_zmodMulPairing
-- name    : GroundTheory.ProfCoh.tensorHom_zmodDualIso_zmodMulPairing
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T11:05:14.43771+00:00
-- url     : https://prove2.me/theorems/0d21c907-d369-5186-9e7e-6ab38c96fe75
-- title:
--   Prof Coh: tensor Hom zmod Dual Iso zmod Mul Pairing
-- statement:
--   The Prof Coh construction uses the tensor Hom zmod Dual Iso zmod Mul Pairing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincareDuality/TensorHomZmodDualIsoZmodMulPairing.lean#L218-L225
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincareDuality/TensorHomZmodDualIsoZmodMulPairing.lean#L218-L225

import Mathlib
import Definitions.hex_ca.hex_1e.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_NsmulEqZeroOfNonemptyAddEquiv
import Definitions.hex_ec.hex_0f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Torsion
import Definitions.hex_87.hex_ec.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_TensorHomZmodDualIsoZmodMulPairing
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
attribute [local instance 3000] zmodULiftModule
variable {G : Type u} [Group G] {n : ℕ}
variable (n) (D : Rep.{u} (ULift.{u} ℤ) G) (hD : ∀ d : D, n • d = 0)

theorem GroundTheory.ProfCoh.tensorHom_zmodDualIso_zmodMulPairing :
    (𝟙 (zmodRep.{u} G n) ⊗ₘ (zmodDualIso n D hD).hom) ≫ zmodMulPairing n D hD =
      evalPairing D (zmodRep.{u} G n) := by sorry
