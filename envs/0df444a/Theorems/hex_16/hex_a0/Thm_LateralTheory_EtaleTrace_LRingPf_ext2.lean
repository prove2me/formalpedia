-- Prove2me | Theorems.hex_16.hex_a0.Thm_LateralTheory_EtaleTrace_LRingPf_ext2
-- name    : LateralTheory.EtaleTrace.LRingPf.ext2
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:27:05.531001+00:00
-- url     : https://prove2.me/theorems/16a0f8c7-13a7-5a43-9a14-0757e4e918d2
-- title:
--   LRing Pf: ext2
-- statement:
--   The LRing Pf construction uses the ext2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/LRingPf.lean#L144-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/LRingPf.lean#L144-L150

import Definitions.hex_70.hex_a1.Def_Development_EtaleCohomology_EtaleTrace_LadicH0LocallyConstant
import Definitions.hex_4d.hex_7c.Def_Development_EtaleCohomology_EtaleTrace_LRingPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open scoped TensorProduct
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.LRingPf
variable {R A M N P : Type*} [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup P] [Module A P]

theorem LateralTheory.EtaleTrace.LRingPf.ext2 {f g : A ⊗[R] M →ₗ[A] A ⊗[R] N →ₗ[A] P}
    (H : ∀ x y, f ((1 : A) ⊗ₜ x) ((1 : A) ⊗ₜ y) = g ((1 : A) ⊗ₜ x) ((1 : A) ⊗ₜ y)) : f = g := by sorry
