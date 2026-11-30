-- Prove2me | Theorems.hex_2e.hex_fa.Thm_LateralTheory_EtaleTrace_LRingPf_ext1
-- name    : LateralTheory.EtaleTrace.LRingPf.ext1
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:27:06.992774+00:00
-- url     : https://prove2.me/theorems/2efae05e-4fa6-5c8d-aa99-52674476ba7f
-- title:
--   LRing Pf: ext1
-- statement:
--   The LRing Pf construction uses the ext1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/LRingPf.lean#L137-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/LRingPf.lean#L137-L142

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

theorem LateralTheory.EtaleTrace.LRingPf.ext1 {f g : A ⊗[R] M →ₗ[A] P} (H : ∀ x, f ((1 : A) ⊗ₜ x) = g ((1 : A) ⊗ₜ x)) : f = g := by sorry
