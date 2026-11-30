-- Prove2me | Theorems.hex_36.hex_9b.Thm_LateralTheory_EtaleTrace_LRingPf_tmul_eq
-- name    : LateralTheory.EtaleTrace.LRingPf.tmul_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:27:08.334301+00:00
-- url     : https://prove2.me/theorems/369bbb33-e4b7-5691-9b4a-d1d7618a228e
-- title:
--   LRing Pf: tmul eq
-- statement:
--   The LRing Pf construction uses the tmul eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/LRingPf.lean#L58-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/LRingPf.lean#L58-L59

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
  [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

theorem LateralTheory.EtaleTrace.LRingPf.tmul_eq (a : A) (x : M) : (a ⊗ₜ[R] x : A ⊗[R] M) = a • ((1 : A) ⊗ₜ x) := by sorry
