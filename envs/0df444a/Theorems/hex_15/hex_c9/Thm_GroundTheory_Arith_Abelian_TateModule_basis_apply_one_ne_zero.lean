-- Prove2me | Theorems.hex_15.hex_c9.Thm_GroundTheory_Arith_Abelian_TateModule_basis_apply_one_ne_zero
-- name    : GroundTheory.Arith.Abelian.TateModule.basis_apply_one_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T08:00:29.298133+00:00
-- url     : https://prove2.me/theorems/15c9abbb-32d8-547d-b963-146e31cd4877
-- title:
--   Tate Module: basis apply one ne zero
-- statement:
--   The Tate Module construction uses the basis apply one ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/TateDeterminant.lean#L103-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/TateDeterminant.lean#L103-L111

import Mathlib
import Definitions.hex_c1.hex_2d.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_TateModule
import Definitions.hex_b7.hex_9a.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_TateDeterminant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open PadicInt
variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {A : Type*} [AddCommGroup A]

theorem GroundTheory.Arith.Abelian.TateModule.basis_apply_one_ne_zero {ι : Type*} (b : Module.Basis ι ℤ_[ℓ] (TateModule ℓ A))
    (i : ι) : ((b i : TateModule ℓ A) : ℕ → A) 1 ≠ 0 := by sorry
