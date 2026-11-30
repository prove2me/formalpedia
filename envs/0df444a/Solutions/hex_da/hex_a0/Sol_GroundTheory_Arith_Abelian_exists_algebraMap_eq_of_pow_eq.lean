-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.exists_algebraMap_eq_of_pow_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T14:57:00.572872+00:00
-- url     : https://prove2.me/submissions/3659b044-765a-48bb-9f03-b9cce884d223

import Mathlib
import Definitions.hex_95.hex_59.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsPullback
import Definitions.hex_0d.hex_d2.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KernelCard
import Definitions.hex_e4.hex_fc.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisionPoints
import Definitions.hex_73.hex_ee.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilTranslate
import Theorems.hex_8d.hex_f8.Thm_GroundTheory_Arith_Abelian_xOf_neg
import Theorems.hex_d2.hex_84.Thm_GroundTheory_Arith_Abelian_xOf_some
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.Abelian.xOf_neg
attribute [local simp] GroundTheory.Arith.Abelian.xOf_some



set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve WeierstrassCurve.Affine IsDedekindDomain WithZero
universe u
variable {F : Type u} [Field F] [DecidableEq F] [IsAlgClosed F] (W : WeierstrassCurve F)
  [W.IsElliptic]
local notation "ι" => algebraMap F W.toAffine.FunctionField
omit [DecidableEq F] [W.IsElliptic]
namespace GroundTheory.Arith.Abelian
theorem _root_.solution {u : W.toAffine.FunctionField} {n : ℕ} (hn : n ≠ 0) {c : F}
    (h : u ^ n = ι c) : ∃ d : F, ι d = u := by
  apply exists_algebraMap_eq_of_isAlgebraic W
  refine ⟨X ^ n - C c, X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero hn) c, ?_⟩
  simp [h]
end GroundTheory.Arith.Abelian
