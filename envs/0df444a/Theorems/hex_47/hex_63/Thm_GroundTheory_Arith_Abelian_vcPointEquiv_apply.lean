-- Prove2me | Theorems.hex_47.hex_63.Thm_GroundTheory_Arith_Abelian_vcPointEquiv_apply
-- name    : GroundTheory.Arith.Abelian.vcPointEquiv_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T12:18:03.670197+00:00
-- url     : https://prove2.me/theorems/4763e8f8-9f0a-5ac4-a9c9-ab99498848a7
-- title:
--   Abelian: vc Point Equiv apply
-- statement:
--   The Abelian construction uses the vc Point Equiv apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeron.lean#L220-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeron.lean#L220-L221

import Mathlib
import Definitions.hex_af.hex_ad.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroupReduction
import Definitions.hex_66.hex_07.Def_GroundTheory_PowerSubgroups_CountableNeighbourhoods_SlopeVcCountableNeighbourhoods
import Definitions.hex_91.hex_d5.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeron
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open WeierstrassCurve WeierstrassCurve.Affine
noncomputable section
variable {F : Type*} [Field F] (C : VariableChange F)
variable (W : WeierstrassCurve F)
variable {W}

theorem GroundTheory.Arith.Abelian.vcPointEquiv_apply [DecidableEq F] {W₂ : WeierstrassCurve F} (h : C • W = W₂)
    (P : W.toAffine.Point) : vcPointEquiv C h P = vcPoint C h P := by sorry
