-- Prove2me | Theorems.hex_0f.hex_c2.Thm_LateralTheory_E_LeafTwTensExistsPf_tau_isTensor
-- name    : LateralTheory.E.LeafTwTensExistsPf.tau_isTensor
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T21:09:08.530236+00:00
-- url     : https://prove2.me/theorems/0fc27f50-1bcb-5f24-8d83-c94fcb33e312
-- title:
--   Leaf Tw Tens Exists Pf: tau is Tensor
-- statement:
--   The Leaf Tw Tens Exists Pf construction uses the tau is Tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTwTensExistsPf.lean#L155-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTwTensExistsPf.lean#L155-L171

import Definitions.hex_61.hex_f6.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwPairHtpyPf
import Definitions.hex_0c.hex_49.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwTensExistsPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC MonoidalCategory
open scoped TensorProduct DirectSum
open LateralTheory LateralTheory.E LateralTheory.E.LeafTwTensExistsPf
variable {R : Type} [CommRing R]

theorem LateralTheory.E.LeafTwTensExistsPf.tau_isTensor (I J : Cx R) : (tau I J).IsTensor := by sorry
