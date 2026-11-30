-- Prove2me | Theorems.hex_40.hex_7b.Thm_LateralTheory_E_LeafTwTensExistsPf_Phi_bij
-- name    : LateralTheory.E.LeafTwTensExistsPf.Phi_bij
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T21:09:40.418434+00:00
-- url     : https://prove2.me/theorems/407b70f2-e992-4ee9-afc0-98415d8d66b8
-- title:
--   Leaf Tw Tens Exists Pf: Phi bij
-- statement:
--   The Leaf Tw Tens Exists Pf construction uses the Phi bij property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTwTensExistsPf.lean#L128-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafTwTensExistsPf.lean#L128-L153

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

theorem LateralTheory.E.LeafTwTensExistsPf.Phi_bij (I J : Cx R) (U : Scheme.{0}) (w : ℤ) : Function.Bijective (Phi I J U w) := by sorry
