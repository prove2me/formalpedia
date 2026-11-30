-- Prove2me | Theorems.hex_2e.hex_93.Thm_LateralTheory_CohomologicalPurity_Bd_pb_sub
-- name    : LateralTheory.CohomologicalPurity.Bd.pb_sub
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:34:12.65364+00:00
-- url     : https://prove2.me/theorems/2e93e3cb-4d86-59e0-ba9f-453d7bfdd7d2
-- title:
--   Bd: pb sub
-- statement:
--   The Bd construction uses the pb sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafDeltaPf.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafDeltaPf.lean#L14-L15

import Definitions.hex_bf.hex_bf.Def_Development_EtaleCohomology_CohomologicalPurity_LeafBdCut
import Definitions.hex_f4.hex_e1.Def_Development_EtaleCohomology_CohomologicalPurity_LeafDeltaPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Bd
variable {R : Type} [CommRing R] {A B D : Cx R} {i : A ⟶ B} {l r : B ⟶ D} {I : Cx R}

theorem LateralTheory.CohomologicalPurity.Bd.pb_sub (f : A ⟶ B) {n : ℤ} (c c' : Cochain B I n) : pb f (c - c') = pb f c - pb f c' := by sorry
