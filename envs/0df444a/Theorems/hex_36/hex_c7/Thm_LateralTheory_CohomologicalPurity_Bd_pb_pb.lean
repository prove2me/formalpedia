-- Prove2me | Theorems.hex_36.hex_c7.Thm_LateralTheory_CohomologicalPurity_Bd_pb_pb
-- name    : LateralTheory.CohomologicalPurity.Bd.pb_pb
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:27:49.538103+00:00
-- url     : https://prove2.me/theorems/36c7d6f9-5a22-51eb-8fe6-0341107306b5
-- title:
--   Bd: pb pb
-- statement:
--   The Bd construction uses the pb pb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafBdCut.lean#L45-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafBdCut.lean#L45-L46

import Definitions.hex_fb.hex_aa.Def_Development_EtaleCohomology_CohomologicalPurity_LeafIndExc
import Definitions.hex_bf.hex_bf.Def_Development_EtaleCohomology_CohomologicalPurity_LeafBdCut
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
variable {R : Type} [CommRing R] {A B D : Cx R}

theorem LateralTheory.CohomologicalPurity.Bd.pb_pb (f : A ⟶ B) (g : B ⟶ D) {I : Cx R} {n : ℤ} (c : Cochain D I n) : pb f (pb g c) = pb (f ≫ g) c := by sorry
