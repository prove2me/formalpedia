-- Prove2me | Theorems.hex_14.hex_7b.Thm_LateralTheory_CohomologicalPurity_TubeCut_hsRP
-- name    : LateralTheory.CohomologicalPurity.TubeCut.hsRP
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:44:23.719329+00:00
-- url     : https://prove2.me/theorems/147b0c0e-b59e-4d4b-b24f-ea7a4a073109
-- title:
--   Tube Cut: hs RP
-- statement:
--   The Tube Cut construction uses the hs RP property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafHKSplitPf.lean#L57-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafHKSplitPf.lean#L57-L59

import Definitions.hex_8a.hex_6c.Def_Development_EtaleCohomology_CohomologicalPurity_LeafRelPf
import Definitions.hex_a4.hex_61.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHKSplitPf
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut
variable {C : Type*} [Category C] [Abelian C] {A B D Q I : CochainComplex C ℤ}

theorem LateralTheory.CohomologicalPurity.TubeCut.hsRP {r : B ⟶ D} {p : D ⟶ Q} (hr : r ≫ p = 0) {m : ℤ} (z : Cochain Q I m) :
    (Cochain.ofHom r).comp ((Cochain.ofHom p).comp z (zero_add m)) (zero_add m) = 0 := by sorry
