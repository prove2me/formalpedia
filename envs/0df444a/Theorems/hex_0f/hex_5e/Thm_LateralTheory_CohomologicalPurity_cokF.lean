-- Prove2me | Theorems.hex_0f.hex_5e.Thm_LateralTheory_CohomologicalPurity_cokF
-- name    : LateralTheory.CohomologicalPurity.cokF
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:49:55.472237+00:00
-- url     : https://prove2.me/theorems/0f5e7726-f5a8-5095-a82c-4a108917b6e3
-- title:
--   Cohomological Purity: cok F
-- statement:
--   The Cohomological Purity construction uses the cok F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafExcDegPf.lean#L80-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafExcDegPf.lean#L80-L89

import Definitions.hex_8a.hex_45.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcFormalPf
import Definitions.hex_d8.hex_3d.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcDegPf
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
open LateralTheory LateralTheory.CohomologicalPurity

theorem LateralTheory.CohomologicalPurity.cokF {C D : Type*} [Category C] [Abelian C] [Category D] [Abelian D] (F : C ⥤ D)
    [F.PreservesZeroMorphisms] [PreservesColimitsOfShape WalkingParallelPair F] {A B A' B' : C}
    (f : A ⟶ B) (f' : A' ⟶ B') (a : A ⟶ A') (b : B ⟶ B') (w : f ≫ b = a ≫ f')
    (hi : IsIso (cokernel.map (F.map f) (F.map f') (F.map a) (F.map b) (by rw [← F.map_comp, w, F.map_comp]))) :
    IsIso (F.map (cokernel.map f f' a b w)) := by sorry
