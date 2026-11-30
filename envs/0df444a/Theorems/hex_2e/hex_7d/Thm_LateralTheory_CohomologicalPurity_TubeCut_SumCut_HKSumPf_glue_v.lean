-- Prove2me | Theorems.hex_2e.hex_7d.Thm_LateralTheory_CohomologicalPurity_TubeCut_SumCut_HKSumPf_glue_v
-- name    : LateralTheory.CohomologicalPurity.TubeCut.SumCut.HKSumPf.glue_v
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:43:47.8443+00:00
-- url     : https://prove2.me/theorems/2e7d55b7-c7f0-5371-891a-55c6b43f2b4e
-- title:
--   HKSum Pf: glue v
-- statement:
--   The HKSum Pf construction uses the glue v property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafHKSumPf.lean#L26-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafHKSumPf.lean#L26-L29

import Definitions.hex_1e.hex_24.Def_Development_EtaleCohomology_CohomologicalPurity_LeafSumPf
import Definitions.hex_b6.hex_0c.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHKSumPf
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut LateralTheory.CohomologicalPurity.TubeCut.SumCut LateralTheory.CohomologicalPurity.TubeCut.SumCut.HKSumPf
variable {R : Type} [CommRing R] {A : Type} {K : A → Cx R} {c : Cofan K}
variable {L : Cx R} {n : ℤ}

theorem LateralTheory.CohomologicalPurity.TubeCut.SumCut.HKSumPf.glue_v (hc : IsColimit c) (y : ∀ a, Cochain (K a) L n) (a : A) (p q : ℤ) (hpq : p + n = q) :
    (c.inj a).f p ≫ (glue hc y).v p q hpq = (y a).v p q hpq := by sorry
