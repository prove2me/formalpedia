-- Prove2me | Theorems.hex_35.hex_0f.Thm_LateralTheory_CohomologicalPurity_ChartCut_kd_span
-- name    : LateralTheory.CohomologicalPurity.ChartCut.kd_span
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:32:27.624663+00:00
-- url     : https://prove2.me/theorems/350fa986-98ac-5211-a051-967d475418a7
-- title:
--   Chart Cut: kd span
-- statement:
--   The Chart Cut construction uses the kd span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafCoordPf.lean#L8-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafCoordPf.lean#L8-L25

import Definitions.hex_83.hex_99.Def_Development_EtaleCohomology_CohomologicalPurity_LeafChartCut
import Definitions.hex_ca.hex_4d.Def_Development_EtaleCohomology_CohomologicalPurity_LeafCoordPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.ChartCut

theorem LateralTheory.CohomologicalPurity.ChartCut.kd_span {R A A' : Type} [CommRing R] [CommRing A] [CommRing A'] [Algebra R A] [Algebra A A']
    [Algebra R A'] [IsScalarTower R A A'] (f : A) [IsLocalization.Away f A'] (N : Submodule A' Ω[A'⁄R])
    (hN : ∀ a : A, KaehlerDifferential.D R A' (algebraMap A A' a) ∈ N) : N = ⊤ := by sorry
