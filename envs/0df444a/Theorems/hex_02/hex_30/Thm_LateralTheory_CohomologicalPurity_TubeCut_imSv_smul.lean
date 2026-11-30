-- Prove2me | Theorems.hex_02.hex_30.Thm_LateralTheory_CohomologicalPurity_TubeCut_imSv_smul
-- name    : LateralTheory.CohomologicalPurity.TubeCut.imSv_smul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:54:55.630421+00:00
-- url     : https://prove2.me/theorems/02302855-a4f6-552e-b797-1733d5d2a36e
-- title:
--   Tube Cut: im Sv smul
-- statement:
--   The Tube Cut construction uses the im Sv smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafAugSurjPf.lean#L59-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafAugSurjPf.lean#L59-L62

import Definitions.hex_83.hex_b6.Def_Development_EtaleCohomology_CohomologicalPurity_LeafAugLocalPf
import Definitions.hex_6b.hex_d4.Def_Development_EtaleCohomology_CohomologicalPurity_LeafAugSurjPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut
variable {R : Type} [CommRing R]

theorem LateralTheory.CohomologicalPurity.TubeCut.imSv_smul {K L : PCx R} (φ : K ⟶ L) (n : ℕ) {T : Scheme.{0}} (y : (L.X n).obj (op T)) (r : ULift.{1} R) :
    imSv φ n y ≤ imSv φ n (r • y) := by sorry
