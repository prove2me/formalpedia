-- Prove2me | Theorems.hex_16.hex_26.Thm_LateralTheory_CohomologicalPurity_TubeCut_imSv_zero
-- name    : LateralTheory.CohomologicalPurity.TubeCut.imSv_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:55:01.326884+00:00
-- url     : https://prove2.me/theorems/16269e2c-6541-581b-bb0f-aa0f3291a2d7
-- title:
--   Tube Cut: im Sv zero
-- statement:
--   The Tube Cut construction uses the im Sv zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafAugSurjPf.lean#L64-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafAugSurjPf.lean#L64-L68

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

theorem LateralTheory.CohomologicalPurity.TubeCut.imSv_zero {K L : PCx R} (φ : K ⟶ L) (n : ℕ) {T : Scheme.{0}} :
    imSv φ n (0 : (L.X n).obj (op T)) = ⊤ := by sorry
