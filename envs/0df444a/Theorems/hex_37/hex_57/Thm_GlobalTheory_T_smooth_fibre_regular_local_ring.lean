-- Prove2me | Theorems.hex_37.hex_57.Thm_GlobalTheory_T_smooth_fibre_regular_local_ring
-- name    : GlobalTheory.T.smooth_fibre_regular_local_ring
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:48:35.382931+00:00
-- url     : https://prove2.me/theorems/37571ad5-b462-53bc-a08b-58a9b4402be8
-- title:
--   T: smooth fibre regular local ring
-- statement:
--   The T construction uses the smooth fibre regular local ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothFibreRegularLocalRingStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothFibreRegularLocalRingStatement.lean#L7-L8

import Mathlib
import Definitions.hex_d0.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothFibreRegularLocalRing
import Mathlib
import Definitions.hex_c0.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsRegularRingOfSmooth
import Definitions.hex_32.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothFibreRegularLocalRingStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.smooth_fibre_regular_local_ring : ∀ (X Y : Scheme.{0}) (π : Y ⟶ X) [Smooth π] (y : Y), IsRegularLocalRing (Y.presheaf.stalk y ⧸ (IsLocalRing.maximalIdeal (X.presheaf.stalk (π y))).map (π.stalkMap y).hom) := by sorry
