-- Prove2me | Theorems.hex_12.hex_07.Thm_UpperTheory_V_UnitaryThreeInertia_TorStep_isDiag_GG_mul
-- name    : UpperTheory.V.UnitaryThreeInertia.TorStep.isDiag_GG_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T13:12:37.400953+00:00
-- url     : https://prove2.me/theorems/12070af0-3683-4f1a-87d5-d98076e6aacf
-- title:
--   Tor Step: is Diag GG mul
-- statement:
--   The Tor Step construction uses the is Diag GG mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/TorStep.lean#L72-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/TorStep.lean#L72-L81

import Definitions.hex_fb.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_IsCharZeroPt
import Definitions.hex_bd.hex_4b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_TorStep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix IsLocalRing ReciprocityTheory.Gal UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.UnitaryThreeInertia
open UpperTheory UpperTheory.V UpperTheory.V.UnitaryThreeInertia UpperTheory.V.UnitaryThreeInertia.TorStep
variable {R : Type} [CommRing R]

theorem UpperTheory.V.UnitaryThreeInertia.TorStep.isDiag_GG_mul [Finite R] {z w : GG 3 R} (hz : z.mat.IsDiag) (hw : w.mat.IsDiag) : (z * w).mat.IsDiag := by sorry
