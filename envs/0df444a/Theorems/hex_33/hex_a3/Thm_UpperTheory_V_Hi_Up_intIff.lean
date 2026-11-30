-- Prove2me | Theorems.hex_33.hex_a3.Thm_UpperTheory_V_Hi_Up_intIff
-- name    : UpperTheory.V.Hi.Up.intIff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:28:58.46976+00:00
-- url     : https://prove2.me/theorems/33a3e1c3-6ee2-5856-b483-07ffa6b3068c
-- title:
--   Up: int Iff
-- statement:
--   The Up construction uses the int Iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeckeAlgebras/UpOperatorEigenvalues/EigChar.lean#L89-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeckeAlgebras/UpOperatorEigenvalues/EigChar.lean#L89-L101

import Definitions.hex_82.hex_71.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_HeckeCommRing
import Definitions.hex_b1.hex_68.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_HeckeRestr
import Definitions.hex_32.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_HeckeModel
import Definitions.hex_79.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_NormLtOne
import Definitions.hex_9a.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_UpOperatorEigenvalues_EigChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing UpperTheory.V.Hi Matrix
open UpperTheory UpperTheory.V UpperTheory.V.Hi UpperTheory.V.Hi.Up

theorem UpperTheory.V.Hi.Up.intIff {l : ℕ} [Fact l.Prime] (x : PadicAlgCl l) : IsIntegral ℤ_[l] x ↔ ‖x‖ ≤ 1 := by sorry
