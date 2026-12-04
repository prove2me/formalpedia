-- Prove2me | Theorems.hex_12.hex_44.Thm_UpperTheory_Top_hostQ
-- name    : UpperTheory.Top.hostQ
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:28:29.378507+00:00
-- url     : https://prove2.me/theorems/12449b03-5e55-5fe6-8fd9-b5dcfd129cb8
-- title:
--   Top: host Q
-- statement:
--   The Top construction uses the host Q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CharacterBoxes/SmallestPrimePolynomialBound.lean#L64-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CharacterBoxes/SmallestPrimePolynomialBound.lean#L64-L102

import Definitions.hex_41.hex_86.Def_Development_AutomorphicArithmetic_CharacterBoxes_Supply
import Definitions.hex_20.hex_27.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LogCondLeThree
import Definitions.hex_f9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NcardPrimesOverOfStabilizer
import Definitions.hex_af.hex_30.Def_Development_AutomorphicArithmetic_CharacterBoxes_SmallestPrimePolynomialBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.HC GlobalTheory.EX UpperTheory.Top
open GlobalTheory.EX.DC UpperTheory.Top.PolynomialHostPrimeBound

theorem UpperTheory.Top.hostQ :
    SmallPrimeOne → ∀ (la : ℝ) (G : FReq), HostExW la G.req → DC.HostExQW la G.req := by sorry
