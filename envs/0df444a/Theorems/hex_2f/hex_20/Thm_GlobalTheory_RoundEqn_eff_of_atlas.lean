-- Prove2me | Theorems.hex_2f.hex_20.Thm_GlobalTheory_RoundEqn_eff_of_atlas
-- name    : GlobalTheory.RoundEqn.eff_of_atlas
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T13:44:22.651487+00:00
-- url     : https://prove2.me/theorems/2f202d64-905e-5875-8f15-52e0ad33ebca
-- title:
--   Round Eqn: eff of atlas
-- statement:
--   The Round Eqn construction uses the eff of atlas property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RoundedTwistLocalEquationChart.lean#L16-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RoundedTwistLocalEquationChart.lean#L16-L26

import Mathlib
import Definitions.hex_34.hex_a8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLifted
import Definitions.hex_a7.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CechFam
import Definitions.hex_37.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RoundedTwistLocalEquationChart
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace GlobalTheory GlobalTheory.DI GlobalTheory.LogDR GlobalTheory.Cartier
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RoundEqn
open GlobalTheory.Cartier.CartierDiv
variable {X : Scheme.{0}} [IsIntegral X]

theorem GlobalTheory.RoundEqn.eff_of_atlas {C : Type} {E : C → CartierDiv X} {n : ℕ} {ι : Type}
    (𝒜 : SncAtlas E n ι) (c : C) : (E c).Eff := by sorry
