-- Prove2me | Theorems.hex_25.hex_45.Thm_P2M_GlobalTheory_CtrFil_rel_le_filDR__5d9730311c81
-- name    : P2M_GlobalTheory_CtrFil_rel_le_filDR__5d9730311c81
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T06:13:47.566126+00:00
-- url     : https://prove2.me/theorems/25453595-e3a0-5ac5-9e4b-a49a05cabab1
-- title:
--   P2 M Global Theory Ctr Fil rel le fil DR  5d9730311c81: P2 M Global Theory Ctr Fil rel le fil DR  5d9730311c81
-- statement:
--   The P2 M Global Theory Ctr Fil rel le fil DR  5d9730311c81 construction uses the P2 M Global Theory Ctr Fil rel le fil DR  5d9730311c81 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContractionLieDerivativeDivPowerCompatFiltration.lean#L80-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContractionLieDerivativeDivPowerCompatFiltration.lean#L80-L80

import Mathlib
import Definitions.hex_bb.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivPowerCompatTwoFormDerivativeCompOneForm
import Definitions.hex_99.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivationDividedPowerFiltrationSuccLeStatement
import Definitions.hex_94.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContractionLieDerivativeDivPowerCompatFiltration
import Theorems.hex_d8.hex_a7.Thm_GlobalTheory_SS_ArcInf_TwoVar_rel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry KaehlerDifferential DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.CxCoh GlobalTheory.PDA GlobalTheory.PDForm GlobalTheory.SmoothLift
open GlobalTheory GlobalTheory.CtrFil
variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B] {J : Ideal B} (δ : DividedPowers J)
  (v : Derivation R B B)

theorem P2M_GlobalTheory_CtrFil_rel_le_filDR__5d9730311c81 (n : ℕ) : rel R δ ≤ filDR R δ n := by sorry

alias «GlobalTheory».«CtrFil».«rel_le_filDR'» := P2M_GlobalTheory_CtrFil_rel_le_filDR__5d9730311c81
