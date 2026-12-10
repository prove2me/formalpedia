-- Prove2me | Theorems.hex_47.hex_f7.Thm_P2M_GlobalTheory_CtrFil_filDR_succ_le__f2acee963653
-- name    : P2M_GlobalTheory_CtrFil_filDR_succ_le__f2acee963653
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T09:23:10.660572+00:00
-- url     : https://prove2.me/theorems/47f71f92-37e9-5af3-af9a-faee318fce58
-- title:
--   P2 M Global Theory Ctr Fil fil DR succ le  f2acee963653: P2 M Global Theory Ctr Fil fil DR succ le  f2acee963653
-- statement:
--   The P2 M Global Theory Ctr Fil fil DR succ le  f2acee963653 construction uses the P2 M Global Theory Ctr Fil fil DR succ le  f2acee963653 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContractionLieDerivativeDivPowerCompatFiltration.lean#L77-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContractionLieDerivativeDivPowerCompatFiltration.lean#L77-L78

import Mathlib
import Definitions.hex_bb.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivPowerCompatTwoFormDerivativeCompOneForm
import Definitions.hex_99.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivationDividedPowerFiltrationSuccLeStatement
import Definitions.hex_94.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContractionLieDerivativeDivPowerCompatFiltration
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

theorem P2M_GlobalTheory_CtrFil_filDR_succ_le__f2acee963653 (n : ℕ) : filDR R δ (n + 1) ≤ filDR R δ n := by sorry

alias «GlobalTheory».«CtrFil».«filDR_succ_le'» := P2M_GlobalTheory_CtrFil_filDR_succ_le__f2acee963653
