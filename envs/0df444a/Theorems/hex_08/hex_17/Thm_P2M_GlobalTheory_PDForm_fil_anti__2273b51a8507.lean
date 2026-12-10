-- Prove2me | Theorems.hex_08.hex_17.Thm_P2M_GlobalTheory_PDForm_fil_anti__2273b51a8507
-- name    : P2M_GlobalTheory_PDForm_fil_anti__2273b51a8507
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T09:22:15.1746+00:00
-- url     : https://prove2.me/theorems/08174d9f-63bc-5d3b-8fe9-910da553ca52
-- title:
--   P2 M Global Theory PDForm fil anti  2273b51a8507: P2 M Global Theory PDForm fil anti  2273b51a8507
-- statement:
--   The P2 M Global Theory PDForm fil anti  2273b51a8507 construction uses the P2 M Global Theory PDForm fil anti  2273b51a8507 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DivPowerCompatRelFiltrationTwoSidedRelEqBotOfBas.lean#L52-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DivPowerCompatRelFiltrationTwoSidedRelEqBotOfBas.lean#L52-L53

import Mathlib
import Definitions.hex_bb.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivPowerCompatTwoFormDerivativeCompOneForm
import Definitions.hex_82.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsUniqueIsConnOfLift_a61e269281e73a94
import Definitions.hex_59.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivPowerCompatRelFiltrationTwoSidedRelEqBotOfBas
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
open CategoryTheory AlgebraicGeometry KaehlerDifferential DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
  GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.CxCoh GlobalTheory.PDA GlobalTheory.PDForm GlobalTheory.SmoothLift
open GlobalTheory GlobalTheory.PDForm
variable {B : Type} [CommRing B] {J : Ideal B} (δ : DividedPowers J)

theorem P2M_GlobalTheory_PDForm_fil_anti__2273b51a8507 {m n : ℕ} (h : m ≤ n) : fil δ n ≤ fil δ m := by sorry

alias «GlobalTheory».«PDForm».«fil_anti'» := P2M_GlobalTheory_PDForm_fil_anti__2273b51a8507
