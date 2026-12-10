-- Prove2me | Theorems.hex_21.hex_1b.Thm_P2M_GlobalTheory_PDForm_fil_mul_mem__1b2bd31d6e6f
-- name    : P2M_GlobalTheory_PDForm_fil_mul_mem__1b2bd31d6e6f
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T09:25:20.307168+00:00
-- url     : https://prove2.me/theorems/211b5b68-3ff7-549d-a901-a9d11fb381e6
-- title:
--   P2 M Global Theory PDForm fil mul mem  1b2bd31d6e6f: P2 M Global Theory PDForm fil mul mem  1b2bd31d6e6f
-- statement:
--   The P2 M Global Theory PDForm fil mul mem  1b2bd31d6e6f construction uses the P2 M Global Theory PDForm fil mul mem  1b2bd31d6e6f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DivPowerCompatRelFiltrationTwoSidedRelEqBotOfBas.lean#L55-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DivPowerCompatRelFiltrationTwoSidedRelEqBotOfBas.lean#L55-L65

import Mathlib
import Definitions.hex_bb.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivPowerCompatTwoFormDerivativeCompOneForm
import Definitions.hex_82.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsUniqueIsConnOfLift_a61e269281e73a94
import Definitions.hex_59.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivPowerCompatRelFiltrationTwoSidedRelEqBotOfBas
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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

theorem P2M_GlobalTheory_PDForm_fil_mul_mem__1b2bd31d6e6f {m n : ℕ} {a b : B} (ha : a ∈ fil δ m) (hb : b ∈ fil δ n) : a * b ∈ fil δ (m + n) := by sorry

alias «GlobalTheory».«PDForm».«fil_mul_mem'» := P2M_GlobalTheory_PDForm_fil_mul_mem__1b2bd31d6e6f
