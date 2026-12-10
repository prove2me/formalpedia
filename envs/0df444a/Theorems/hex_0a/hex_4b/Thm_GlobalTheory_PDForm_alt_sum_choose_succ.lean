-- Prove2me | Theorems.hex_0a.hex_4b.Thm_GlobalTheory_PDForm_alt_sum_choose_succ
-- name    : GlobalTheory.PDForm.alt_sum_choose_succ
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T08:55:23.54455+00:00
-- url     : https://prove2.me/theorems/0a4b9275-b6ca-58ed-bf11-e144ef2ba2c9
-- title:
--   PDForm: alt sum choose succ
-- statement:
--   The PDForm construction uses the alt sum choose succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DividedPowerHomotopyOperatorValuesGenerators.lean#L48-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DividedPowerHomotopyOperatorValuesGenerators.lean#L48-L56

import Mathlib
import Definitions.hex_bb.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivPowerCompatTwoFormDerivativeCompOneForm
import Definitions.hex_b4.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivationContractionLieDerivativeDeRhamRules
import Definitions.hex_ea.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedPowerHomotopyOperatorValuesGenerators
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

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
open GlobalTheory GlobalTheory.PDForm

theorem GlobalTheory.PDForm.alt_sum_choose_succ (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * ((n + 1).choose (k + 1) : ℤ) = 1 := by sorry
