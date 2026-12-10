-- Prove2me | Theorems.hex_35.hex_f3.Thm_P2M_GlobalTheory_CtrFil_ctr_algebraMap__2838ca1527dd
-- name    : P2M_GlobalTheory_CtrFil_ctr_algebraMap__2838ca1527dd
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T06:16:16.895727+00:00
-- url     : https://prove2.me/theorems/35f39a0f-a1d3-5a21-9308-f3840d454627
-- title:
--   P2 M Global Theory Ctr Fil ctr algebra Map  2838ca1527dd: P2 M Global Theory Ctr Fil ctr algebra Map  2838ca1527dd
-- statement:
--   The P2 M Global Theory Ctr Fil ctr algebra Map  2838ca1527dd construction uses the P2 M Global Theory Ctr Fil ctr algebra Map  2838ca1527dd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContractionLieDerivativeDivPowerCompatFiltration.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContractionLieDerivativeDivPowerCompatFiltration.lean#L15-L16

import Mathlib
import Definitions.hex_bb.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivPowerCompatTwoFormDerivativeCompOneForm
import Definitions.hex_99.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivationDividedPowerFiltrationSuccLeStatement
import Definitions.hex_94.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContractionLieDerivativeDivPowerCompatFiltration
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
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
open CategoryTheory AlgebraicGeometry KaehlerDifferential DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.CxCoh GlobalTheory.PDA GlobalTheory.PDForm GlobalTheory.SmoothLift
open GlobalTheory GlobalTheory.CtrFil
variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B]

theorem P2M_GlobalTheory_CtrFil_ctr_algebraMap__2838ca1527dd (v : Derivation R B B) (b : B) : ctr v (algebraMap B (DR R B) b) = 0 := by sorry

alias «GlobalTheory».«CtrFil».«ctr_algebraMap'» := P2M_GlobalTheory_CtrFil_ctr_algebraMap__2838ca1527dd
