-- Prove2me | Theorems.hex_21.hex_e2.Thm_GlobalTheory_PDForm_LiftRes_smoothLift_degreeOneRes_totalDifferentialZero
-- name    : GlobalTheory.PDForm.LiftRes.smoothLift_degreeOneRes_totalDifferentialZero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T11:53:46.358001+00:00
-- url     : https://prove2.me/theorems/21e28d24-a111-584b-8af4-569872e3b6b4
-- title:
--   Lift Res: smooth Lift degree One Res total Differential Zero
-- statement:
--   The Lift Res construction uses the smooth Lift degree One Res total Differential Zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompatibleFormsCochainsEqDeRhamCochainsSmoothLif.lean#L176-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompatibleFormsCochainsEqDeRhamCochainsSmoothLif.lean#L176-L180

import Mathlib
import Definitions.hex_bb.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivPowerCompatTwoFormDerivativeCompOneForm
import Definitions.hex_fc.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivPowerCompatRelFiltrationTwoSidedRelEqBotOfBasStatement
import Definitions.hex_61.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompatibleFormsCochainsEqDeRhamCochainsSmoothLif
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
open GlobalTheory GlobalTheory.PDForm GlobalTheory.PDForm.LiftRes
variable {D : Data} (Λ : Lift D)

theorem GlobalTheory.PDForm.LiftRes.smoothLift_degreeOneRes_totalDifferentialZero (g : Tot0 (OAff D.s)) : Λ.Res1 ((KL Λ).D0 fun U ↦ Λ.e U (g U)) (dTot0 _ g) := by sorry
