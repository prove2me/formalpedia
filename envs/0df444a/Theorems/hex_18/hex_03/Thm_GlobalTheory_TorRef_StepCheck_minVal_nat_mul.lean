-- Prove2me | Theorems.hex_18.hex_03.Thm_GlobalTheory_TorRef_StepCheck_minVal_nat_mul
-- name    : GlobalTheory.TorRef.StepCheck.minVal_nat_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:31:14.565561+00:00
-- url     : https://prove2.me/theorems/180356c4-d980-5568-ac53-e5ed457126e6
-- title:
--   Step Check: min Val nat mul
-- statement:
--   The Step Check construction uses the min Val nat mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/FormAtIdOfIsMonomial.lean#L21-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/FormAtIdOfIsMonomial.lean#L21-L36

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_8c.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FormAtIdOfIsMonomial
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan
open GlobalTheory GlobalTheory.TorRef GlobalTheory.TorRef.StepCheck
variable {O : Type} [CommRing O]

theorem GlobalTheory.TorRef.StepCheck.minVal_nat_mul (n k : ℕ) (B : (Fin n → O) → (Fin n → O) → ℝ) :
    (InvFun.minVal O).toFun n (fun a b => k * B a b) = k * (InvFun.minVal O).toFun n B := by sorry
