-- Prove2me | Theorems.hex_16.hex_85.Thm_GlobalTheory_SW_InvKill_invFam_eval
-- name    : GlobalTheory.SW.InvKill.invFam_eval
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:48:27.944566+00:00
-- url     : https://prove2.me/theorems/1685de96-8e39-5909-97a4-a72dd472a3e7
-- title:
--   Inv Kill: inv Fam eval
-- statement:
--   The Inv Kill construction uses the inv Fam eval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/InvariantPolyDerivKillsDoubledHeatSolution.lean#L237-L251
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/InvariantPolyDerivKillsDoubledHeatSolution.lean#L237-L251

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_74.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_MemAnalyticAtZeroOfEventuallyDifferentiableAt
import Definitions.hex_7d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_DifferentiablePolyDeriv
import Definitions.hex_1c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DblZMemHn
import Definitions.hex_a6.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_PolyDerivEqSumList
import Definitions.hex_ad.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_InvariantPolynomialEqAevalPairingsStatement
import Definitions.hex_38.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_PolyDerivPairingEqZeroOfIsHeatStatement
import Definitions.hex_a6.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_InvariantPolyDerivKillsDoubledHeatSolution
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.InvKill
noncomputable section
open MvPolynomial
variable {T J : Type} [Fintype T] [Fintype J] {n r g p q : ℕ}
omit [Fintype T]

theorem GlobalTheory.SW.InvKill.invFam_eval {P : J → Harm.Poly ℂ T p q (Fin n)} (hP : InvFam P)
    {u : T → Matrix (Fin n) (Fin n) ℂ} (hu : ∀ t, u t ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (z w z' w' : Harm.Var T p q (Fin n) → ℂ)
    (hz : ∀ t ρ k, z' (t, ρ, k) = ∑ l, uc u t ρ.isLeft k l * z (t, ρ, l))
    (hw : ∀ t ρ k, w' (t, ρ, k) = ∑ l, uc u t ρ.isRight k l * w (t, ρ, l)) :
    ∑ j, eval z' (P j) * eval w' (barP (P j)) = ∑ j, eval z (P j) * eval w (barP (P j)) := by sorry
