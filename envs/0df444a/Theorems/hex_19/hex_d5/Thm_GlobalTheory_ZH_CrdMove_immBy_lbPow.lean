-- Prove2me | Theorems.hex_19.hex_d5.Thm_GlobalTheory_ZH_CrdMove_immBy_lbPow
-- name    : GlobalTheory.ZH.CrdMove.immBy_lbPow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T08:15:57.429243+00:00
-- url     : https://prove2.me/theorems/19d5c4df-d8c4-5209-852a-3aa602f848d7
-- title:
--   Crd Move: imm By lb Pow
-- statement:
--   The Crd Move construction uses the imm By lb Pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ValRConstHom.lean#L36-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ValRConstHom.lean#L36-L99

import Mathlib
import Definitions.hex_87.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_EqOfValHomEq
import Definitions.hex_20.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_AppLESurjective
import Definitions.hex_87.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsSecKIsUnit
import Definitions.hex_a2.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsExtensionPullOver
import Definitions.hex_c1.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ValRConstHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.CrdMove
open GlobalTheory.VeryAmpleCharts GlobalTheory.ZH.CrdCalc GlobalTheory.FieldBaseChange

theorem GlobalTheory.ZH.CrdMove.immBy_lbPow (hA : Out.AmpleSt) (K : Type) [Field K] (P : Out.PolAV (Sp K)) (N : ℕ) (hN : 4 ≤ N) :
    ∃ (m : ℕ) (s : Fin (m + 1) → (lbPow P.L N).Sec), ImmBy P.A.hom (lbPow P.L N) s Set.univ := by sorry
