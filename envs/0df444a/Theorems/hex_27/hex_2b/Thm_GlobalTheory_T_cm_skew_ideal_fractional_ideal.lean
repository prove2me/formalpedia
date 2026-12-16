-- Prove2me | Theorems.hex_27.hex_2b.Thm_GlobalTheory_T_cm_skew_ideal_fractional_ideal
-- name    : GlobalTheory.T.cm_skew_ideal_fractional_ideal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T12:40:49.298482+00:00
-- url     : https://prove2.me/theorems/272b8fdc-4f0b-58f5-834d-f4d8eccaa869
-- title:
--   T: cm skew ideal fractional ideal
-- statement:
--   The T construction uses the cm skew ideal fractional ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmSkewIdealFractionalIdealStatement.lean#L9-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmSkewIdealFractionalIdealStatement.lean#L9-L11

import Mathlib
import Definitions.hex_37.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmSkewIdealFractionalIdeal
import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_c0.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_PolarisationModuleIndex
import Definitions.hex_2b.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmSkewIdealFractionalIdealStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CMVal GlobalTheory.LatJet GlobalTheory.RealMult
open GlobalTheory.IndefiniteRowSideFullHecke.PolarisationModuleIndex (latMod polMod dualLat TrInt bar)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.cm_skew_ideal_fractional_ideal : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (M : Submodule (OF E) E) (ξ : E), ξ ≠ 0 → bar ξ = -ξ →
    (∀ m ∈ M, bar m = -m) → IsUnit M → ∃ 𝔠 : FracId (FR E), ∀ a : FR E, a ∈ 𝔠.elt ↔ (a : E) * ξ ∈ M := by sorry
