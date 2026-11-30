-- Prove2me | Theorems.hex_1a.hex_b0.Thm_Formalism_MainNotions_BridgeCSB_IsHaarOn_smul_nnreal
-- name    : Formalism.MainNotions.BridgeCSB.IsHaarOn.smul_nnreal
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T18:52:59.937981+00:00
-- url     : https://prove2.me/theorems/1ab0c781-cba0-5ec8-bf05-00b608a682db
-- title:
--   Is Haar On: smul nnreal
-- statement:
--   The Is Haar On construction uses the smul nnreal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeCSB.lean#L1171-L1183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeCSB.lean#L1171-L1183

import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_78.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.style.haveILetI false
open MeasureTheory Matrix
open scoped ENNReal NNReal
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeCSB
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.QuantumDeterminants.WeylGroupFacts
variable {k r : ℕ}
open MeasureTheory.Measure

theorem Formalism.MainNotions.BridgeCSB.IsHaarOn.smul_nnreal {S : Set (Mat k r)} {μ : Measure (Mt k r)} (h : IsHaarOn S μ) {a : ℝ≥0} (ha : a ≠ 0) :
    IsHaarOn S (a • μ) := by sorry
