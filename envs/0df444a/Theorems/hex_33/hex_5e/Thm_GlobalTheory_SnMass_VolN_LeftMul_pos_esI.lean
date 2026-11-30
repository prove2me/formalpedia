-- Prove2me | Theorems.hex_33.hex_5e.Thm_GlobalTheory_SnMass_VolN_LeftMul_pos_esI
-- name    : GlobalTheory.SnMass.VolN.LeftMul.pos_esI
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T02:01:11.623003+00:00
-- url     : https://prove2.me/theorems/335e0a8a-aa6d-55c4-8dd2-412bd1358c59
-- title:
--   Left Mul: pos es I
-- statement:
--   The Left Mul construction uses the pos es I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnipotentBlockEntriesMulOfHasFlagDepthAtLeast.lean#L20-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnipotentBlockEntriesMulOfHasFlagDepthAtLeast.lean#L20-L24

import Mathlib
import Definitions.hex_68.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsVolData
import Definitions.hex_84.hex_20.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentBlockEntriesMulOfHasFlagDepthAtLeast
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.SnMass GlobalTheory.SnMass.VolN
open scoped TensorProduct ENNReal nonZeroDivisors
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.VolN GlobalTheory.SnMass.VolN.LeftMul

theorem GlobalTheory.SnMass.VolN.LeftMul.pos_esI (k r : ℕ) (a : Fin r) : pos k r (esI k r a) = 2 * r - a.val := by sorry
