-- Prove2me | Theorems.hex_40.hex_61.Thm_Formalism_MainNotions_BridgeLemma_sqrt_two_mul_le_two_sq
-- name    : Formalism.MainNotions.BridgeLemma.sqrt_two_mul_le_two_sq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:06:20.979864+00:00
-- url     : https://prove2.me/theorems/4061e7fb-2598-4262-9ce7-016e88c926d0
-- title:
--   Bridge Lemma: sqrt two mul le two sq
-- statement:
--   The Bridge Lemma construction uses the sqrt two mul le two sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/SphericalFunctionIntegrableOfLocal.lean#L696-L709
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/SphericalFunctionIntegrableOfLocal.lean#L696-L709

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_d5.hex_fe.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionIntegrableOfLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData
attribute [instance] CData.hN CData.hI CData.hC CData.sN CData.sI CData.sC CData.sf
open Formalism.HermitianLatticeCounting.S7 (Ydat epsN)

theorem Formalism.MainNotions.BridgeLemma.sqrt_two_mul_le_two_sq {n q : ℕ} (hn : 1 ≤ n) (hq2 : q ^ 2 ≤ n) : Real.sqrt (2 * (q : ℝ)) ≤ 2 * (n : ℝ) ^ 2 := by sorry
