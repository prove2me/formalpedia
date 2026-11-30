-- Prove2me | Theorems.hex_17.hex_61.Thm_Formalism_MainNotions_BridgeLemma_pow_neg_pos_and_mul_le_one
-- name    : Formalism.MainNotions.BridgeLemma.pow_neg_pos_and_mul_le_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T18:59:16.157172+00:00
-- url     : https://prove2.me/theorems/1761ff4e-74bd-58ed-80f3-c01296ee54f1
-- title:
--   Bridge Lemma: pow neg pos and mul le one
-- statement:
--   The Bridge Lemma construction uses the pow neg pos and mul le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/SphericalFunctionIntegrableOfLocal.lean#L711-L724
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/SphericalFunctionIntegrableOfLocal.lean#L711-L724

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

theorem Formalism.MainNotions.BridgeLemma.pow_neg_pos_and_mul_le_one {n q : ℕ} {Y C₁ : ℝ} (hq : 1 ≤ q) (hC₁ : 1 ≤ C₁) (hn : 1 ≤ n) (hY : 2 * (n : ℝ) ≤ Y) :
    0 < Y ^ (-(C₁ * q)) ∧ (n : ℝ) * Y ^ (-(C₁ * q)) ≤ 1 := by sorry
