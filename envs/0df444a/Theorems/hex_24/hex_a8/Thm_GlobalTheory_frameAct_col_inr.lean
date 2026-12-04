-- Prove2me | Theorems.hex_24.hex_a8.Thm_GlobalTheory_frameAct_col_inr
-- name    : GlobalTheory.frameAct_col_inr
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:51:00.408717+00:00
-- url     : https://prove2.me/theorems/24a8fd16-4992-58c7-a5d1-ea61c6fe7b64
-- title:
--   Global Theory: frame Act col inr
-- statement:
--   The Global Theory construction uses the frame Act col inr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FrameActionMulEquivFiniteAdelicUnitary.lean#L49-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FrameActionMulEquivFiniteAdelicUnitary.lean#L49-L55

import Mathlib
import Definitions.hex_a9.hex_84.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LevelMatchIff
import Definitions.hex_f4.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryStabiliserOrthogonalSummand
import Definitions.hex_6c.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ColumnWittFrameBasisBlockGramStatement
import Definitions.hex_ab.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameActionMulEquivFiniteAdelicUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory
variable {R R' : Type} [CommRing R] [CommRing R']
  {N ι κ : Type} [Fintype N] [DecidableEq N] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {Q : Matrix N (ι ⊕ κ) R} {Qi : Matrix (ι ⊕ κ) N R}

theorem GlobalTheory.frameAct_col_inr (h2 : Qi * Q = 1) (y : Matrix ι ι R) (b : κ) :
    frameAct Q Qi y *ᵥ (fun i => Q i (Sum.inr b)) = fun i => Q i (Sum.inr b) := by sorry
