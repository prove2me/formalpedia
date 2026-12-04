-- Prove2me | Theorems.hex_1c.hex_86.Thm_GlobalTheory_KJInf_VnStable_fg_prodS
-- name    : GlobalTheory.KJInf.VnStable.fg_prodS
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T03:09:47.862058+00:00
-- url     : https://prove2.me/theorems/1c863e35-63e1-5a8a-ab03-877ff0cebd48
-- title:
--   Vn Stable: fg prod S
-- statement:
--   The Vn Stable construction uses the fg prod S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/WeylDeterminantTwistTensorFiniteDimensionalStabl.lean#L46-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/WeylDeterminantTwistTensorFiniteDimensionalStabl.lean#L46-L51

import Mathlib
import Definitions.hex_43.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EvalAtOneExtremalMul
import Definitions.hex_e9.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DelSqIrreducibleUnitary
import Definitions.hex_85.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeylDeterminantTwistTensorFiniteDimensionalStabl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions Formalism.L2.Forms Formalism.L2.Ker GlobalTheory.KJInf MeasureTheory
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.KJInf GlobalTheory.KJInf.VnStable
variable {ι : Type} [Fintype ι] {a : ℕ}

theorem GlobalTheory.KJInf.VnStable.fg_prodS {A : Type} [CommRing A] [Algebra ℂ A] (s : Finset ι) (M : ι → Submodule ℂ A)
    (h : ∀ τ, (M τ).FG) : (∏ τ ∈ s, M τ).FG := by sorry
