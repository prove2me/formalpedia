-- Prove2me | Theorems.hex_09.hex_29.Thm_GlobalTheory_FrameCont_continuous_gl
-- name    : GlobalTheory.FrameCont.continuous_gl
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T21:06:41.478437+00:00
-- url     : https://prove2.me/theorems/09297248-a896-5a14-9618-50f2a257786e
-- title:
--   Frame Cont: continuous gl
-- statement:
--   The Frame Cont construction uses the continuous gl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ContinuousSplitPlaceHermitianFrameGLEmbedding.lean#L106-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ContinuousSplitPlaceHermitianFrameGLEmbedding.lean#L106-L113

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_11.hex_7d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FrameTransport_InstIsModTopTens
import Definitions.hex_75.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousSplitPlaceHermitianFrameGLEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel ValuativeRel
open scoped Pointwise
noncomputable section
open GlobalTheory GlobalTheory.FrameCont
open Matrix
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {p : SplitPt D k} {S : HSp D} {n : Type} [Fintype n] [DecidableEq n]

theorem GlobalTheory.FrameCont.continuous_gl : ∀ (D : D7) (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (p : SplitPt D k) (S : HSp D) (n : Type) [Fintype n] [DecidableEq n] (β : Frame p S n), Continuous β.gl := by sorry
