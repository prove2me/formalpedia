-- Prove2me | Theorems.hex_00.hex_3a.Thm_GlobalTheory_SnMass_RootUniq_bruhat
-- name    : GlobalTheory.SnMass.RootUniq.bruhat
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T02:01:34.937139+00:00
-- url     : https://prove2.me/theorems/003a3aab-86e4-5447-a423-13b52b388a8a
-- title:
--   Root Uniq: bruhat
-- statement:
--   The Root Uniq construction uses the bruhat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselRootMeasureIndependentOfChoices.lean#L122-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselRootMeasureIndependentOfChoices.lean#L122-L156

import Mathlib
import Definitions.hex_aa.hex_93.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NormalizedLocalScale
import Definitions.hex_72.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RootMeasureTransportDoubleCoset
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_76.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselRootMeasureIndependentOfChoices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp.RootMove
open scoped ENNReal
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.RootUniq

theorem GlobalTheory.SnMass.RootUniq.bruhat {m : ℕ} (p p' : Point ℂ m) (L U : Matrix (Fin m) (Fin m) ℂ) (hU : ∀ a, U a a = 1)
    (hL0 : ∀ a b, a < b → L a b = 0) (hL1 : ∀ a, L a a = 1) (h : ptMat p * U = L * ptMat p') :
    p = p' ∧ ∀ c d : Fin m, blockIdx p.1 c.val < blockIdx p.1 d.val → U c d = 0 := by sorry
