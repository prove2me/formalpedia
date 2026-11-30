-- Prove2me | Theorems.hex_16.hex_cc.Thm_GlobalTheory_CompanionTheory_GelLevi_Eu_eq_zero
-- name    : GlobalTheory.CompanionTheory.GelLevi.Eu_eq_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T16:32:20.911515+00:00
-- url     : https://prove2.me/theorems/16cc5b90-b5bb-5da0-b275-f9aafa9d26e1
-- title:
--   Gel Levi: Eu eq zero
-- statement:
--   The Gel Levi construction uses the Eu eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GelfandOperatorNormal.lean#L371-L373
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GelfandOperatorNormal.lean#L371-L373

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_ea.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryMemGLs
import Definitions.hex_56.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandOperatorNormal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GelLevi
open GlobalTheory.CompanionTheory.RCalc (Pw)
open PositivityTheory.RgTw (Mat)
open PositivityTheory.RgBcC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem GlobalTheory.CompanionTheory.GelLevi.Eu_eq_zero {f : Mat n → V} {g : Mat n} (s : Bool) (a b : Fin n) (h1 : Rd (Matrix.single a b 1) f g = 0)
    (h2 : Rd (Matrix.single a b Complex.I) f g = 0) : Eu s a b f g = 0 := by sorry
