-- Prove2me | Theorems.hex_3c.hex_75.Thm_GlobalTheory_CompanionTheory_HarmCone_mul_sg_self
-- name    : GlobalTheory.CompanionTheory.HarmCone.mul_sg_self
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T18:38:53.053475+00:00
-- url     : https://prove2.me/theorems/3c75d0a5-83eb-563c-91d2-316e6bdd9aa5
-- title:
--   Harm Cone: mul sg self
-- statement:
--   The Harm Cone construction uses the mul sg self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealFirstNilpotent.lean#L29-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealFirstNilpotent.lean#L29-L51

import Mathlib
import Definitions.hex_03.hex_ee.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_MuQMemHarmSet
import Definitions.hex_04.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealFirstNilpotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HarmCone
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.HarmCone.mul_sg_self (lev : Fin n → ℕ) (a b : Fin n) :
    ((lev a : ℝ) - lev b) * sg lev a b = -|(lev a : ℝ) - lev b| := by sorry
