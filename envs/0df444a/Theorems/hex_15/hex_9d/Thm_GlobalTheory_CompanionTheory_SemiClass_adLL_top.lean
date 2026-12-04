-- Prove2me | Theorems.hex_15.hex_9d.Thm_GlobalTheory_CompanionTheory_SemiClass_adLL_top
-- name    : GlobalTheory.CompanionTheory.SemiClass.adLL_top
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:06:02.367892+00:00
-- url     : https://prove2.me/theorems/159d801d-891a-575d-b6ac-0f7b25aeaae6
-- title:
--   Semi Class: ad LL top
-- statement:
--   The Semi Class construction uses the ad LL top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SemisimpleClassificationReal.lean#L136-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SemisimpleClassificationReal.lean#L136-L172

import Mathlib
import Definitions.hex_bd.hex_22.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_LeviCommutantWordReduction
import Definitions.hex_c1.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CreqAnnqTopqSame
import Definitions.hex_3a.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SemisimpleClassificationReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open CompanionTheory.D.LK (Pos)
open CompanionTheory.RgExh.U (adC)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SemiClass
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.CompanionTheory.SemiClass.adLL_top {lev : Fin n → ℕ} {p q : Fin n} (hpq : lev p = lev q) (x : V) :
    adLL lev false p q (Pi.single (omU lev) x : Cq n V) =
      (∑ i : Pos n, if lev i.1.1 < lev i.1.2 then adC p q i i else 0) • (Pi.single (omU lev) x : Cq n V) := by sorry
