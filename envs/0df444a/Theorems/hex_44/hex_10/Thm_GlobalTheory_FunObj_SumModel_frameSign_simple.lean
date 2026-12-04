-- Prove2me | Theorems.hex_44.hex_10.Thm_GlobalTheory_FunObj_SumModel_frameSign_simple
-- name    : GlobalTheory.FunObj.SumModel.frameSign_simple
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:15:20.480464+00:00
-- url     : https://prove2.me/theorems/44105537-06e2-5c70-a1a4-1faa92f87965
-- title:
--   Sum Model: frame Sign simple
-- statement:
--   The Sum Model construction uses the frame Sign simple property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/FrameSignSimple.lean#L19-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/FrameSignSimple.lean#L19-L28

import Mathlib
import Definitions.hex_5f.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InvVolConjLevelOne
import Definitions.hex_c9.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueIsFunForm
import Definitions.hex_14.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FrameSignSimple
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct nonZeroDivisors
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.SumModel
open GlobalTheory.ChiGrid Formalism.L2.Host Formalism.L2.DIV
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts}

theorem GlobalTheory.FunObj.SumModel.frameSign_simple {R : Type} [CommRing R] (n n' : Matrix (Fin 5) (Fin 5) R)
    (hn : ∀ i j, j ≤ i → n i j = if i = j then 1 else 0) (hn' : ∀ i j, j ≤ i → n' i j = if i = j then 1 else 0)
    (h : n'ᵀ * antiDiagonalSignGramMatrix 5 (-1 : R) * n = antiDiagonalSignGramMatrix 5 (-1 : R)) :
    (n 0 1 - n' 0 1) + (n 1 2 - n' 1 2) =
      ∑ p : Fin 4, frameSign R 5 p.castSucc * n p.castSucc p.succ * frameSign R 5 p.succ := by sorry
