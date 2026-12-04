-- Prove2me | Theorems.hex_43.hex_54.Thm_GlobalTheory_RowClaim_toPair_mul
-- name    : GlobalTheory.RowClaim.toPair_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T13:38:41.353839+00:00
-- url     : https://prove2.me/theorems/4354d68a-a58f-5c92-9621-72da13ef005f
-- title:
--   Row Claim: to Pair mul
-- statement:
--   The Row Claim construction uses the to Pair mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/KerMovedVec.lean#L13-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/KerMovedVec.lean#L13-L15

import Mathlib
import Definitions.hex_85.hex_c5.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_StepUnfold
import Definitions.hex_16.hex_11.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_KerMovedVec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames
open GlobalTheory GlobalTheory.RowClaim
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc} {W : G.Weil} {U : Set T}

theorem GlobalTheory.RowClaim.toPair_mul (p : Pair T) (g g' : GA D (G.V p.small)) (h h' : GA D (G.V p.big)) :
    G.toPair p (g * g') (h * h') = G.toPair p g h * G.toPair p g' h' := by sorry
