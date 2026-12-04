-- Prove2me | Theorems.hex_31.hex_08.Thm_GlobalTheory_AdjDatumMove_adj_move
-- name    : GlobalTheory.AdjDatumMove.adj_move
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:16:02.441197+00:00
-- url     : https://prove2.me/theorems/310878f9-b13e-5038-9d4b-c6c765df167a
-- title:
--   Adj Datum Move: adj move
-- statement:
--   The Adj Datum Move construction uses the adj move property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AdjointHalfDatumStabilizerPairMove.lean#L76-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AdjointHalfDatumStabilizerPairMove.lean#L76-L83

import Mathlib
import Definitions.hex_34.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsDetInt
import Definitions.hex_7b.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdjointHalfDatumStabilizerPairMove
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.VecInv
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.AdjDatumMove
variable {κ : Type} [CommRing κ] {n r : ℕ}

theorem GlobalTheory.AdjDatumMove.adj_move {A : Type} [CommRing A] (c : A →+* A) {a b : ℕ} (G' g gi : Matrix (Fin a) (Fin a) A)
    (H h hi : Matrix (Fin b) (Fin b) A) (x : Matrix (Fin b) (Fin a) A)
    (h1 : G' * (gi.map c).transpose = g * G') (h2 : H * hi = (h.map c).transpose * H) :
    G' * ((h * x * gi).map c).transpose * H = g * (G' * (x.map c).transpose * H) * hi := by sorry
