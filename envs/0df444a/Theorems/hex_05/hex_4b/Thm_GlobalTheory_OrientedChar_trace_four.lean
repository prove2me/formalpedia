-- Prove2me | Theorems.hex_05.hex_4b.Thm_GlobalTheory_OrientedChar_trace_four
-- name    : GlobalTheory.OrientedChar.trace_four
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T16:07:03.888369+00:00
-- url     : https://prove2.me/theorems/054b0858-e676-4dcd-b44d-c45569279a5e
-- title:
--   Oriented Char: trace four
-- statement:
--   The Oriented Char construction uses the trace four property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/StdCharacterHalfSymplecticFormRealPoint.lean#L25-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/StdCharacterHalfSymplecticFormRealPoint.lean#L25-L33

import Mathlib
import Definitions.hex_08.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_OmAtSmulRight
import Definitions.hex_ba.hex_10.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SymplecticValTauCompat
import Definitions.hex_8e.hex_73.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RealAdeleExtAndStandardCharacterFormula
import Definitions.hex_64.hex_05.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_StdCharacterHalfSymplecticFormRealPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FockCompare GlobalTheory.VacUnique
open GlobalTheory GlobalTheory.OrientedChar

theorem GlobalTheory.OrientedChar.trace_four {m n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ) (y : Matrix (Fin m) (Fin n) ℂ)
    (Q : Matrix (Fin m) (Fin m) ℂ) (x : Matrix (Fin m) (Fin n) ℂ) :
    (P * yᴴ * Q * x).trace = ∑ a, ∑ b, ∑ c, ∑ d, P a b * starRingEnd ℂ (y c b) * Q c d * x d a := by sorry
