-- Prove2me | Theorems.hex_27.hex_df.Thm_GlobalTheory_T_symplecticForm_offIdempotentPart_orthogonal_half
-- name    : GlobalTheory.T.symplecticForm_offIdempotentPart_orthogonal_half
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T22:33:09.289317+00:00
-- url     : https://prove2.me/theorems/27dfa8bb-aac4-591b-9766-b18d7b21f764
-- title:
--   T: symplectic Form off Idempotent Part orthogonal half
-- statement:
--   The T construction uses the symplectic Form off Idempotent Part orthogonal half property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SymplecticFormOffIdempotentPartOrthogonalHalfStatement.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SymplecticFormOffIdempotentPartOrthogonalHalfStatement.lean#L13-L14

import Mathlib
import Definitions.hex_8f.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SymplecticFormOffIdempotentPartOrthogonalHalf
import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_55.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SymplecticFormOffIdempotentPartOrthogonalHalfStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.symplecticForm_offIdempotentPart_orthogonal_half : ∀ (D : D7) (S T : HSp D) (P : Finset (Formalism.L2.DIV.Pl D.host.E)) (e : AE D), IsIdemSum e P → ∀ w x : WO S T, (IsHalf e x ∨ IsHalf (cA D e) x) → symplO S T ((1 - e - cA D e) • w) x = 0 := by sorry
