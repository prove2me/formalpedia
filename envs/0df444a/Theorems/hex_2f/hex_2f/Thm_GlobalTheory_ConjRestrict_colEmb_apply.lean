-- Prove2me | Theorems.hex_2f.hex_2f.Thm_GlobalTheory_ConjRestrict_colEmb_apply
-- name    : GlobalTheory.ConjRestrict.colEmb_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:24:49.084449+00:00
-- url     : https://prove2.me/theorems/2f2f54fc-cf9e-5b90-b4a1-b7c555b46e3c
-- title:
--   Conj Restrict: col Emb apply
-- statement:
--   The Conj Restrict construction uses the col Emb apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TaylorConjugateTangentSpacePadZeroColumns.lean#L33-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TaylorConjugateTangentSpacePadZeroColumns.lean#L33-L34

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_44.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableComb
import Definitions.hex_23.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TaylorCoeffConjugateSeries
import Definitions.hex_37.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TaylorConjugateTangentSpacePadZeroColumns
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.GalTheta
open scoped BigOperators
open GlobalTheory GlobalTheory.ConjRestrict

theorem GlobalTheory.ConjRestrict.colEmb_apply (D : D7) (N N' m : ℕ) (k : D.what₂.Tau × Fin N' × Fin N) :
    colEmb D N N' m k = (k.1, k.2.1, Fin.castAdd m k.2.2) := by sorry
