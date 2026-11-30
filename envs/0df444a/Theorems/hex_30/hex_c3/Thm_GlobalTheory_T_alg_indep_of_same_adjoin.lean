-- Prove2me | Theorems.hex_30.hex_c3.Thm_GlobalTheory_T_alg_indep_of_same_adjoin
-- name    : GlobalTheory.T.alg_indep_of_same_adjoin
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:14:30.432743+00:00
-- url     : https://prove2.me/theorems/30c39710-6256-48fb-b490-585837207121
-- title:
--   T: alg indep of same adjoin
-- statement:
--   The T construction uses the alg indep of same adjoin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/AlgIndepOfSameAdjoinStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/AlgIndepOfSameAdjoinStatement.lean#L5-L6

import Mathlib
import Definitions.hex_1d.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AlgIndepOfSameAdjoin
import Mathlib
import Definitions.hex_fe.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AlgIndepOfSameAdjoinStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.alg_indep_of_same_adjoin : ∀ (K L J : Type) [Field K] [Field L] [Algebra K L] [Finite J] (x y : J → L), AlgebraicIndependent K x → IntermediateField.adjoin K (Set.range x) = IntermediateField.adjoin K (Set.range y) → AlgebraicIndependent K y := by sorry
