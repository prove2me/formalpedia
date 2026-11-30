-- Prove2me | Theorems.hex_3e.hex_6e.Thm_GlobalTheory_T_ultrametric_det_norm_le
-- name    : GlobalTheory.T.ultrametric_det_norm_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:38:06.985725+00:00
-- url     : https://prove2.me/theorems/3e6e06c1-f9b6-41e4-9eab-381f7da805ca
-- title:
--   T: ultrametric det norm le
-- statement:
--   The T construction uses the ultrametric det norm le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/UltrametricDetNormLeStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/UltrametricDetNormLeStatement.lean#L8-L9

import Mathlib
import Definitions.hex_c3.hex_94.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_UltrametricDetNormLe
import Definitions.hex_92.hex_85.Def_Development_AutomorphicSpectrum_Definitions_AdelicLattices_FactPrimes
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_24.hex_95.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_UltrametricDetNormLeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.ultrametric_det_norm_le : ∀ (A : Type) [NormedField A] [IsUltrametricDist A] (I : Type) [Fintype I] [DecidableEq I] (M : Matrix I I A) (r : ℝ), 0 ≤ r → (∀ a b, ‖M a b‖ ≤ r) → ‖M.det‖ ≤ r ^ Fintype.card I := by sorry
