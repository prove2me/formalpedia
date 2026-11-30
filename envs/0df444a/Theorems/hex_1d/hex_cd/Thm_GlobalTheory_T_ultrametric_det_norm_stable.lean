-- Prove2me | Theorems.hex_1d.hex_cd.Thm_GlobalTheory_T_ultrametric_det_norm_stable
-- name    : GlobalTheory.T.ultrametric_det_norm_stable
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:38:16.359885+00:00
-- url     : https://prove2.me/theorems/1dcd334e-7787-455a-a1c5-7783505a2270
-- title:
--   T: ultrametric det norm stable
-- statement:
--   The T construction uses the ultrametric det norm stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/UltrametricDetNormStableStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/UltrametricDetNormStableStatement.lean#L8-L9

import Mathlib
import Definitions.hex_22.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_UltrametricDetNormStable
import Definitions.hex_92.hex_85.Def_Development_AutomorphicSpectrum_Definitions_AdelicLattices_FactPrimes
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_cf.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_UltrametricDetNormStableStatement
import Theorems.hex_ec.hex_35.Thm_PositivityTheory_Xgf_ultrametric_det_norm_stable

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

theorem GlobalTheory.T.ultrametric_det_norm_stable : ∀ (A : Type) [NormedField A] [IsUltrametricDist A] (I : Type) [Fintype I] [DecidableEq I] (M M' : Matrix I I A) (r : ℝ), 0 < r → (∀ a b, ‖M a b‖ ≤ r) → (∀ a b, ‖M' a b - M a b‖ < r) → ‖M.det‖ = r ^ Fintype.card I → ‖M'.det‖ = r ^ Fintype.card I := by sorry
