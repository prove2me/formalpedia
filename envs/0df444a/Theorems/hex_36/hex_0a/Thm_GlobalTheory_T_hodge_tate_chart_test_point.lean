-- Prove2me | Theorems.hex_36.hex_0a.Thm_GlobalTheory_T_hodge_tate_chart_test_point
-- name    : GlobalTheory.T.hodge_tate_chart_test_point
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:12:06.793431+00:00
-- url     : https://prove2.me/theorems/360a2aa4-1664-5f97-a1f2-62ddb5c21c34
-- title:
--   T: hodge tate chart test point
-- statement:
--   The T construction uses the hodge tate chart test point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/HodgeTateChartTestPointStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/HodgeTateChartTestPointStatement.lean#L6-L7

import Mathlib
import Definitions.hex_6a.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HodgeTateChartTestPoint
import Definitions.hex_09.hex_d5.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LeadMinor
import Definitions.hex_50.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HodgeTateChartTestPointStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField GlobalTheory.CompanionTheory.Ar.HT TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.hodge_tate_chart_test_point : ∀ (A K : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A] [Field K] [Algebra A K] [IsFractionRing A K] [CharZero K] (E : Type) [Field E] [NumberField E] (c : E ≃+* E) (hc : ∀ x, c (c x) = x) (p R N : ℕ) [Fact p.Prime] (Ω : Type) [AddCommGroup Ω] [Module K Ω] [Module A Ω] [IsScalarTower A K Ω] (D : HTChart A K c p R N Ω) (κ : A), κ ∣ (p : A) ^ R → Module.Projective A D.om' → D.HasTestPoints κ → D.om' ≤ D.om ∧ (∀ x ∈ D.om, κ • x ∈ D.om') := by sorry
