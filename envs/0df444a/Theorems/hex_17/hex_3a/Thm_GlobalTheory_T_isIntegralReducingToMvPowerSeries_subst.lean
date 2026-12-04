-- Prove2me | Theorems.hex_17.hex_3a.Thm_GlobalTheory_T_isIntegralReducingToMvPowerSeries_subst
-- name    : GlobalTheory.T.isIntegralReducingToMvPowerSeries_subst
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T21:08:44.305147+00:00
-- url     : https://prove2.me/theorems/173ae40e-38ad-5c99-8c87-b8ddf83b95fe
-- title:
--   T: is Integral Reducing To Mv Power Series subst
-- statement:
--   The T construction uses the is Integral Reducing To Mv Power Series subst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIntegralReducingToMvPowerSeriesSubstStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIntegralReducingToMvPowerSeriesSubstStatement.lean#L8-L9

import Mathlib
import Definitions.hex_f4.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralReducingToMvPowerSeriesSubst
import Mathlib
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_80.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralReducingToMvPowerSeriesSubstStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Katz
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isIntegralReducingToMvPowerSeries_subst : ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectRing k p] (σ τ : Type) [Finite σ] (u : σ → MvPowerSeries (τ) (Fr p k)) (u' : σ → MvPowerSeries τ k), (∀ i, constantCoeff (u i) = 0) → (∀ i, Red p (u i) (u' i)) → (∀ (f : MvPowerSeries (σ) (Fr p k)) f', Red p f f' → Red p (subst u f) (subst u' f')) ∧ ∀ (c : WittVector p k) (f : MvPowerSeries (σ) (Fr p k)), f ∈ intBy p k σ c → subst u f ∈ intBy p k τ c := by sorry
