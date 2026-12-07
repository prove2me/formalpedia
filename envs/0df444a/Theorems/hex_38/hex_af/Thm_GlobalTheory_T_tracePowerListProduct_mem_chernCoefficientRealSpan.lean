-- Prove2me | Theorems.hex_38.hex_af.Thm_GlobalTheory_T_tracePowerListProduct_mem_chernCoefficientRealSpan
-- name    : GlobalTheory.T.tracePowerListProduct_mem_chernCoefficientRealSpan
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:53:46.669359+00:00
-- url     : https://prove2.me/theorems/38af9084-ed06-5dd5-bc7e-74d93d1dde23
-- title:
--   T: trace Power List Product mem chern Coefficient Real Span
-- statement:
--   The T construction uses the trace Power List Product mem chern Coefficient Real Span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TracePowerListProductMemChernCoefficientRealSpanStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TracePowerListProductMemChernCoefficientRealSpanStatement.lean#L7-L8

import Mathlib
import Definitions.hex_6d.hex_45.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TracePowerListProductMemChernCoefficientRealSpan
import Definitions.hex_4b.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SumSumEqSumPair
import Definitions.hex_4f.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TracePowerListProductMemChernCoefficientRealSpanStatement
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_a4.hex_df.Thm_GlobalTheory_IsGradedMap_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.GoodMetric.ChernSpan GlobalTheory.GoodMetric.PolyRep
open scoped Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.tracePowerListProduct_mem_chernCoefficientRealSpan : ∀ {ι : Type} [Fintype ι] (m : ι → ℕ) (n : ℕ) (S : Type) [CommRing S] [Algebra ℝ S] (l : List (ι × ℕ)), (∀ x ∈ l, 1 ≤ x.2) → (l.map Prod.snd).sum = n → (fun A : Mat m S => trProd l A) ∈ Reach m n S := by sorry
