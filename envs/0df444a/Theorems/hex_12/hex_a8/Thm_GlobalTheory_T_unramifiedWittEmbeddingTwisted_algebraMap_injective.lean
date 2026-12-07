-- Prove2me | Theorems.hex_12.hex_a8.Thm_GlobalTheory_T_unramifiedWittEmbeddingTwisted_algebraMap_injective
-- name    : GlobalTheory.T.unramifiedWittEmbeddingTwisted_algebraMap_injective
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:22:24.454477+00:00
-- url     : https://prove2.me/theorems/12a84a1f-02e2-5705-b1c3-d3861ac12999
-- title:
--   T: unramified Witt Embedding Twisted algebra Map injective
-- statement:
--   The T construction uses the unramified Witt Embedding Twisted algebra Map injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnramifiedWittEmbeddingTwistedAlgebraMapInjectivStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnramifiedWittEmbeddingTwistedAlgebraMapInjectivStatement.lean#L7-L8

import Mathlib
import Definitions.hex_53.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedWittEmbeddingTwistedAlgebraMapInjectiv
import Definitions.hex_06.hex_99.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffOfW
import Definitions.hex_5a.hex_37.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedWittEmbeddingTwistedAlgebraMapInjectivStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Filter GlobalTheory.CrysPrism
open scoped Formalism.Per
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.unramifiedWittEmbeddingTwisted_algebraMap_injective : ∀ (l : ℕ) [Fact l.Prime] (a e : ℕ) [NeZero a] [NeZero e] (O K : Type) [CommRing O] [Algebra ℤ_[l] O] [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] [NormedAlgebra ℚ_[l] K] (t : Wq l a →ₐ[ℤ_[l]] O), ∀ τ : ZMod a, Function.Injective fun c : Wq l a => algebraMap O K (emb t τ c) := by sorry
