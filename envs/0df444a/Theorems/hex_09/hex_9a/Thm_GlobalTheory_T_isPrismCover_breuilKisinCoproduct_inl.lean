-- Prove2me | Theorems.hex_09.hex_9a.Thm_GlobalTheory_T_isPrismCover_breuilKisinCoproduct_inl
-- name    : GlobalTheory.T.isPrismCover_breuilKisinCoproduct_inl
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:18:15.127392+00:00
-- url     : https://prove2.me/theorems/099ae4ea-3ba3-51fe-8fa8-aef9a2d11060
-- title:
--   T: is Prism Cover breuil Kisin Coproduct inl
-- statement:
--   The T construction uses the is Prism Cover breuil Kisin Coproduct inl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsPrismCoverBreuilKisinCoproductInlStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsPrismCoverBreuilKisinCoproductInlStatement.lean#L8-L9

import Mathlib
import Definitions.hex_12.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPrismCoverBreuilKisinCoproductInl
import Definitions.hex_0e.hex_87.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdIPowLe
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_72.hex_80.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPrismCoverBreuilKisinCoproductInlStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isPrismCover_breuilKisinCoproduct_inl : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K) (B : Obj l ↥(OL K)) (t p : B.A), IsFrame bk B t p → ∀ En : Env bk B t p, Cover En.inl := by sorry
