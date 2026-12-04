-- Prove2me | Theorems.hex_03.hex_a6.Thm_GlobalTheory_SenOperator_spanIsLines_of_coeff
-- name    : GlobalTheory.SenOperator.spanIsLines_of_coeff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T16:51:27.43514+00:00
-- url     : https://prove2.me/theorems/03a65841-fa92-59f4-a9e8-ce8d7ed12251
-- title:
--   Sen Operator: span Is Lines of coeff
-- statement:
--   The Sen Operator construction uses the span Is Lines of coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LinesAtOfLatticeAtLevels.lean#L328-L354
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LinesAtOfLatticeAtLevels.lean#L328-L354

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_1a.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_Saturated
import Definitions.hex_79.hex_be.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_GradedSeries
import Definitions.hex_f5.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharpolyOfDiagWith
import Definitions.hex_3e.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEqOfExhaustive
import Definitions.hex_0a.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyClosedOfDictClosed
import Definitions.hex_28.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapDcrisEqDdRCrystallineUnramifiedStatement
import Definitions.hex_f0.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankSpanImageEqCard
import Definitions.hex_b4.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanIsLinesOfGraded
import Definitions.hex_3f.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsPtPrimitiveRoot
import Definitions.hex_d3.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ISupIndepDdRE
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_b8.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeEqFiltrationSumAtLevelStatement
import Definitions.hex_13.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinesAtOfLatticeAtLevels
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SenOperator
open PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.AdmLoc GlobalTheory.IndefiniteRowSideFullHecke.DiagonalQuotientEigen GlobalTheory.SenLines GlobalTheory.WachUse TensorProduct
open GlobalTheory.WachTie.MatF
open GlobalTheory.IndefiniteRowSideFullHecke.GradedSeries
variable {F M M' N : Type} [Field F] [AddCommGroup M] [Module F M] [AddCommGroup M'] [Module F M']

theorem GlobalTheory.SenOperator.spanIsLines_of_coeff (j : M →ₗ[F] M') (ex : N → ℤ → M) (hex : ∀ x, IsLaurent (ex x)) (L : N → ℤ → M')
    (hL : ∀ x k, L x k = j (ex x k)) (G : ℤ → Submodule F M)
    (hG : ∀ f, f ∈ GlobalTheory.NL.latSpan (LL := F) ex ↔ (∃ m : ℤ, ∀ k < m, f k = 0) ∧ ∀ k, f k ∈ G (-k))
    {r : ℕ} (u : Fin r → ℤ) (d : Fin r → M') (hA : ∀ a, (G a).map j = Submodule.span F (d '' {k | a ≤ u k})) :
    SpanIsLines L u d F := by sorry
