-- Prove2me | Theorems.hex_44.hex_f5.Thm_GlobalTheory_AinfK_Sep_red_eq_zero
-- name    : GlobalTheory.AinfK.Sep.red_eq_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T12:46:42.493433+00:00
-- url     : https://prove2.me/theorems/44f5f21f-ca1f-59e9-a9e4-7b0f16cafdd1
-- title:
--   Sep: red eq zero
-- statement:
--   The Sep construction uses the red eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobeniusCompatibleThetaZero.lean#L59-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobeniusCompatibleThetaZero.lean#L59-L66

import Mathlib
import Definitions.hex_31.hex_4a.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ColmezLT
import Definitions.hex_1b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLtOneOfNotIsUnit
import Definitions.hex_20.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKerPowDvd
import Definitions.hex_ca.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AwayOfInjective
import Definitions.hex_48.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyLocalPeriodRingsData
import Definitions.hex_6f.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusCompatibleThetaZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.PZ GlobalTheory.BKReal GlobalTheory.Prism Formalism.BasicNotions.Examples₂.LB GlobalTheory.MemLoc GlobalTheory.AinfK GlobalTheory.AcrisK GlobalTheory.DiscEval GroundTheory.LocalField.FormalGroup
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.AinfK GlobalTheory.AinfK.Sep

theorem GlobalTheory.AinfK.Sep.red_eq_zero {l : ℕ} [Fact l.Prime] (K : FinExt l) {π : ↥(OL K)} (hπ : Irreducible π) (w : ℕ → AK K)
    (h1 : ∀ n, frobq K (w (n + 1)) = w n) (h2 : ∀ n, thetaK K (w n) = 0) : red K (w 0) = 0 := by sorry
