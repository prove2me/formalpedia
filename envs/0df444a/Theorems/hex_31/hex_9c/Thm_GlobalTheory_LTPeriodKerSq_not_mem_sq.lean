-- Prove2me | Theorems.hex_31.hex_9c.Thm_GlobalTheory_LTPeriodKerSq_not_mem_sq
-- name    : GlobalTheory.LTPeriodKerSq.not_mem_sq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T12:47:02.160891+00:00
-- url     : https://prove2.me/theorems/319cb310-2072-5152-a902-5d4b188d9f11
-- title:
--   LTPeriod Ker Sq: not mem sq
-- statement:
--   The LTPeriod Ker Sq construction uses the not mem sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LubinTatePeriodThetaKernel.lean#L96-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LubinTatePeriodThetaKernel.lean#L96-L159

import Mathlib
import Definitions.hex_31.hex_4a.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ColmezLT
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul
import Definitions.hex_20.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKerPowDvd
import Definitions.hex_35.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LubinTatePeriodThetaKernel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.PZ GlobalTheory.AinfK GroundTheory.LocalField.FormalGroup GlobalTheory.AcrisK
open GlobalTheory.Prism IsLocalRing
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.LTPeriodKerSq
variable {l : ℕ} [hl : Fact l.Prime] {K : FinExt l}
open GlobalTheory.Per.AinfComplete

theorem GlobalTheory.LTPeriodKerSq.not_mem_sq {π : ↥(OL K)} (hπ : Irreducible π) {ω : AK K} (hω0 : ω ≠ 0) (hθ : thetaK K ω = 0)
    (hF : frobq K ω = inO K π * ω + ω ^ resCard K) : ω ∉ RingHom.ker (thetaK K) ^ 2 := by sorry
