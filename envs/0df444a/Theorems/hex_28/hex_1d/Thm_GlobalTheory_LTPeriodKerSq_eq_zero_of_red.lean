-- Prove2me | Theorems.hex_28.hex_1d.Thm_GlobalTheory_LTPeriodKerSq_eq_zero_of_red
-- name    : GlobalTheory.LTPeriodKerSq.eq_zero_of_red
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T12:47:25.184342+00:00
-- url     : https://prove2.me/theorems/281d357c-ee69-5488-afcc-e8dd7f10f40c
-- title:
--   LTPeriod Ker Sq: eq zero of red
-- statement:
--   The LTPeriod Ker Sq construction uses the eq zero of red property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LubinTatePeriodThetaKernel.lean#L73-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LubinTatePeriodThetaKernel.lean#L73-L92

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

theorem GlobalTheory.LTPeriodKerSq.eq_zero_of_red {π : ↥(OL K)} (hπ : Irreducible π) (r : ℕ) {ω : AK K}
    (hF : frobq K ω = inO K π * ω + ω ^ (r + 2)) (h0 : red K ω = 0) : ω = 0 := by sorry
