-- Prove2me | Theorems.hex_0a.hex_5a.Thm_GlobalTheory_LTPeriodKerSq_not_sq_dvd
-- name    : GlobalTheory.LTPeriodKerSq.not_sq_dvd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T12:47:49.44478+00:00
-- url     : https://prove2.me/theorems/0a5ae7c4-2769-54bd-ab26-ec4bdbd81ed8
-- title:
--   LTPeriod Ker Sq: not sq dvd
-- statement:
--   The LTPeriod Ker Sq construction uses the not sq dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LubinTatePeriodThetaKernel.lean#L23-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LubinTatePeriodThetaKernel.lean#L23-L71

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

theorem GlobalTheory.LTPeriodKerSq.not_sq_dvd {π : ↥(OL K)} (hπ : Irreducible π) {p : PreTilt (OC l) l} (hp : p.untilt = intToOC K π)
    (r : ℕ) {u v : AK K} (hu : u = inO K π * v + v ^ (r + 2))
    (hs : eta π p ^ 2 ∣ inO K π + u ^ (r + 1)) : False := by sorry
