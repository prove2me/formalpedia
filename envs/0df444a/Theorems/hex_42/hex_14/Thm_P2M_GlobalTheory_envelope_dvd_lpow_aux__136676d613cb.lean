-- Prove2me | Theorems.hex_42.hex_14.Thm_P2M_GlobalTheory_envelope_dvd_lpow_aux__136676d613cb
-- name    : P2M_GlobalTheory_envelope_dvd_lpow_aux__136676d613cb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:45:28.137399+00:00
-- url     : https://prove2.me/theorems/421434e6-e07c-59d4-b7f3-2c460b398948
-- title:
--   P2 M Global Theory envelope dvd lpow aux  136676d613cb: P2 M Global Theory envelope dvd lpow aux  136676d613cb
-- statement:
--   The P2 M Global Theory envelope dvd lpow aux  136676d613cb construction uses the P2 M Global Theory envelope dvd lpow aux  136676d613cb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinEnvelopeFrobeniusSolutionsPowDvd.lean#L27-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinEnvelopeFrobeniusSolutionsPowDvd.lean#L27-L33

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_d2.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvdLOfGaloisSectionsBreuilKisinCoproductStatement
import Definitions.hex_92.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TopBasisDiscRegularStatement
import Definitions.hex_ac.hex_09.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinEnvelopeFrobeniusSolutionsPowDvd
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
open GlobalTheory

theorem P2M_GlobalTheory_envelope_dvd_lpow_aux__136676d613cb {l : ℕ} [Fact l.Prime] {K : FinExt l} {B : Obj l ↥(OL K)} (σ : Hom B (ainfObj K))
    (x y : B.A) (k : ℕ) (hxy : x = (l : B.A) * y) (h : ((l : ℕ) : (ainfObj K).A) ^ (k + 1) ∣ σ.f x) :
    ((l : ℕ) : (ainfObj K).A) ^ k ∣ σ.f y := by sorry

alias «GlobalTheory».«envelope_dvd_lpow_aux₃» := P2M_GlobalTheory_envelope_dvd_lpow_aux__136676d613cb
