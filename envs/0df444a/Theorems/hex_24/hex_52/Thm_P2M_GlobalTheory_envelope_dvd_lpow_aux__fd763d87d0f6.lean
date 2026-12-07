-- Prove2me | Theorems.hex_24.hex_52.Thm_P2M_GlobalTheory_envelope_dvd_lpow_aux__fd763d87d0f6
-- name    : P2M_GlobalTheory_envelope_dvd_lpow_aux__fd763d87d0f6
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:45:22.919101+00:00
-- url     : https://prove2.me/theorems/2452832d-5dff-5e47-aa77-df1e4940f450
-- title:
--   P2 M Global Theory envelope dvd lpow aux  fd763d87d0f6: P2 M Global Theory envelope dvd lpow aux  fd763d87d0f6
-- statement:
--   The P2 M Global Theory envelope dvd lpow aux  fd763d87d0f6 construction uses the P2 M Global Theory envelope dvd lpow aux  fd763d87d0f6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinEnvelopeFrobeniusSolutionsPowDvd.lean#L11-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinEnvelopeFrobeniusSolutionsPowDvd.lean#L11-L16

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

theorem P2M_GlobalTheory_envelope_dvd_lpow_aux__fd763d87d0f6 {R : Type} [CommRing R] {ι : Type} (s : Finset ι) (L a b : R) (u v : ι → R)
    (hL : L ∈ nonZeroDivisors R) (h : a * (L * b) = ∑ i ∈ s, L * u i * v i) : a * b = ∑ i ∈ s, u i * v i := by sorry

alias «GlobalTheory».«envelope_dvd_lpow_aux₁» := P2M_GlobalTheory_envelope_dvd_lpow_aux__fd763d87d0f6
