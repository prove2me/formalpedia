-- Prove2me | Theorems.hex_1f.hex_68.Thm_GlobalTheory_BSP_TopBasis_dvd_iff_dvd_coeff
-- name    : GlobalTheory.BSP.TopBasis.dvd_iff_dvd_coeff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T20:13:13.615572+00:00
-- url     : https://prove2.me/theorems/1f6881ab-b97a-59f7-8a8b-b70c151ed78e
-- title:
--   Top Basis: dvd iff dvd coeff
-- statement:
--   The Top Basis construction uses the dvd iff dvd coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AinfEnvelopeModPrimeProperties.lean#L12-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AinfEnvelopeModPrimeProperties.lean#L12-L24

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_cc.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffZeroMapPowNullFactsStatement
import Definitions.hex_82.hex_78.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AinfDivisibilityBreuilKisinFactsStatement
import Definitions.hex_70.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AinfEnvelopeModPrimeProperties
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
open GlobalTheory GlobalTheory.BSP

theorem GlobalTheory.BSP.TopBasis.dvd_iff_dvd_coeff {S A ι : Type} [CommRing S] [CommRing A] {s : S →+* A} {I : Ideal S}
    (tb : TopBasis s I ι) (hI : IsHausdorff I S) (p : S)
    (hp : ∀ (n : ℕ) (y : S), p * y ∈ I ^ (2 * n + 2) → y ∈ I ^ n) (x : A) :
    s p ∣ x ↔ ∀ i, p ∣ tb.c i x := by sorry
