-- Prove2me | Theorems.hex_1a.hex_55.Thm_GlobalTheory_CompRat_Inertia_exists_ringEquiv
-- name    : GlobalTheory.CompRat.Inertia.exists_ringEquiv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:51:42.090067+00:00
-- url     : https://prove2.me/theorems/1a5511c5-d059-5789-8be6-2e1811b9ce1f
-- title:
--   Inertia: exists ring Equiv
-- statement:
--   The Inertia construction uses the exists ring Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsRingEquiv.lean#L15-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsRingEquiv.lean#L15-L41

import Mathlib
import Definitions.hex_9d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalAdjoinRange
import Definitions.hex_0b.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MkLeContinuumOfDenseRange
import Definitions.hex_5b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MulPowTwoLeTripleProdOfGe
import Definitions.hex_3e.hex_26.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsGoodReductionAlgebraicWeierstrassModel
import Definitions.hex_ac.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralJAndAlgebraicData
import Definitions.hex_ad.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LatticeDeterminedByInvariants
import Definitions.hex_af.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRingEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.MomOne PeriodPair
open GlobalTheory GlobalTheory.CompRat GlobalTheory.CompRat.Inertia

theorem GlobalTheory.CompRat.Inertia.exists_ringEquiv (p : ℕ) [hp : Fact p.Prime] (A : ValuationSubring ℂ) (hA : (p : ℂ) ∈ A.nonunits) :
    ∃ ι : ℂ ≃+* ℂ_[p], ∀ x : ℂ, IsAlgebraic ℚ x → (x ∈ A ↔ ‖ι x‖ ≤ 1) := by sorry
