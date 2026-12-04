-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_geo_eq_zero_6047bbcf0057
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:16:38.21224+00:00
-- url     : https://prove2.me/submissions/3a008447-3497-4e3e-9d0d-9ec477c813bb

import Mathlib
import Definitions.hex_e3.hex_55.Def_ReciprocityTheory_Hypotheses_GalCoh
import Definitions.hex_8b.hex_b2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsCoprimePowOfMemIneKer_d346f247f6a3e155
import Definitions.hex_75.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardDualZmodModuleEqCard
import Definitions.hex_39.hex_77.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedDualEvalBidualApply
import Definitions.hex_ab.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ContinuousCompOfIsOpenKer
import Theorems.hex_7e.hex_4c.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_geo_mul_8d1330eaea18
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.Gal Representation
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.UnrOrth
variable {R : Type*} [CommRing R] {D : Type*} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {M : Type*} [AddCommGroup M] [Module R M] [TopologicalSpace M] [DiscreteTopology M]
  {I : Subgroup D} {φ : D}
variable {rho : Representation R D M}
namespace GlobalTheory.CompanionTheory.Hypotheses₂.UnrOrth
theorem _root_.solution (f : Module.End R M) {n N : ℕ} (hn : ∀ m : M, n • m = 0) (hN : f ^ N = 1)
    (m : M) : geo f m (n * N) = 0 := by
  rw [geo_mul f m hN, hn]
end GlobalTheory.CompanionTheory.Hypotheses₂.UnrOrth
