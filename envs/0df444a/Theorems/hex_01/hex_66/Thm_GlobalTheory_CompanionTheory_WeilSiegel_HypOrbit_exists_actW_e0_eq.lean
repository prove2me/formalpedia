-- Prove2me | Theorems.hex_01.hex_66.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypOrbit_exists_actW_e0_eq
-- name    : GlobalTheory.CompanionTheory.WeilSiegel.HypOrbit.exists_actW_e0_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:35:48.842303+00:00
-- url     : https://prove2.me/theorems/01664aa6-7baf-5b8d-a1b2-aab32192607d
-- title:
--   Hyp Orbit: exists act W e0 eq
-- statement:
--   The Hyp Orbit construction uses the exists act W e0 eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalIsotropicOrbitOfE0.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalIsotropicOrbitOfE0.lean#L14-L16

import Mathlib
import Definitions.hex_40.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsContent
import Definitions.hex_47.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalWittIsotropicToE0
import Definitions.hex_b0.hex_9a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CompletionIsLocalRing
import Definitions.hex_75.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalIsotropicOrbitOfE0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypMass
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSiegel GlobalTheory.CompanionTheory.WeilSiegel.HypOrbit

theorem GlobalTheory.CompanionTheory.WeilSiegel.HypOrbit.exists_actW_e0_eq : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E), IsHermND σ J → ∀ (v : HeightOneSpectrum (𝓞 F)) (y : Fin 1 → Fin (M + 2) → Fv F v ⊗[F] E), LinearIndependent (Fv F v ⊗[F] E) y → gramR (Fv F v) σ (hypOne J) y = 0 → ∃ g : HA (Fv F v) σ (hypOne J), actW (Fv F v) σ (hypOne J) g (e0 _ M) = y := by sorry
