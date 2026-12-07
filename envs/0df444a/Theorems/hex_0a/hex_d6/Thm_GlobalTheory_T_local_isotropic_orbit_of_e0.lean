-- Prove2me | Theorems.hex_0a.hex_d6.Thm_GlobalTheory_T_local_isotropic_orbit_of_e0
-- name    : GlobalTheory.T.local_isotropic_orbit_of_e0
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:51:47.317221+00:00
-- url     : https://prove2.me/theorems/0ad6ff3f-6d2b-5c91-ad62-726db974c26a
-- title:
--   T: local isotropic orbit of e0
-- statement:
--   The T construction uses the local isotropic orbit of e0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalIsotropicOrbitOfE0Statement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalIsotropicOrbitOfE0Statement.lean#L8-L9

import Mathlib
import Definitions.hex_75.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalIsotropicOrbitOfE0
import Definitions.hex_40.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsContent
import Definitions.hex_3a.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalIsotropicOrbitOfE0Statement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.local_isotropic_orbit_of_e0 : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E), IsHermND σ J → ∀ (v : HeightOneSpectrum (𝓞 F)) (y : Fin 1 → Fin (M + 2) → Fv F v ⊗[F] E), LinearIndependent (Fv F v ⊗[F] E) y → gramR (Fv F v) σ (hypOne J) y = 0 → ∃ g : HA (Fv F v) σ (hypOne J), actW (Fv F v) σ (hypOne J) g (e0 _ M) = y := by sorry
