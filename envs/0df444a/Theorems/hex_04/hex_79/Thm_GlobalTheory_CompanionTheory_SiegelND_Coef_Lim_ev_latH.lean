-- Prove2me | Theorems.hex_04.hex_79.Thm_GlobalTheory_CompanionTheory_SiegelND_Coef_Lim_ev_latH
-- name    : GlobalTheory.CompanionTheory.SiegelND.Coef.Lim.ev_latH
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T15:48:13.000622+00:00
-- url     : https://prove2.me/theorems/04796485-e4af-5976-8510-ad8d09d0fe2f
-- title:
--   Lim: ev lat H
-- statement:
--   The Lim construction uses the ev lat H property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SiegelEisensteinUnfoldingIdentity.lean#L90-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SiegelEisensteinUnfoldingIdentity.lean#L90-L100

import Mathlib
import Definitions.hex_52.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsUnitHermOfDet
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_eb.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_MeasurableSetIntF
import Definitions.hex_f7.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelEisensteinUnfoldingIdentity
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published.SiegelOneVector GlobalTheory.CompanionTheory.SiegelND GlobalTheory.CompanionTheory.SiegelND.Coef
open scoped TensorProduct ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegelND GlobalTheory.CompanionTheory.SiegelND.Coef GlobalTheory.CompanionTheory.SiegelND.Coef.Lim
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]

theorem GlobalTheory.CompanionTheory.SiegelND.Coef.Lim.ev_latH (σ : E →ₐ[F] E) {d : ℕ} (b : Module.Basis (Fin d) F E) {n : ℕ} (y : HermR (AF F) σ n) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite, hermV σ v (hermFin σ y) ∈ latH σ b v n := by sorry
