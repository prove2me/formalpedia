-- Prove2me | Theorems.hex_28.hex_1c.Thm_GlobalTheory_CompanionTheory_SiegelND_Coef_pureN_isSchwartzBruhat
-- name    : GlobalTheory.CompanionTheory.SiegelND.Coef.pureN_isSchwartzBruhat
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-19T06:37:01.041321+00:00
-- url     : https://prove2.me/theorems/281c7f38-ceec-5b14-a061-de72f1be368a
-- title:
--   Coef: pure N is Schwartz Bruhat
-- statement:
--   The Coef construction uses the pure N is Schwartz Bruhat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FactorizableSchwartzOrbitalIntegral.lean#L12-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FactorizableSchwartzOrbitalIntegral.lean#L12-L19

import Mathlib
import Definitions.hex_52.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsUnitHermOfDet
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_57.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FactorizableSiegelWeilFiniteSet
import Definitions.hex_c4.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FactorizableSchwartzOrbitalIntegral
import Theorems.hex_d6.hex_60.Thm_GlobalTheory_CompanionTheory_WhitFree_pureN_isSchwartzBruhat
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegelND GlobalTheory.CompanionTheory.SiegelND.Coef

theorem GlobalTheory.CompanionTheory.SiegelND.Coef.pureN_isSchwartzBruhat : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (hCM : IsCMExt F E σ) (M : ℕ) (J : Matrix (Fin M) (Fin M) E) (hJ : IsHermND σ J) (n : ℕ), 2 * n < M → ∀ (d : ℕ) (b : Module.Basis (Fin d) F E) (S : Finset (HeightOneSpectrum (𝓞 F))) (φ : (Fin n → Fin M → Ainf F ⊗[F] E) → ℂ) (A : (∀ v : HeightOneSpectrum (𝓞 F), Set (Fin n → Fin M → Fv F v ⊗[F] E))), IsSchwartzArch φ → (∀ v, IsCompact (A v) ∧ IsOpen (A v)) → (∀ v, v ∉ S → A v = latV b v) → IsSchwartzBruhat (pureN φ A) := by sorry
