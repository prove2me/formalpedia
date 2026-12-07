-- Prove2me | Theorems.hex_3c.hex_7e.Thm_GlobalTheory_CompanionTheory_RankOneLoc_mass_split
-- name    : GlobalTheory.CompanionTheory.RankOneLoc.mass_split
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T20:57:50.272486+00:00
-- url     : https://prove2.me/theorems/3c7e820d-6306-5229-aa9d-84217d0104df
-- title:
--   Rank One Loc: mass split
-- statement:
--   The Rank One Loc construction uses the mass split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalDensityOfMassOne.lean#L313-L438
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalDensityOfMassOne.lean#L313-L438

import Mathlib
import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
import Definitions.hex_53.hex_c4.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalLatticeCompactOpenUnitVolumeStatement
import Definitions.hex_5f.hex_68.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GramFiberMeasuresContinuityStatement
import Definitions.hex_7f.hex_6a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_IntegralAlmostAllPlaces
import Definitions.hex_fd.hex_6f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalDensitiesBoundedAlmostAll
import Definitions.hex_b0.hex_9a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CompletionIsLocalRing
import Definitions.hex_f5.hex_36.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSquareMulOfNonsquareUnits
import Definitions.hex_3b.hex_ed.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SiegelWeilFormulaRange
import Definitions.hex_96.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TmulAlgebraMap
import Definitions.hex_fb.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalDensityOfMassOne
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology Filter
open PositivityTheory.SiegelWeilFormula.Densx PositivityTheory.Rg.Base1
open scoped TensorProduct ENNReal NNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankOneLoc
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {J : Matrix (Fin 1) (Fin 1) E} {b2 : Module.Basis (Fin 2) F E} {δ : E} {D j₀ : F}
  {v : HeightOneSpectrum (𝓞 F)}
  {m : HermR (Fv F v) σ 1 → Measure (Fin 1 → Fin 1 → Fv F v ⊗[F] E)}
  {L : Set (Fin 1 → Fin 1 → Fv F v ⊗[F] E)}

theorem GlobalTheory.CompanionTheory.RankOneLoc.mass_split (h0 : b2 0 = 1) (h1 : b2 1 = δ) (hσ : σ δ = -δ) (hD : δ * δ = algebraMap F E D)
    (hj : J 0 0 = algebraMap F E j₀)
    (hfib : ∀ s, ∀ᵐ X ∂(m (hermScal (Fv F v) σ s)), gramR (Fv F v) σ J X = (hermScal (Fv F v) σ s).1)
    (hsc : ∀ (x : (Fv F v ⊗[F] E)ˣ) (n u : Fv F v), n ⊗ₜ[F] (1 : E) = sigR (Fv F v) σ x * x → IsUnit u →
      ∀ S, MeasurableSet S → m (hermScal (Fv F v) σ (n * u)) S =
        m (hermScal (Fv F v) σ u) (mulW (x : Fv F v ⊗[F] E) ⁻¹' S))
    (hmul : ∀ x : Fv F v ⊗[F] E, Measurable (mulW x))
    (h2 : Valued.v (2 : Fv F v) = 1)
    (vD : Valued.v (algebraMap F (Fv F v) D) = 1) (vj : Valued.v (algebraMap F (Fv F v) j₀) = 1)
    {t : Fv F v} (ht : algebraMap F (Fv F v) D = t * t) (hLm : MeasurableSet L)
    (hL : ∀ X, X ∈ L ↔ ∃ a c : Fv F v, a ∈ v.adicCompletionIntegers F ∧ c ∈ v.adicCompletionIntegers F ∧ X 0 0 = cd F δ a c)
    {s : Fv F v} {k : ℕ} (hs : Valued.v s = WithZero.exp (-(k : ℤ))) :
    ∃ u : Fv F v, Valued.v u = 1 ∧
      m (hermScal (Fv F v) σ s) L = ((k + 1 : ℕ) : ℝ≥0∞) * m (hermScal (Fv F v) σ u) L := by sorry
