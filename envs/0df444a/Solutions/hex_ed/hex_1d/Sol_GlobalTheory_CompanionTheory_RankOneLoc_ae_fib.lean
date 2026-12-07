-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankOneLoc.ae_fib
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:36:08.861939+00:00
-- url     : https://prove2.me/submissions/7154f2e6-b853-4edc-b261-a00fba8be6e0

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
import Theorems.hex_73.hex_49.Thm_GlobalTheory_CompanionTheory_RankOneLoc_gram_rank_one_norm_form
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_2f.hex_22.Thm_GlobalTheory_CompanionTheory_RankOneLoc_cd_inj
import Theorems.hex_d8.hex_b3.Thm_GlobalTheory_CompanionTheory_RankOneLoc_tmul_one_eq_cd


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
namespace GlobalTheory.CompanionTheory.RankOneLoc
theorem _root_.solution (h0 : b2 0 = 1) (h1 : b2 1 = δ) (hσ : σ δ = -δ) (hD : δ * δ = algebraMap F E D)
    (hj : J 0 0 = algebraMap F E j₀)
    (hfib : ∀ s, ∀ᵐ X ∂(m (hermScal (Fv F v) σ s)), gramR (Fv F v) σ J X = (hermScal (Fv F v) σ s).1) (s : Fv F v) :
    ∀ᵐ X ∂(m (hermScal (Fv F v) σ s)), ∀ a c : Fv F v, X 0 0 = cd F δ a c →
      algebraMap F (Fv F v) j₀ * (a * a - algebraMap F (Fv F v) D * (c * c)) = s := by
  filter_upwards [hfib s] with X hX a c hac
  have e := congrFun (congrFun hX 0) 0
  rw [gram_rank_one_norm_form σ hσ hD hj hac] at e
  have e' : (algebraMap F (Fv F v) j₀ * (a * a - algebraMap F (Fv F v) D * (c * c))) ⊗ₜ[F] (1 : E) = s ⊗ₜ[F] (1 : E) := e
  rw [tmul_one_eq_cd (δ := δ), tmul_one_eq_cd (δ := δ)] at e'
  exact (cd_inj h0 h1 e').1
end GlobalTheory.CompanionTheory.RankOneLoc
