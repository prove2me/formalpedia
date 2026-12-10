-- Prove2me | Theorems.hex_08.hex_dd.Thm_GlobalTheory_CompanionTheory_Mass_Rank_euler_of_factor
-- name    : GlobalTheory.CompanionTheory.Mass.Rank.euler_of_factor
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T13:25:52.610006+00:00
-- url     : https://prove2.me/theorems/08dd0fde-8bdf-513d-8cb2-3b102afffa84
-- title:
--   Rank: euler of factor
-- statement:
--   The Rank construction uses the euler of factor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LengthFormulaOfTotalMassOne.lean#L68-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LengthFormulaOfTotalMassOne.lean#L68-L141

import Mathlib
import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
import Definitions.hex_c3.hex_4d.Def_Development_WeilBound_CoreStatements_ThetaDilations_ThetaLint
import Definitions.hex_3b.hex_ed.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SiegelWeilFormulaRange
import Definitions.hex_9c.hex_f2.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SummableOneDivAbsNormSq
import Definitions.hex_32.hex_83.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_IntegralAlmostAllPlacesStatement
import Definitions.hex_78.hex_76.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HermitianOneByOneIsScalarStatement
import Definitions.hex_3e.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VectorLengthFormulaOfParts
import Definitions.hex_2b.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Cocompactness
import Definitions.hex_93.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LengthFormulaOfTotalMassOne
import Theorems.hex_0a.hex_42.Thm_GlobalTheory_SplitCentral_hfin
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Mass GlobalTheory.CompanionTheory.Mass.Rank
open PositivityTheory.Rg.Base1 PositivityTheory.SiegelWeilFormula.Densx

theorem GlobalTheory.CompanionTheory.Mass.Rank.euler_of_factor {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) (hCM : IsCMExt F E σ) (n M d : ℕ) (b : Module.Basis (Fin d) F E)
    (minf : Measure (Fin n → Fin M → Ainf F ⊗[F] E))
    (mm : ∀ v : HeightOneSpectrum (𝓞 F), Measure (Fin n → Fin M → Fv F v ⊗[F] E))
    (hsi : SigmaFinite minf) (hsv : ∀ v, SigmaFinite (mm v)) (hinf0 : minf ≠ 0) (hv0 : ∀ v, mm v ≠ 0)
    (hfin : ∀ v, mm v (latV b v) < ⊤) (hsum : Summable fun v => |(mm v (latV b v)).toReal - 1|)
    (I : Measure (Fin n → Fin M → AF F ⊗[F] E))
    (hc : ∀ S : Finset (HeightOneSpectrum (𝓞 F)), ∃ c : ℝ≥0, ∀ (φinf : (Fin n → Fin M → Ainf F ⊗[F] E) → ℝ≥0∞)
      (φ : ∀ v : HeightOneSpectrum (𝓞 F), (Fin n → Fin M → Fv F v ⊗[F] E) → ℝ≥0∞),
      Measurable φinf → (∀ v, Measurable (φ v)) →
      ∫⁻ X, pureL b S φinf φ X ∂I = (c : ℝ≥0∞) * ((∫⁻ X, φinf X ∂minf) * ∏ v ∈ S, ∫⁻ X, φ v X ∂(mm v))) :
    ∃ c : ℝ≥0, IsEulerProd b I c minf mm := by sorry
