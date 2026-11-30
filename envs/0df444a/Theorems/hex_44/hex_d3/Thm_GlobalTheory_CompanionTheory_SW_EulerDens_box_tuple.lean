-- Prove2me | Theorems.hex_44.hex_d3.Thm_GlobalTheory_CompanionTheory_SW_EulerDens_box_tuple
-- name    : GlobalTheory.CompanionTheory.SW.EulerDens.box_tuple
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:31:58.972961+00:00
-- url     : https://prove2.me/theorems/44d31b32-da46-51e9-a87e-4b06b1159e22
-- title:
--   Euler Dens: box tuple
-- statement:
--   The Euler Dens construction uses the box tuple property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/GlobalProductGramFiberRankOne.lean#L394-L430
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/GlobalProductGramFiberRankOne.lean#L394-L430

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_54.hex_fa.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleHaarPiRestrictedProductStatement
import Definitions.hex_a8.hex_df.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleHaarEqProductLocalMeasuresStatement
import Definitions.hex_24.hex_ff.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalGramFiberRankOneSetFormulaStatement
import Definitions.hex_d6.hex_49.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicTupleProjectionsStatement
import Definitions.hex_06.hex_03.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CompletionIsLocalRingStatement
import Definitions.hex_0f.hex_29.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRingStatement
import Definitions.hex_d6.hex_54.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelesLocallyCompactSecondCountableStatement
import Definitions.hex_91.hex_a0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GlobalProductGramFiberRankOne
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.EulerDens
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
attribute [local instance] GlobalTheory.CompanionTheory.SW.EulerDens.instLCv
attribute [local instance] GlobalTheory.CompanionTheory.SW.EulerDens.instSCv
attribute [local instance] GlobalTheory.CompanionTheory.SW.EulerDens.instBorv
attribute [local instance] GlobalTheory.CompanionTheory.SW.EulerDens.instBorf
attribute [local instance] GlobalTheory.CompanionTheory.SW.EulerDens.instLCf
attribute [local instance] GlobalTheory.CompanionTheory.SW.EulerDens.instSCf

theorem GlobalTheory.CompanionTheory.SW.EulerDens.box_tuple (σ : E →ₐ[F] E) (hcm : IsCMExt F E σ) {M : ℕ} (J : Matrix (Fin M) (Fin M) E)
    {d : ℕ} (b : Module.Basis (Fin d) F E)
    (lam : ∀ v : HeightOneSpectrum (𝓞 F), Measure (Fv F v)) (hlam : ∀ v, IsStdV v (lam v))
    (lf : Measure (Af F)) (hlf : lf.IsAddHaarMeasure)
    (hlf1 : lf {x | ∀ v, x v ∈ v.adicCompletionIntegers F} = 1) {a : ℕ} (ha : 0 < a)
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (V : ∀ v : HeightOneSpectrum (𝓞 F), Set (Fv F v)) (hV : ∀ v, IsOpen (V v))
    (hun : ∀ v, v ∉ S → ∀ X : Fin 1 → Fin M → Fv F v ⊗[F] E, X ∈ sA b v a ↔ X ∈ latV b v)
    (hint : ∀ v, v ∉ S → ∀ X : Fin 1 → Fin M → Fv F v ⊗[F] E, X ∈ latV b v →
      qF (Fv F v) σ J X ∈ v.adicCompletionIntegers F) :
    coordW (Af F) b lf 1 M {X | (∀ v, projV v X ∈ sA b v a) ∧ qF (Af F) σ J X ∈ box S V} =
      ∏ v ∈ S, coordW (Fv F v) b (lam v) 1 M (sA b v a ∩ {X | qF (Fv F v) σ J X ∈ V v}) := by sorry
