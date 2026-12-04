-- Prove2me | Theorems.hex_43.hex_20.Thm_GlobalTheory_CompanionTheory_SW_LocBin_density_near_value_two
-- name    : GlobalTheory.CompanionTheory.SW.LocBin.density_near_value_two
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:12:31.738034+00:00
-- url     : https://prove2.me/theorems/432016cf-e60a-5cb1-a6aa-0827bc3c3d18
-- title:
--   Loc Bin: density near value two
-- statement:
--   The Loc Bin construction uses the density near value two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalMassFormula.lean#L198-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalMassFormula.lean#L198-L212

import Mathlib
import Definitions.hex_1a.hex_c3.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BinaryMassMeans_MeanVal
import Definitions.hex_5f.hex_68.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GramFiberMeasuresContinuityStatement
import Definitions.hex_6a.hex_8b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalQuadraticDensityNearOne
import Definitions.hex_75.hex_2b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalQuadraticDensityBoundNonzero
import Definitions.hex_90.hex_ae.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_RankOneLocalDensityAlmostAll
import Definitions.hex_88.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DensityUnitLattice
import Definitions.hex_73.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalMassFormula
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.LocBin
open GlobalTheory.CompanionTheory.SW.GBall

theorem GlobalTheory.CompanionTheory.SW.LocBin.density_near_value_two {ι : Type} [Fintype ι] [DecidableEq ι] {F : Type} [Field F] [NumberField F]
    {v : HeightOneSpectrum (𝓞 F)} {lam : Measure (Fv F v)} (hstd : IsStdV v lam)
    (h2 : Valued.v (2 : Fv F v) = 1) (B : Matrix ι ι (Fv F v)) (hsym : B.IsSymm)
    (hB : ∀ i j, B i j ∈ v.adicCompletionIntegers F) (hdet : Valued.v B.det = 1)
    (hc : Fintype.card ι = 2 * 2) (s : Fv F v) (hs : s ∈ v.adicCompletionIntegers F) (hs0 : s ≠ 0) :
    ∃ D : ℝ≥0, |(D : ℝ) - 1| ≤ 3 / (Ideal.absNorm v.asIdeal : ℝ) ∧
      ∀ A : Set (Fv F v), MeasurableSet A → A ⊆ {z | Valued.v (z - s) < Valued.v s} →
        (Measure.pi fun _ : ι => lam) {x | (∀ i, x i ∈ v.adicCompletionIntegers F) ∧
          (2 : Fv F v)⁻¹ * (x ⬝ᵥ (B *ᵥ x)) ∈ A} = (D : ℝ≥0∞) * lam A := by sorry
