-- Prove2me | Theorems.hex_2e.hex_06.Thm_GlobalTheory_GaugeSquare_exists_gamma
-- name    : GlobalTheory.GaugeSquare.exists_gamma
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T12:39:45.689174+00:00
-- url     : https://prove2.me/theorems/2e06455a-e2b4-5e5e-8354-250b098e3c04
-- title:
--   Gauge Square: exists gamma
-- statement:
--   The Gauge Square construction uses the exists gamma property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnitaryStabilizerMeasureIndependentOfPath.lean#L146-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnitaryStabilizerMeasureIndependentOfPath.lean#L146-L182

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_ad.hex_03.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryStabilizerAnisotropicVectorEquivComplemen
import Definitions.hex_89.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasurableSetOrbitExistsMeasurableSection
import Definitions.hex_b4.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StdHermitianFibreMeasureInvariantOrbitFiniteNonzStatement
import Definitions.hex_ae.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueStdHermitianFibreProductOfRankGeThreStatement
import Definitions.hex_b5.hex_33.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicTwoStepMeasureOrthogonalBasesPlaneCompareStatement
import Definitions.hex_ca.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueUnitaryTwoStepPairMeasureStatement
import Definitions.hex_6d.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryStabilizerMeasureIndependentOfPath
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal Matrix
noncomputable section
open GlobalTheory GlobalTheory.GaugeSquare
variable {F E : Type} [Field F] [Field E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.GaugeSquare.exists_gamma {M : ℕ} {J : Matrix (Fin (M + 1 + 1)) (Fin (M + 1 + 1)) E}
    {x₁ x₂ : Fin 1 → Fin (M + 1 + 1) → E} {a₁ a₂ : F}
    {B₁ B₂ : Matrix (Fin (M + 1 + 1)) (Fin (M + 1)) E}
    {J₁ J₂ : Matrix (Fin (M + 1)) (Fin (M + 1)) E} {y₁ y₂ : Fin 1 → Fin (M + 1) → E} {b₁ b₂ : F}
    {C₁ C₂ : Matrix (Fin (M + 1)) (Fin M) E} {J₀ : Matrix (Fin M) (Fin M) E}
    (h₁ : StepData σ J x₁ a₁ B₁ J₁) (h₁' : StepData σ J₁ y₁ b₁ C₁ J₀)
    (h₂ : StepData σ J x₂ a₂ B₂ J₂) (h₂' : StepData σ J₂ y₂ b₂ C₂ J₀) (hBC : B₁ * C₁ = B₂ * C₂)
    (d₁ : (consCol x₁ B₁).det ≠ 0) (d₁' : (consCol y₁ C₁).det ≠ 0)
    (d₂ : (consCol x₂ B₂).det ≠ 0) :
    ∃ γ : GL (Fin 2) E, ![x₂ 0, B₂.mulVec (y₂ 0)] =
      lrAct 1 (γ : Matrix (Fin 2) (Fin 2) E) ![x₁ 0, B₁.mulVec (y₁ 0)] := by sorry
