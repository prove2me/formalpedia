-- Prove2me | Theorems.hex_01.hex_8b.Thm_GlobalTheory_AmpCoset_exists_isometry
-- name    : GlobalTheory.AmpCoset.exists_isometry
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:18:55.408309+00:00
-- url     : https://prove2.me/theorems/018b84a5-fdd1-5248-8887-5572e251363c
-- title:
--   Amp Coset: exists isometry
-- statement:
--   The Amp Coset construction uses the exists isometry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HsNormSqAmplitudeDoubleCosetInvariant.lean#L171-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HsNormSqAmplitudeDoubleCosetInvariant.lean#L171-L177

import Mathlib
import Definitions.hex_aa.hex_93.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NormalizedLocalScale
import Definitions.hex_3e.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RootMeasureTransportDoubleCosetStatement
import Definitions.hex_e6.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselAmplitudeIndependentOfQuotientMeasureStatement
import Definitions.hex_b9.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselRootMeasureIndependentOfChoicesStatement
import Definitions.hex_d6.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HcTypeWIrreducibleAndSchurAverage
import Definitions.hex_ba.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FramesCharactersAgreeCommonStabiliser
import Definitions.hex_67.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselCharacterUnipotentRadicalProperties
import Definitions.hex_46.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsFolnerUWset
import Definitions.hex_48.hex_ef.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GroupFactorizationHolds
import Definitions.hex_e7.hex_b7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentLevelZeroEqOne
import Definitions.hex_5b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HsNormSqAmplitudeDoubleCosetInvariant
import Theorems.hex_4f.hex_57.Thm_GlobalTheory_BesselFrame_exists_isometry

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped ENNReal InnerProductSpace
open GlobalTheory GlobalTheory.AmpCoset
variable {k r : ℕ}
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]

theorem GlobalTheory.AmpCoset.exists_isometry {z : Fin (2 * r + k + 1) → ℂ} {ψ : Mat k r → ℂ} {π : Mat k r → (Wp →L[ℂ] Wp)}
    {Φ : Mat k r → Wp} (hπ : IsURepOn (UWset k r z) π) (hψ : ∀ n, ‖ψ n‖ = 1) (hΦ : IsSPsiEquiv z ψ π Φ)
    {a : Mat k r} (ha : a ∈ Sset k r z) : ∃ U : Wp ≃ₗᵢ[ℂ] Wp, ∀ g ∈ GG k r, Φ (a * g) = U (Φ g) := by sorry
