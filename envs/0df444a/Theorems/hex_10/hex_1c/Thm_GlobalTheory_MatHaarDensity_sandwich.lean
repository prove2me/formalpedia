-- Prove2me | Theorems.hex_10.hex_1c.Thm_GlobalTheory_MatHaarDensity_sandwich
-- name    : GlobalTheory.MatHaarDensity.sandwich
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T07:24:00.453232+00:00
-- url     : https://prove2.me/theorems/101c7dd1-e8c9-4f56-8601-a985b3c1c09f
-- title:
--   Mat Haar Density: sandwich
-- statement:
--   The Mat Haar Density construction uses the sandwich property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsUniqueHaarDensityAtIdentity.lean#L176-L243
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsUniqueHaarDensityAtIdentity.lean#L176-L243

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_62.hex_3f.Def_Formalism_PeriodIntegrals_QuotInv
import Definitions.hex_71.hex_8c.Def_Formalism_HermitianCurvature_WeylElementCommutesLevelOne
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_f1.hex_29.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MatGroupHaarUniqueFiniteCompactOpenPos
import Definitions.hex_b4.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDensityOriginOfAlmostHomogeneous
import Definitions.hex_b4.hex_23.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpqExpLocalChart
import Definitions.hex_fb.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClosedMatrixSubgroupTheoremStatement
import Definitions.hex_ef.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniqueHaarDensityAtIdentity
import Theorems.hex_44.hex_f2.Thm_Formalism_FourierDecayAlt_P_B2x3_sandwich

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.MatHaarDensity
open GlobalTheory.ExpBallSandwich
variable {m : ℕ}

theorem GlobalTheory.MatHaarDensity.sandwich (S : Set (Matrix (Fin m) (Fin m) ℂ)) (hS : PI.IsMatGroup S) (hmem : ∀ X, expL S X ∈ S)
    (hsurj : ∀ ρ : ℝ, 0 < ρ → ∃ δ : ℝ, 0 < δ ∧ ∀ g ∈ S, (∀ i j, ‖(g - 1) i j‖ < δ) →
      ∃ X : lieE S, ‖X‖ < ρ ∧ expL S X = g)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) : ∃ η : ℝ, 0 < η ∧ ∀ X : lieE S, ‖X‖ < η → ∀ᶠ r in 𝓝[>] (0:ℝ),
      (∀ Y : lieE S, ‖Y - X‖ < (1 - ε) * r → ∃ Z : lieE S, ‖Z‖ < r ∧ expL S Y = expL S X * expL S Z) ∧
      (∀ Z : lieE S, ‖Z‖ < r → ∃ Y : lieE S, ‖Y - X‖ < (1 + ε) * r ∧ expL S Y = expL S X * expL S Z) := by sorry
