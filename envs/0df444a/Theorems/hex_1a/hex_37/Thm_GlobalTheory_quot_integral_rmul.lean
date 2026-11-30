-- Prove2me | Theorems.hex_1a.hex_37.Thm_GlobalTheory_quot_integral_rmul
-- name    : GlobalTheory.quot_integral_rmul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:38:00.874129+00:00
-- url     : https://prove2.me/theorems/1a3742b0-46e9-57f6-8c9f-bf91d5b68d53
-- title:
--   Global Theory: quot integral rmul
-- statement:
--   The Global Theory construction uses the quot integral rmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/QuotientMeasureIntegralRmulBesselGroup.lean#L36-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/QuotientMeasureIntegralRmulBesselGroup.lean#L36-L68

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_9f.hex_ed.Def_Formalism_PeriodIntegrals_QuotSetU
import Definitions.hex_62.hex_3f.Def_Formalism_PeriodIntegrals_QuotInv
import Definitions.hex_7d.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UhMeasurableSet
import Definitions.hex_75.hex_43.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UnitaryGroupMatGroupUnimodularStatement
import Definitions.hex_6a.hex_24.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_QuotientMeasureRightInvariantStatement
import Definitions.hex_b8.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselSubgroupProductMeasureIsHaarStatement
import Definitions.hex_51.hex_64.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_QuotientMeasureIntegralRmulBesselGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open GlobalTheory

theorem GlobalTheory.quot_integral_rmul : ∀ (k r : ℕ) (Wp : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [CompleteSpace Wp] [FiniteDimensional ℂ Wp] (z : Fin (2 * r + k + 1) → ℂ) (π : Mx k r → (Wp →L[ℂ] Wp)) (u : ℕ → ℝ) (μW μN μG νq : Measure (Formalism.QuantumDeterminants.Mt k r)) (F : Mx k r → ℂ), SideG k r z π u μW μN μG νq → ContinuousOn F (GG k r) → (∀ s ∈ Formalism.QuantumDeterminants.Sset k r z, ∀ x ∈ GG k r, F (s * x) = F x) → Integrable (fun x : Formalism.QuantumDeterminants.Mt k r => F (Matrix.of x)) νq → ∀ g ∈ GG k r, ∫ x, F ((Matrix.of x) * g) ∂νq = ∫ x, F (Matrix.of x) ∂νq := by sorry
