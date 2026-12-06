-- Prove2me | Theorems.hex_21.hex_50.Thm_GlobalTheory_T_productMoment_firstLengths_lowestVector
-- name    : GlobalTheory.T.productMoment_firstLengths_lowestVector
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:38:32.456601+00:00
-- url     : https://prove2.me/theorems/2150415e-81f1-5e7a-a8c2-3270816cfda0
-- title:
--   T: product Moment first Lengths lowest Vector
-- statement:
--   The T construction uses the product Moment first Lengths lowest Vector property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ProductMomentFirstLengthsLowestVectorStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ProductMomentFirstLengthsLowestVectorStatement.lean#L9-L10

import Mathlib
import Definitions.hex_2d.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProductMomentFirstLengthsLowestVector
import Definitions.hex_84.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_UniqGapOfUniq
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_3b.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProductMomentFirstLengthsLowestVectorStatement
import Theorems.hex_1c.hex_cd.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Hsq
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_4f.hex_8d.Thm_Formalism_NormUnitaryCountingLemmas_Final_n1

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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.productMoment_firstLengths_lowestVector : GlobalTheory.GapIn.Hyp → ∀ (k r : ℕ) (Wp : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [CompleteSpace Wp] [FiniteDimensional ℂ Wp] (lam : Fin (2 * r + k + 1) → ℝ) (u : ℕ → ℝ) (b bv ga h : ℝ) (q0 : ℕ) (z : Fin (2 * r + k + 1) → ℂ) (π : Mx k r → (Wp →L[ℂ] Wp)) (μW μN μG νq : Measure (Formalism.QuantumDeterminants.Mt k r)) (R : (Fin (2 * r + k + 1) → ℤ) → Rep k r) (lb : ∀ ν, (R ν).H → Wp) (dg : (Fin (2 * r + k + 1) → ℤ) → ℝ), Setup lam u b bv ga h q0 z π μW μN μG νq R lb dg → ∀ (l : ℕ) (hl : l ≤ r + 1) ν, n1 ν + (r + 1) ^ 2 ≤ q0 → NzOn (R ν) (lb ν) → ∃ w ∈ (R ν).sm, ‖w‖ = 1 ∧ ∫⁻ x, ENNReal.ofReal ((∏ a : Fin l, lenA k r z (Matrix.of x) (Fin.castLE hl a) ^ 2) * (dg ν * ‖lb ν ((R ν).σ (Matrix.of x) w)‖ ^ 2)) ∂νq ≤ ENNReal.ofReal (Hsq r (Formalism.QuantumDeterminants.Tz k r z) b ^ l) := by sorry
