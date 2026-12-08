-- Prove2me | Theorems.hex_09.hex_9f.Thm_P2M_GlobalTheory_T_discreteSeries_coefficient_expansion_bound_ball__27913f82d2bf
-- name    : P2M_GlobalTheory_T_discreteSeries_coefficient_expansion_bound_ball__27913f82d2bf
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T01:43:39.428905+00:00
-- url     : https://prove2.me/theorems/099f10a7-27c6-56c6-a019-0db57fff4135
-- title:
--   P2 M Global Theory T discrete Series coefficient expansion bound ball  27913f82d2bf: P2 M Global Theory T discrete Series coefficient expansion bound ball  27913f82d2bf
-- statement:
--   The P2 M Global Theory T discrete Series coefficient expansion bound ball  27913f82d2bf construction uses the P2 M Global Theory T discrete Series coefficient expansion bound ball  27913f82d2bf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/DiscreteSeriesCoefficientExpansionBoundBallStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/DiscreteSeriesCoefficientExpansionBoundBallStatement.lean#L9-L10

import Mathlib
import Definitions.hex_74.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DiscreteSeriesCoefficientExpansionBoundBall
import Definitions.hex_03.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Jets_SupWOfSup
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_04.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormSqUnitNormalizationLe
import Definitions.hex_1a.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DiscreteSeriesCoefficientExpansionBoundBallStatement
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport BpJoin Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_discreteSeries_coefficient_expansion_bound_ball__27913f82d2bf : ∀ (C : ℝ), 0 ≤ C → ∀ (P : M.Par) (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (p : KB.Pl P Wp Wq) (lam : Fin (2 * P.r + P.k + 1) → ℝ) (b bv ga h : ℝ) (q0 : ℕ) (a₁ : ℕ) (ν₀ : Fin (2 * P.r + P.k + 1) → ℤ) (R0 : Rep P.k P.r) (f : B.Mat P.k P.r → (Wq →L[ℂ] Wp)), Num P.k P.r lam P.u b bv ga h q0 → Num P.k P.r lam P.u' b bv ga h q0 → P.T ≤ b ^ (C * ((2 * P.r + 2 : ℕ) : ℝ)) → P.T' ≤ b ^ (C * ((2 * P.r + 2 : ℕ) : ℝ)) → n1 ν₀ + (P.r + 1) * a₁ + (P.r + 1) * (P.r + 2) ≤ q0 → R0.IsDS (PI.BesselPeriodGGP.eps48 P.k P.r) (fun a => lam a + (ν₀ a : ℝ)) → PI.CapelliEig.IsKFinCoefT (k := P.k) (r := P.r) R0.σ f → Formalism.FourierDecayAlt.P.CutBP.BigCellDerivativeExpansion p f b (C / 2 + 6) a₁ := by sorry

alias «GlobalTheory».«T».«discreteSeries_coefficient_expansion_bound_ball'» := P2M_GlobalTheory_T_discreteSeries_coefficient_expansion_bound_ball__27913f82d2bf
