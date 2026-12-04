-- Prove2me | Theorems.hex_07.hex_6f.Thm_P2M_GlobalTheory_T_height_function_continuous_pos__aaec7a0106ea
-- name    : P2M_GlobalTheory_T_height_function_continuous_pos__aaec7a0106ea
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T21:33:02.562794+00:00
-- url     : https://prove2.me/theorems/076fd518-525e-52fd-8b8e-01ccc623a2c5
-- title:
--   P2 M Global Theory T height function continuous pos  aaec7a0106ea: P2 M Global Theory T height function continuous pos  aaec7a0106ea
-- statement:
--   The P2 M Global Theory T height function continuous pos  aaec7a0106ea construction uses the P2 M Global Theory T height function continuous pos  aaec7a0106ea property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeightContinuousPosStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeightContinuousPosStatement.lean#L10-L11

import Mathlib
import Definitions.hex_d0.hex_db.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeightContinuousPos
import Definitions.hex_53.hex_b3.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HypothesesE
import Definitions.hex_ef.hex_5f.Def_Development_WeilBound_ThetaLifts_LatticeBasics_UnfoldC
import Definitions.hex_18.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeightContinuousPosStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
open GlobalTheory.Doubling (absE)
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_height_function_continuous_pos__aaec7a0106ea : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (n : ℕ) (Y : Spc F E n) (r s : ℕ), B.IsGood σ → 1 ≤ n → (Y.IsHerm σ B r s ∨ Y.IsSkew σ B r s) → ∀ (b : GL (Fin n ⊕ Fin n) E) (K : Subgroup (G2 σ Y)) (a : G2 σ Y → ℝ), IsFrame2 σ Y b → IsStdK (σ := σ) (Y := Y) B b K → IsHgt K a → Continuous a ∧ ∀ x, 0 < a x := by sorry

alias «GlobalTheory».«T».«height_function_continuous_pos'» := P2M_GlobalTheory_T_height_function_continuous_pos__aaec7a0106ea
