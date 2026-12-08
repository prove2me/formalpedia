-- Prove2me | Theorems.hex_3b.hex_37.Thm_GlobalTheory_T_adelicMatrixRealSize_le_const_mul_of_compact_translate
-- name    : GlobalTheory.T.adelicMatrixRealSize_le_const_mul_of_compact_translate
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T22:02:25.657097+00:00
-- url     : https://prove2.me/theorems/3b37459c-1cfa-5e6a-ae40-959ba2c505ac
-- title:
--   T: adelic Matrix Real Size le const mul of compact translate
-- statement:
--   The T construction uses the adelic Matrix Real Size le const mul of compact translate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicMatrixRealSizeLeConstMulOfCompactTranslateStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicMatrixRealSizeLeConstMulOfCompactTranslateStatement.lean#L12-L13

import Mathlib
import Definitions.hex_45.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicMatrixRealSizeLeConstMulOfCompactTranslate
import Definitions.hex_87.hex_79.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__WeilThetaConvergence_fa24687589fc1f8b
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_fc.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealSizeNonneg
import Definitions.hex_41.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicMatrixRealSizeLeConstMulOfCompactTranslateStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.adelicMatrixRealSize_le_const_mul_of_compact_translate : ∀ (D : D7) (θ : InfFam D), IsInfFam θ → ∀ (V : HSp D) (n : ℕ) (Q : Set (GA D V)), IsCompact Q → ∃ C : ℝ, 1 ≤ C ∧ ∀ y ∈ Q, ∀ x : Mx D V.rank n, GlobalTheory.Unf.realSize θ x ≤ C * GlobalTheory.Unf.realSize θ (HMul.hMul (Formalism.L2.Theta.mt V y⁻¹) x : Mx D V.rank n) := by sorry
