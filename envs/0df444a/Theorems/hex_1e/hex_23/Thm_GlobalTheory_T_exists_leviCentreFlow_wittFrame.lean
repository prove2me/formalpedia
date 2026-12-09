-- Prove2me | Theorems.hex_1e.hex_23.Thm_GlobalTheory_T_exists_leviCentreFlow_wittFrame
-- name    : GlobalTheory.T.exists_leviCentreFlow_wittFrame
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T07:06:11.880703+00:00
-- url     : https://prove2.me/theorems/1e236948-32f3-56fc-8caa-70bc2369b01f
-- title:
--   T: exists levi Centre Flow witt Frame
-- statement:
--   The T construction uses the exists levi Centre Flow witt Frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLeviCentreFlowWittFrameStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLeviCentreFlowWittFrameStatement.lean#L8-L9

import Mathlib
import Definitions.hex_a0.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviCentreFlowWittFrame
import Definitions.hex_90.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ScalesBy
import Definitions.hex_2e.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviCentreFlowWittFrameStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.ResLine GlobalTheory.ResidueEisenstein
open GlobalTheory.Doubling (absE)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_leviCentreFlow_wittFrame : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ) (J : Matrix (Fin n) (Fin n) E) (r : ℕ) (X Y : Matrix (Fin n) (Fin (r + 1)) E), IsCMExt F E σ → IsHermND σ J → IsWittFrame σ J X Y → ∃ b : ℝ → GAd σ J, IsFlowJ σ J X Y b := by sorry
