-- Prove2me | Theorems.hex_43.hex_73.Thm_Formalism_L2_AlgTh_TensorIntegralTorsion_odd_b
-- name    : Formalism.L2.AlgTh.TensorIntegralTorsion.odd_b
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T16:00:04.656829+00:00
-- url     : https://prove2.me/theorems/4373dcef-6b55-54d3-83e0-1248d693fa68
-- title:
--   Tensor Integral Torsion: odd b
-- statement:
--   The Tensor Integral Torsion construction uses the odd b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/AlgebraicTheory/AlgebraicTheoryProofs/TensZEt.lean#L16-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/AlgebraicTheory/AlgebraicTheoryProofs/TensZEt.lean#L16-L25

import Definitions.hex_6b.hex_61.Def_Formalism_LocalToGlobal_AlgebraicTheory_StatementC
import Definitions.hex_f5.hex_3e.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_IntOpTwoFreeOf
import Definitions.hex_cd.hex_38.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_TensZEt
import Theorems.hex_de.hex_bd.Thm_Formalism_L2_Th1_GD_GramFrameMultiplicativityLemmas_odd_b
import Theorems.hex_09.hex_a6.Thm_Formalism_L2_Th1_H_CmData_odd_b
import Theorems.hex_a5.hex_79.Thm_Formalism_L2_Th1_H_IsQuadFn_pow4
import Theorems.hex_74.hex_b9.Thm_Formalism_L2_Th1_Top_HAux_odd_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.AlgTh
open Formalism.L2.Th1.H (cmL CmOK matH stdH stdLat blk4 pow4 imgLat relIdx IsIsom IsSelfDual Th alphaQ kernel4 opU taylorMv)
open Formalism.L2.Th1.Top (IsLatH thetaZ)
open Formalism.L2.Th1.G (linSub)
open Formalism.L2.Th1.CM (omegaK)
open Formalism.L2.AlgTh.TensorIntegralTorsion

theorem Formalism.L2.AlgTh.TensorIntegralTorsion.odd_b {a : ℕ} {b c : ℤ} {d : ℕ} (hOK : CmOK a b c d) : ∃ k : ℤ, b = 2 * k + 1 := by sorry
