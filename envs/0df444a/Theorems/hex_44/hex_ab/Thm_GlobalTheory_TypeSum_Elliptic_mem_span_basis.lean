-- Prove2me | Theorems.hex_44.hex_ab.Thm_GlobalTheory_TypeSum_Elliptic_mem_span_basis
-- name    : GlobalTheory.TypeSum.Elliptic.mem_span_basis
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:47:33.321731+00:00
-- url     : https://prove2.me/theorems/44abe335-550b-5b94-819b-18b044b33efb
-- title:
--   Elliptic: mem span basis
-- statement:
--   The Elliptic construction uses the mem span basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/EllipticEstimateWordLeOnePlusLaplacianPow.lean#L235-L303
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/EllipticEstimateWordLeOnePlusLaplacianPow.lean#L235-L303

import Mathlib
import Definitions.hex_2d.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_InvSqrtTwo
import Definitions.hex_50.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHermitianJmBracket
import Definitions.hex_58.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EllipticEstimateWordLeOnePlusLaplacianPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.TypeSum GlobalTheory.TypeSum.CasBasis GlobalTheory.LowTypeDetermined
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.TypeSum GlobalTheory.TypeSum.Elliptic
variable {n : ℕ}

theorem GlobalTheory.TypeSum.Elliptic.mem_span_basis (ε : Fin n → Bool) {X : Mx n} (hX : X ∈ lieSet ε) :
    X ∈ Submodule.span ℝ {Z | Z ∈ kList ε ++ pList ε} := by sorry
