-- Prove2me | Theorems.hex_3a.hex_ea.Thm_GlobalTheory_FockHeisQuad_fockAct2_eq_heisOp_quad
-- name    : GlobalTheory.FockHeisQuad.fockAct2_eq_heisOp_quad
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:59:20.353977+00:00
-- url     : https://prove2.me/theorems/3aea8de8-f596-5076-b7b6-6af5371cb1ef
-- title:
--   Fock Heis Quad: fock Act2 eq heis Op quad
-- statement:
--   The Fock Heis Quad construction uses the fock Act2 eq heis Op quad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockAct2EqSymmetrisedHeisenbergQuadratic.lean#L139-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockAct2EqSymmetrisedHeisenbergQuadratic.lean#L139-L163

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_7a.hex_e6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_RealMetaplecticRepresentation
import Definitions.hex_1c.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CasimirFockAct1SubCasimirFockAct2
import Definitions.hex_b5.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockAct2EqSymmetrisedHeisenbergQuadratic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open MeasureTheory Formalism.BasicNotions.TH GlobalTheory.RealLift GlobalTheory.RealWeil
noncomputable section
noncomputable section
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.FockHeisQuad

theorem GlobalTheory.FockHeisQuad.fockAct2_eq_heisOp_quad : ∀ (P Q R S : ℕ) (Y : Mat R S), Y ∈ upq R S →
    fockAct2 P Q R S Y = (4 * Real.pi * Complex.I : ℂ)⁻¹ • ∑ a : Ix P Q, ∑ b : Ix R S, (lineSign a b / 4) •
      ((heisOp (Matrix.single a b (1 : ℂ) * Yᵀ) * heisOp (Matrix.single a b Complex.I) +
          heisOp (Matrix.single a b Complex.I) * heisOp (Matrix.single a b (1 : ℂ) * Yᵀ)) -
        (heisOp (Matrix.single a b Complex.I * Yᵀ) * heisOp (Matrix.single a b (1 : ℂ)) +
          heisOp (Matrix.single a b (1 : ℂ)) * heisOp (Matrix.single a b Complex.I * Yᵀ))) := by sorry
