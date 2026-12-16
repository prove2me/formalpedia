-- Prove2me | Theorems.hex_21.hex_0b.Thm_GlobalTheory_GradedLogDeriv_bound_key
-- name    : GlobalTheory.GradedLogDeriv.bound_key
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T20:24:35.953153+00:00
-- url     : https://prove2.me/theorems/210be5ee-70fb-595a-857d-f117b7b9a4e0
-- title:
--   Graded Log Deriv: bound key
-- statement:
--   The Graded Log Deriv construction uses the bound key property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianMetricDerivativeBound.lean#L104-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianMetricDerivativeBound.lean#L104-L206

import Mathlib
import Definitions.hex_bc.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WirtConst
import Definitions.hex_59.hex_01.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DualGramInterpGram
import Definitions.hex_34.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FderivDetEqTraceAdjugateStatement
import Definitions.hex_56.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianDerivWirtingerDecompositionStatement
import Definitions.hex_05.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PositiveDefiniteLeadingMinorInverseBoundStatement
import Definitions.hex_e8.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianBoundedFormMulVecBoundStatement
import Definitions.hex_03.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceProductSubmatrixNormBoundStatement
import Definitions.hex_55.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianMetricDerivativeBound
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_01.hex_d4.Thm_GlobalTheory_ZH_CrdIso_rr
import Theorems.hex_c5.hex_02.Thm_GlobalTheory_ZM_RepBC_rr
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.MatDeriv GlobalTheory.GradedNorm Matrix ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexOrder Topology
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GradedLogDeriv

theorem GlobalTheory.GradedLogDeriv.bound_key {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (m : ℕ) (Hh H0 : E → Matrix (Fin m) (Fin m) ℂ)
    (rr : E → ℝ) (q : E → E → ℝ) (μ K c₀ C₀ : ℝ) (hm : 0 < m) (hc₀ : 0 < c₀) (hμ : 0 ≤ μ) (w : E) (hr : 1 ≤ rr w)
    (hPh : (Hh w).PosDef) (hP0 : (H0 w).PosDef)
    (h2 : ∀ v : Fin m → ℂ, c₀ * ‖v‖ ^ 2 ≤ (star v ⬝ᵥ H0 w *ᵥ v).re ∧ (star v ⬝ᵥ H0 w *ᵥ v).re ≤ C₀ * ‖v‖ ^ 2 ∧
      rr w ^ (-μ) * (star v ⬝ᵥ H0 w *ᵥ v).re ≤ (star v ⬝ᵥ Hh w *ᵥ v).re ∧
      (star v ⬝ᵥ Hh w *ᵥ v).re ≤ rr w ^ μ * (star v ⬝ᵥ H0 w *ᵥ v).re) (ξ : E)
    (h3 : c₀ * ‖ξ‖ ≤ q w ξ ∧ ∀ v : Fin m → ℂ, ‖((H0 w)⁻¹ * wirt H0 w ξ) *ᵥ v‖ ≤ C₀ * ‖ξ‖ * ‖v‖ ∧
      ‖((Hh w)⁻¹ * wirt Hh w ξ - (H0 w)⁻¹ * wirt H0 w ξ) *ᵥ v‖ ≤ K * rr w ^ μ * Real.exp (rr w / 2) * q w ξ * ‖v‖) :
    0 ≤ C₀ ∧ ∀ k : Fin (m + 1),
      ‖(((Hh w).submatrix (Fin.castLE (Nat.le_of_lt_succ k.isLt)) (Fin.castLE (Nat.le_of_lt_succ k.isLt)))⁻¹ *
          (wirt Hh w ξ).submatrix (Fin.castLE (Nat.le_of_lt_succ k.isLt)) (Fin.castLE (Nat.le_of_lt_succ k.isLt))).trace -
        (((H0 w).submatrix (Fin.castLE (Nat.le_of_lt_succ k.isLt)) (Fin.castLE (Nat.le_of_lt_succ k.isLt)))⁻¹ *
          (wirt H0 w ξ).submatrix (Fin.castLE (Nat.le_of_lt_succ k.isLt)) (Fin.castLE (Nat.le_of_lt_succ k.isLt))).trace‖ ≤
      4 * m ^ 3 * C₀ / c₀ * (|K| + 2 * C₀ / c₀) * (rr w ^ μ) ^ 3 * Real.exp (rr w / 2) * q w ξ := by sorry
