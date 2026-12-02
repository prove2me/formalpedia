-- Prove2me | solution 1 for HKOT23.GKKT.symmetric_average_norm_le_one
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T10:37:39.993587+00:00
-- url     : https://prove2.me/submissions/a047dc6e-3acc-412a-b82e-abb86189544b

import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_47.hex_0d.Thm_HKOT23_GKKT_permutationOp_unitary
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
open MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace HKOT23.GKKT
end HKOT23.GKKT
open HKOT23.GKKT

theorem solution (d r : ℕ) (hd : 0 < d) :
    ‖(1/(r.factorial:ℝ)) • (∑ π : Equiv.Perm (Fin r),
      IncoherentPurity.Adaptive.permutationOp d r π)‖ ≤ 1 := by
  classical
  letI : Nonempty (Fin r → Fin d) := ⟨fun _ => ⟨0,hd⟩⟩
  have hp (π : Equiv.Perm (Fin r)) :
      ‖IncoherentPurity.Adaptive.permutationOp d r π‖=1 :=
    CStarRing.norm_of_mem_unitary (HKOT23.GKKT.permutationOp_unitary d r π)
  have hsum : ‖∑ π : Equiv.Perm (Fin r),
      IncoherentPurity.Adaptive.permutationOp d r π‖ ≤ (r.factorial:ℝ) := by
    calc
      _ ≤ ∑ π : Equiv.Perm (Fin r), ‖IncoherentPurity.Adaptive.permutationOp d r π‖ := norm_sum_le _ _
      _ = _ := by simp [hp,Fintype.card_perm]
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ 1/(r.factorial:ℝ))]
  calc
    _ ≤ (1/(r.factorial:ℝ))*(r.factorial:ℝ) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 1 := by field_simp
