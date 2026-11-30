-- Prove2me | solution 1 for P2M_Formalism_FourierDecayAlt_P_BorderedDeterminants_borderS__abd50ed5d9f5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T04:21:29.221065+00:00
-- url     : https://prove2.me/submissions/4a4e6732-4af5-4b5b-a48d-4fc36ad8e1bb

import Definitions.hex_b8.hex_6f.Def_Formalism_HermitianCurvature_CapelliDeterminantAndBranching
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_85.hex_d7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuantumMinorCommutation
import Definitions.hex_26.hex_27.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_QuantumDetHighestWeightHolds
import Definitions.hex_7e.hex_10.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ShiftedGeneratorEqIteSmulAdd
import Definitions.hex_bf.hex_5f.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_GeneratorCommutatorQuantumDet
import Definitions.hex_aa.hex_d4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BorderedDeterminants
import Theorems.hex_52.hex_7c.Thm_Formalism_FourierDecayAlt_P_QuantumMinorCommutation_sgn_congr
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_83.hex_f1.Thm_Formalism_FourierDecayAlt_P_Qx6_Tm_ne
import Theorems.hex_ef.hex_98.Thm_Formalism_FourierDecayAlt_P_Qx6_add_eq_sub_of
import Theorems.hex_fc.hex_3a.Thm_Formalism_FourierDecayAlt_P_Qx6_expLCS
import Theorems.hex_c3.hex_c3.Thm_Formalism_FourierDecayAlt_P_Qx6_qm_dropS
import Theorems.hex_51.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx6_sgn_congr
import Theorems.hex_67.hex_ef.Thm_Formalism_FourierDecayAlt_P_expansion_first_line
import Theorems.hex_e3.hex_ab.Thm_Formalism_FourierDecayAlt_P_expansion_last_column
import Theorems.hex_16.hex_cd.Thm_Formalism_REAL_quantumMinorRowSkew_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.BorderedDeterminants
open Formalism.REAL Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr
variable {A : Type} [Ring A] [Algebra ℂ A]
namespace Formalism.FourierDecayAlt.P.BorderedDeterminants
theorem _root_.solution {n m : ℕ} (E : Fin n → Fin n → A) (es : Fin n) (v : Fin m → Fin n) (hE : GlRel E)
    (hvs : ∀ j, v j ≠ es) (u : ℂ) :
    qminor E (bS v es) (bS v es) u = qminor E v v u * Tm E (u - (m : ℂ)) es es -
      ∑ w : Fin m, ∑ x : Fin m, (((-1 : ℤ) ^ ((w : ℕ) + (x : ℕ)) : ℤ) : A) *
        (E es (v x) * qminor E (v ∘ skip1 w) (v ∘ skip1 x) u * E (v w) es) := by
  rw [Qx6.expLCS E expansion_last_column, add_comm]
  refine Qx6.add_eq_sub_of ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  rw [Qx6.qm_dropS E expansion_first_line quantumMinorRowSkew_holds hE, Finset.sum_mul, Finset.smul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Qx6.Tm_ne E _ (hvs w), Qx6.Tm_ne E _ (hvs x).symm, ← zsmul_eq_mul, smul_mul_assoc, smul_smul, ← pow_add,
    ← neg_smul]
  congr 1
  rw [Qx6.sgn_congr (b := (w : ℕ) + (x : ℕ) + 1) (by omega), pow_succ]
  ring
end Formalism.FourierDecayAlt.P.BorderedDeterminants
