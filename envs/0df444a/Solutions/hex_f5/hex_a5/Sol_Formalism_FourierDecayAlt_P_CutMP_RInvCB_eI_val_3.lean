-- Prove2me | solution 3 for Formalism.FourierDecayAlt.P.CutMP.RInvCB.eI_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:07:51.88848+00:00
-- url     : https://prove2.me/submissions/baccf4ec-1b46-4965-8478-dc2029ade50a

import Definitions.hex_8b.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvDefs
import Definitions.hex_89.hex_c4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdjointInverseTranslate_DetTransposeApply
import Definitions.hex_eb.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDRInvCB
import Theorems.hex_4b.hex_37.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_eI_val
import Theorems.hex_c6.hex_4b.Thm_Formalism_FourierDecayAlt_Q_LeftMultiplicationRule_eI_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP
open Matrix
noncomputable section
open Formalism.FourierDecayAlt.P.CutMP.RInvCB
variable {k r : ℕ}
theorem solution (i : Fin (2 * r + k + 1)) (h : i.val < r) : eI k r ⟨i.val, h⟩ = i := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold i.val; first | rfl | simp_all | ring | omega | grind | aesop)
