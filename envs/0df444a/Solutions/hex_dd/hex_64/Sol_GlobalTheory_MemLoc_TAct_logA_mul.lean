-- Prove2me | solution 1 for GlobalTheory.MemLoc.TAct.logA_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T08:57:35.220201+00:00
-- url     : https://prove2.me/submissions/af42b596-1c0b-432b-b19a-6f02a5830cc6

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_4f.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Acris0TorsionFree
import Definitions.hex_37.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneAddMulDerivativeTrunc
import Definitions.hex_a9.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AcrisToBdRPlusInjectiveStatement
import Definitions.hex_a1.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLogTeichmullerAcrisEqMuMulUnitStatement
import Definitions.hex_06.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AcrisLogTeichmullerUniqueGaloisFrobeniusBdRStatement
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_ec.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AcrisGaloisActionFontaineTEqCyclotomic
import Theorems.hex_d0.hex_34.Thm_GlobalTheory_MemLoc_LogAdd_log_add
import Theorems.hex_2f.hex_11.Thm_GlobalTheory_T_acrisToBdRPlus_injective
import Theorems.hex_07.hex_58.Thm_GlobalTheory_T_acris_logTeichmuller_unique_galois_frobenius_bdR
import Theorems.hex_59.hex_47.Thm_GlobalTheory_T_exists_log_teichmuller_acris_eq_mu_mul_unit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MemLoc GlobalTheory.MemLoc.TAct
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
set_option allowUnsafeReducibility true in
attribute [local irreducible] Per.Acris Per.Bcris
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.MemLoc.TAct
theorem _root_.solution {j : Per.Acris l →+* Per.BdRp l} (hj : IsCrisP j) {e e' : Per.Fl l} {y y' : Per.Acris l}
    (he : e.untilt = 1) (he' : e'.untilt = 1) (hy : IsLogA e y) (hy' : IsLogA e' y') :
    IsLogA (e * e') (y + y') := by
  have hee : (e * e').untilt = 1 := by rw [map_mul, he, he', one_mul]
  obtain ⟨z, _, hz, -, -⟩ := GlobalTheory.T.exists_log_teichmuller_acris_eq_mu_mul_unit l (e * e') hee
  have h := GlobalTheory.MemLoc.LogAdd.log_add l e e' (j y) (j y') (j z) he he'
    ((GlobalTheory.T.acris_logTeichmuller_unique_galois_frobenius_bdR l e y he hy).2.2.2 j hj) ((GlobalTheory.T.acris_logTeichmuller_unique_galois_frobenius_bdR l e' y' he' hy').2.2.2 j hj)
    ((GlobalTheory.T.acris_logTeichmuller_unique_galois_frobenius_bdR l _ z hee hz).2.2.2 j hj)
  rw [← map_add] at h
  rw [← GlobalTheory.T.acrisToBdRPlus_injective l j hj h]
  exact hz
end GlobalTheory.MemLoc.TAct
