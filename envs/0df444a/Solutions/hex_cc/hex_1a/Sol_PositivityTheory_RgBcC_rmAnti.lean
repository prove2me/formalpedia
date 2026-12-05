-- Prove2me | solution 1 for PositivityTheory.RgBcC.rmAnti
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:53:19.831457+00:00
-- url     : https://prove2.me/submissions/04177ed3-ec06-4612-b7e5-a9bc94ee1a12

import Definitions.hex_e8.hex_99.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_InverseLineDerivatives_HasDerivAtInvLine
import Definitions.hex_6a.hex_4a.Def_P2M_ArchDetOneAddSingle
import Definitions.hex_bd.hex_d5.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_InverseLineDerivatives_RmAnti
import Theorems.hex_d3.hex_42.Thm_GlobalTheory_BrCompare_dualWeyl_le_of_rowE_stable
import Theorems.hex_a0.hex_4b.Thm_GlobalTheory_CompanionTheory_WaveMult_GenTr_map_phiSeq
import Theorems.hex_74.hex_c5.Thm_GlobalTheory_CompanionTheory_WaveMult_GlTranspose_trE_transpose_eq_phiSeq
import Theorems.hex_b0.hex_42.Thm_GlobalTheory_CompanionTheory_WaveMult_ValPhi_gelfVal_neg_eq_phiSeq
import Theorems.hex_98.hex_80.Thm_GlobalTheory_Mem_GelfCheck_trace_pow_apply
import Theorems.hex_1b.hex_06.Thm_PositivityTheory_RgBcC_Cxd2_Alg_At_pow
import Theorems.hex_eb.hex_6e.Thm_PositivityTheory_RgBcC_Cxd2_Alg_Et_eq
import Theorems.hex_67.hex_85.Thm_PositivityTheory_RgBcC_Cxd2_Alg_Et_hw
import Theorems.hex_bd.hex_57.Thm_PositivityTheory_RgBcC_Cxd2_Alg_extL_wb
import Theorems.hex_d0.hex_0d.Thm_PositivityTheory_RgBcC_Cxd2_Alg_gelfC_eq
import Theorems.hex_44.hex_6b.Thm_PositivityTheory_RgBcC_Cxd2_Alg_glRel_At
import Theorems.hex_97.hex_5f.Thm_PositivityTheory_RgBcC_Cxd2_Alg_glRel_Et
import Theorems.hex_1b.hex_00.Thm_PositivityTheory_RgBcC_Cxd2_Alg_natW_anti
import Theorems.hex_cf.hex_29.Thm_PositivityTheory_RgBcC_Cxd2_Alg_pow_neg_of
import Theorems.hex_da.hex_18.Thm_PositivityTheory_RgBcC_Cxd2_Alg_trE_eq
import Theorems.hex_f8.hex_cb.Thm_PositivityTheory_RgBcC_Cxd2_Alg_trace_comm
import Theorems.hex_0b.hex_e0.Thm_PositivityTheory_RgBcC_Cxd2_atDer
import Theorems.hex_73.hex_1a.Thm_PositivityTheory_RgBcC_Cxd2_rmAnti_of
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open Matrix MvPolynomial
namespace PositivityTheory.RgBcC.Cxd2.Alg
open GlobalTheory.Mem.Gelf (rowE GlRel gelfC)
variable {n : ℕ}
theorem trace_on_model (lam : Fin n → ℤ) (hlam : Antitone lam) (k : ℕ) {f : MvPolynomial (Fin n × Fin n) ℂ}
    (hf : f ∈ Formalism.BasicNotions.nablaSq ℂ n (dw lam)) :
    (Et lam ^ k).trace f = gelfC (fun a => (lam a : ℂ)) k • f := by
  have hE := glRel_Et lam
  have hstab : ∀ a b, ∀ g ∈ LinearMap.ker ((Et lam ^ k).trace - gelfC (fun a => (lam a : ℂ)) k • 1),
      GlobalTheory.Mem.Gelf.rowE ℂ n n a b g ∈ LinearMap.ker ((Et lam ^ k).trace - gelfC (fun a => (lam a : ℂ)) k • 1) := by
    intro a b g hg
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at hg
    have hr : GlobalTheory.Mem.Gelf.rowE ℂ n n a b = Et lam a b
        - (if a = b then (((dw lam).detShift : ℤ) : ℂ) • (1 : Module.End ℂ (MvPolynomial (Fin n × Fin n) ℂ)) else 0) := by
      rw [Et_eq]
      simp
    have hcomm : (Et lam ^ k).trace * GlobalTheory.Mem.Gelf.rowE ℂ n n a b = GlobalTheory.Mem.Gelf.rowE ℂ n n a b * (Et lam ^ k).trace := by
      rw [hr, mul_sub, sub_mul, ← trace_comm lam k a b]
      split_ifs <;> simp [smul_mul_assoc, mul_smul_comm]
    have hg2 := congrArg (fun L : Module.End ℂ (MvPolynomial (Fin n × Fin n) ℂ) => L g) hcomm
    simp only [Module.End.mul_apply] at hg2
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero, hg2, hg]
    simp
  have hhw : Formalism.GradedWeylDivisibility.hw ℂ le_rfl (dw lam).natW ∈ LinearMap.ker ((Et lam ^ k).trace - gelfC (fun a => (lam a : ℂ)) k • 1) := by
    obtain ⟨h1, h2⟩ := Et_hw lam hlam
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero, GlobalTheory.Mem.GelfCheck.trace_pow_apply hE h1 h2 k]
    simp
  have hle := GlobalTheory.BrCompare.dualWeyl_le_of_rowE_stable ℂ n (dw lam).natW (natW_anti lam) _ hhw hstab
  have := hle hf
  rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at this
  simpa using this
end PositivityTheory.RgBcC.Cxd2.Alg
end
end
section
noncomputable section
open Matrix MvPolynomial
namespace PositivityTheory.RgBcC.Cxd2.Alg
open GlobalTheory.Mem.Gelf (rowE GlRel gelfC)
variable {n : ℕ}
theorem atTrace' : AtTrace := by
  intro n lam hlam k
  ext i j
  rw [Matrix.trace, Matrix.sum_apply]
  simp only [Matrix.diag_apply, At_pow, matB]
  have e : ∑ a, Cxc.extL lam i ((Et lam ^ k) a a ((wb lam j : Formalism.BasicNotions.nablaSq ℂ n (dw lam)) : MvPolynomial (Fin n × Fin n) ℂ)) =
      Cxc.extL lam i ((Et lam ^ k).trace ((wb lam j : Formalism.BasicNotions.nablaSq ℂ n (dw lam)) : MvPolynomial (Fin n × Fin n) ℂ)) := by
    rw [Matrix.trace, LinearMap.sum_apply, map_sum]
    rfl
  rw [e, trace_on_model lam hlam k (wb lam j).2, map_smul, extL_wb, gelfC_eq, Matrix.smul_apply]
end PositivityTheory.RgBcC.Cxd2.Alg
end
end
section
noncomputable section
open Matrix MvPolynomial
namespace PositivityTheory.RgBcC.Cxd2.Alg
open GlobalTheory.Mem.Gelf (rowE GlRel gelfC)
variable {n : ℕ}
theorem atTraceT' : AtTraceT := by
  intro n lam hlam k
  set A := Matrix (Jd n lam) (Jd n lam) ℂ
  set e : Fin n → Fin n → A := fun a b => At lam a b
  have he : ∀ a b c d, e a b * e c d - e c d * e a b = (if b = c then e a d else 0) - (if a = d then e c b else 0) :=
    fun a b c d => glRel_At lam a b c d
  have hT := GlobalTheory.CompanionTheory.WaveMult.GlTranspose.trE_transpose_eq_phiSeq n e he k
  have htr : GlobalTheory.CompanionTheory.WaveMult.trE e = fun m => algebraMap ℂ A (GlobalTheory.Dec.gelfVal (infOf lam true) m) := by
    funext m
    rw [trE_eq, Algebra.algebraMap_eq_smul_one]
    exact atTrace' n lam hlam m
  have hφ := GlobalTheory.CompanionTheory.WaveMult.GenTr.map_phiSeq (algebraMap ℂ A) (n : ℂ) (GlobalTheory.Dec.gelfVal (infOf lam true)) k
  rw [map_natCast] at hφ
  have hneg := GlobalTheory.CompanionTheory.WaveMult.ValPhi.gelfVal_neg_eq_phiSeq n (infOf lam true) k
  have hinf : (fun a => -(infOf lam true a)) = infOf lam false := by
    funext a; simp [infOf]
  rw [hinf] at hneg
  have h1 : (Matrix.of fun a b => -(At lam b a)) ^ k = ((-1 : ℂ) ^ k) • (Matrix.of fun a b => e b a) ^ k :=
    pow_neg_of (fun a b => e b a) k
  have h2 : GlobalTheory.CompanionTheory.WaveMult.phiSeq (n : A) (fun m => algebraMap ℂ A (GlobalTheory.Dec.gelfVal (infOf lam true) m)) k =
      algebraMap ℂ A (GlobalTheory.CompanionTheory.WaveMult.phiSeq (n : ℂ) (GlobalTheory.Dec.gelfVal (infOf lam true)) k) := by
    rw [hφ]; rfl
  rw [h1, Matrix.trace_smul, ← trE_eq, hT, htr, h2, ← hneg, Algebra.algebraMap_eq_smul_one, smul_smul, ← mul_assoc,
    ← mul_pow]
  norm_num
end PositivityTheory.RgBcC.Cxd2.Alg
end
end
section
namespace PositivityTheory.RgBcC.Cxd2
theorem atTraceT : AtTraceT := Alg.atTraceT'
end PositivityTheory.RgBcC.Cxd2
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.RgBcC
theorem solution : RmAnti := by
  exact Cxd2.rmAnti_of Cxd2.atTraceT Cxd2.atDer
