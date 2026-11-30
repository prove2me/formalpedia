-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Dx1.Rel.ptRelevant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:31:55.248959+00:00
-- url     : https://prove2.me/submissions/f627b635-a4e2-4461-ba5c-1eb4c66f5988

import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Theorems.hex_b1.hex_b5.Thm_Formalism_FourierDecayAlt_P_Dx1_partner_spec
import Theorems.hex_c5.hex_b2.Thm_Formalism_FourierDecayAlt_P_Dx1_Rel_partner_spec
import Theorems.hex_aa.hex_ba.Thm_Formalism_FourierDecayAlt_P_Dx1_Rel_scal_ne
import Theorems.hex_85.hex_ca.Thm_Formalism_FourierDecayAlt_P_Dx1_Rel_block
import Theorems.hex_a9.hex_99.Thm_Formalism_FourierDecayAlt_P_Dx1_Rel_core
import Theorems.hex_8c.hex_78.Thm_Formalism_FourierDecayAlt_P_Dx1_Rel_expand
import Theorems.hex_65.hex_5a.Thm_Formalism_FourierDecayAlt_P_Dx1_Rel_Bm_upper
import Theorems.hex_58.hex_28.Thm_Formalism_FourierDecayAlt_P_Dx1_Rel_Bm_diag
import Theorems.hex_02.hex_3c.Thm_Formalism_FourierDecayAlt_P_Dx1_Rel_zhat_eq
import Theorems.hex_c5.hex_a3.Thm_Formalism_FourierDecayAlt_P_Dx1_Rel_ell_eq
import Theorems.hex_3d.hex_8b.Thm_Formalism_FourierDecayAlt_P_B1_core
import Theorems.hex_35.hex_ec.Thm_Formalism_FourierDecayAlt_P_Mx8_z_mem
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_67.hex_27.Thm_Formalism_FourierDecayAlt_Q_LeftMultiplicationRule_core
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.D Formalism.REAL Formalism.QuantumDeterminants Finset
open scoped ComplexConjugate Matrix
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Dx1 Formalism.FourierDecayAlt.P.Dx1.Rel
noncomputable section
open Classical
namespace Formalism.FourierDecayAlt.P.Dx1.Rel
theorem _root_.solution : PtRelevant := by
  intro k r Wp Wq _ _ _ _ D p γ hp hγ hZ
  refine ⟨hγ, ?_⟩
  rintro ρ ⟨hρN, hρ'N⟩
  have hU : IsUnit γ.det := by
    by_contra hn
    have h0 : γ⁻¹ = 0 := Matrix.nonsing_inv_apply_not_isUnit γ hn
    have := hρ'N.2.2 ⟨r, by omega⟩ ⟨r, by omega⟩ le_rfl (by simp) le_rfl
    rw [h0] at this; simp at this
  have hcomm : γ * (γ⁻¹ * ρ * γ) = ρ * γ := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv γ hU, Matrix.one_mul]
  set ρ' := γ⁻¹ * ρ * γ with hρ'
  set B := Bm k r D.z ρ with hBdef
  set A := Bm k r D.z' ρ' with hAdef
  have hB := expand D.z D.z_mem ρ hρN
  have hA := expand D.z' D.z'_mem ρ' hρ'N
  have hunit : ρᴴ * Hpk k r * ρ = Hpk k r := hρN.1
  have key : Bᴴ * Zhat k r D.z D.z' γ * A = Zhat k r D.z D.z' γ := by
    rw [zhat_eq]
    set F := Fm k r D.z
    set F' := Fm k r D.z'
    calc Bᴴ * (Fᴴ * Hpk k r * γ * F') * A = (F * B)ᴴ * (Hpk k r * (γ * (F' * A))) := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = (ρ * F)ᴴ * (Hpk k r * (γ * (ρ' * F'))) := by rw [hB, hA]
      _ = Fᴴ * ((ρᴴ * Hpk k r * ρ) * (γ * F')) := by
          rw [← Matrix.mul_assoc γ ρ' F', hcomm]; simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Fᴴ * Hpk k r * γ * F' := by rw [hunit]; simp only [Matrix.mul_assoc]
  have hsz : ptSize p = r + 1 := hp.2
  have hPlt : ∀ a : Fin (r + 1), ptPartner p a.val < r + 1 := fun a => by
    have := (partner_spec p a.val (by omega)).1; omega
  let P : Fin (r + 1) → Fin (r + 1) := fun a => ⟨ptPartner p a.val, hPlt a⟩
  let t : Fin (r + 1) → ℂ := fun a => ptScal p a.val
  have hP : ∀ a, P (P a) = a := fun a => Fin.ext (partner_spec p a.val (by omega)).2.1
  have ht : ∀ a, t a ≠ 0 := fun a => scal_ne p hp.1 a.val (by omega)
  have hblk : ∀ b : Fin r, ((P b.succ).val + 1 = (P b.castSucc).val ∧ t b.succ = t b.castSucc) ∨
      P b.castSucc < P b.succ := by
    intro b
    rcases block p b.val (by omega) with h | h
    · left; exact h
    · right; exact h
  have hZP : ptMatN p (r + 1) = Matrix.of fun i a => if i = P a then t a else 0 := by
    ext i a
    simp only [ptMatN, Matrix.of_apply]
    rw [(partner_spec p a.val (by omega)).2.2 i.val]
    simp only [P, t, Fin.ext_iff]
  have hcore := core r P hP t ht hblk A B (Bm_upper D.z' ρ' hρ'N) (Bm_diag D.z' ρ' hρ'N)
    (Bm_upper D.z ρ hρN) (by rw [← hZP, ← hZ]; exact key)
  unfold psi
  rw [ell_eq, ell_eq, ← hBdef, ← hAdef, hcore]
  congr 3
  simp [cStd, Complex.mul_re, Complex.conj_re, Complex.conj_im]
end Formalism.FourierDecayAlt.P.Dx1.Rel
