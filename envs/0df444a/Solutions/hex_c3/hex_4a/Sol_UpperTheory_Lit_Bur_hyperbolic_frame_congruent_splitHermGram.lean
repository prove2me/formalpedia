-- Prove2me | solution 1 for UpperTheory.Lit.Bur.hyperbolic_frame_congruent_splitHermGram
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:21:26.086959+00:00
-- url     : https://prove2.me/submissions/e5cfdf22-3ece-4bc6-ad4d-ab0cb007ae9b

import Mathlib
import Definitions.hex_1c.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselFrameTranslatedPerpOfIsFrame
import Definitions.hex_94.hex_92.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_HyperbolicFrameCongruentSplitHermGram
import Theorems.hex_fe.hex_1b.Thm_PI_HwUniqW_Hpk_mul_self
import Theorems.hex_e8.hex_f3.Thm_UpperTheory_Lit_Bur_BesselFrame_bf_symm
import Theorems.hex_bc.hex_08.Thm_UpperTheory_Lit_Bur_BesselFrame_entry_eq
import Theorems.hex_99.hex_ae.Thm_UpperTheory_Lit_Bur_BesselFrame_frameMat_bl
import Theorems.hex_73.hex_11.Thm_UpperTheory_Lit_Bur_BesselFrame_frameMat_eI
import Theorems.hex_72.hex_3f.Thm_UpperTheory_Lit_Bur_BesselFrame_frameMat_es
import Theorems.hex_96.hex_e7.Thm_UpperTheory_Lit_Bur_BesselFrame_frameMat_w
import Theorems.hex_fb.hex_b8.Thm_UpperTheory_Lit_Bur_BesselFrame_hpk_bb
import Theorems.hex_53.hex_7d.Thm_UpperTheory_Lit_Bur_BesselFrame_hpk_bs
import Theorems.hex_42.hex_12.Thm_UpperTheory_Lit_Bur_BesselFrame_hpk_bw
import Theorems.hex_25.hex_0e.Thm_UpperTheory_Lit_Bur_BesselFrame_hpk_eb
import Theorems.hex_49.hex_c4.Thm_UpperTheory_Lit_Bur_BesselFrame_hpk_ee
import Theorems.hex_ee.hex_df.Thm_UpperTheory_Lit_Bur_BesselFrame_hpk_es
import Theorems.hex_e1.hex_45.Thm_UpperTheory_Lit_Bur_BesselFrame_hpk_ew
import Theorems.hex_d7.hex_8e.Thm_UpperTheory_Lit_Bur_BesselFrame_hpk_ss
import Theorems.hex_6d.hex_2f.Thm_UpperTheory_Lit_Bur_BesselFrame_hpk_symm
import Theorems.hex_1c.hex_e4.Thm_UpperTheory_Lit_Bur_BesselFrame_hpk_ws
import Theorems.hex_a6.hex_19.Thm_UpperTheory_Lit_Bur_BesselFrame_hpk_ww
import Theorems.hex_bc.hex_9c.Thm_UpperTheory_Lit_Bur_BesselFrame_pos_cases
import Theorems.hex_fa.hex_cd.Thm_UpperTheory_Lit_Bur_BesselFrame_vec_eq
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open Matrix GlobalTheory.RealBessel GlobalTheory.BesselMapOne Formalism.L2.Theta GlobalTheory.SmVec
noncomputable section
namespace UpperTheory.Lit.Bur.BesselFrame
theorem exists_frame_matrix {m r : ℕ} {J : Matrix (Fin (2 * r + m + 1)) (Fin (2 * r + m + 1)) ℂ} (hH : Jᴴ = J)
    {Fa : Matrix (Fin (2 * r + m + 1)) (Fin m) ℂ} {e f : Matrix (Fin (2 * r + m + 1)) (Fin r) ℂ}
    {y : Fin (2 * r + m + 1) → ℂ} (h1 : Faᴴ * J * Fa = 1) (h2 : eᴴ * J * e = 0) (h3 : fᴴ * J * f = 0)
    (h4 : eᴴ * J * f = 1) (h5 : Faᴴ * J * e = 0) (h6 : Faᴴ * J * f = 0) (h7 : (Faᴴ * J) *ᵥ y = 0)
    (h8 : (eᴴ * J) *ᵥ y = 0) (h9 : (fᴴ * J) *ᵥ y = 0) (h10 : Formalism.QuantumDeterminants.herm J y y = -1) :
    ∃ Q Qi : Matrix (Fin (2 * r + m + 1)) (Fin (2 * r + m + 1)) ℂ, Q * Qi = 1 ∧ Qi * Q = 1 ∧
      Qᴴ * J * Q = Formalism.QuantumDeterminants.Hpk m r ∧ Q * colE m r = e ∧ Q * colW m r = Fa ∧
      Q *ᵥ Formalism.QuantumDeterminants.bvec (Formalism.QuantumDeterminants.wI m r (Fin.last m)) = y := by
  set Q := frameMat e f Fa y with hQ
  have ce : ∀ a, (fun k => Q k (Formalism.QuantumDeterminants.eI m r a)) = fun k => e k a :=
    fun a => funext fun k => frameMat_eI e f Fa y k a
  have cb : ∀ a, (fun k => Q k (PI.HwUniqW.bl m r a)) = fun k => Fa k a :=
    fun a => funext fun k => frameMat_bl e f Fa y k a
  have cw : (fun k => Q k (Formalism.QuantumDeterminants.wI m r (Fin.last m))) = y :=
    funext fun k => frameMat_w e f Fa y k
  have cs : ∀ a, (fun k => Q k (Formalism.QuantumDeterminants.esI m r a)) = fun k => f k a :=
    fun a => funext fun k => frameMat_es e f Fa y k a
  have sym : ∀ i j, bf J (fun k => Q k i) (fun k => Q k j) = Formalism.QuantumDeterminants.Hpk m r i j →
      bf J (fun k => Q k j) (fun k => Q k i) = Formalism.QuantumDeterminants.Hpk m r j i := fun i j h => by
    rw [bf_symm hH, h, hpk_symm i j]
  have pee : ∀ a b, bf J (fun k => Q k (Formalism.QuantumDeterminants.eI m r a)) (fun k => Q k (Formalism.QuantumDeterminants.eI m r b)) =
      Formalism.QuantumDeterminants.Hpk m r (Formalism.QuantumDeterminants.eI m r a) (Formalism.QuantumDeterminants.eI m r b) := fun a b => by
    rw [ce, ce, ← entry_eq, h2, hpk_ee]; rfl
  have peb : ∀ a b, bf J (fun k => Q k (PI.HwUniqW.bl m r b)) (fun k => Q k (Formalism.QuantumDeterminants.eI m r a)) =
      Formalism.QuantumDeterminants.Hpk m r (PI.HwUniqW.bl m r b) (Formalism.QuantumDeterminants.eI m r a) := fun a b => by
    refine sym _ _ ?_
    rw [ce, cb, bf_symm hH, ← entry_eq, h5, hpk_eb]; simp
  have pew : ∀ a, bf J (fun k => Q k (Formalism.QuantumDeterminants.eI m r a)) (fun k => Q k (Formalism.QuantumDeterminants.wI m r (Fin.last m))) =
      Formalism.QuantumDeterminants.Hpk m r (Formalism.QuantumDeterminants.eI m r a) (Formalism.QuantumDeterminants.wI m r (Fin.last m)) := fun a => by
    rw [ce, cw, ← vec_eq, h8, hpk_ew]; rfl
  have pes : ∀ a b, bf J (fun k => Q k (Formalism.QuantumDeterminants.eI m r a)) (fun k => Q k (Formalism.QuantumDeterminants.esI m r b)) =
      Formalism.QuantumDeterminants.Hpk m r (Formalism.QuantumDeterminants.eI m r a) (Formalism.QuantumDeterminants.esI m r b) := fun a b => by
    rw [ce, cs, ← entry_eq, h4, hpk_es]
  have pbb : ∀ a b, bf J (fun k => Q k (PI.HwUniqW.bl m r a)) (fun k => Q k (PI.HwUniqW.bl m r b)) =
      Formalism.QuantumDeterminants.Hpk m r (PI.HwUniqW.bl m r a) (PI.HwUniqW.bl m r b) := fun a b => by
    rw [cb, cb, ← entry_eq, h1, hpk_bb]
  have pbw : ∀ a, bf J (fun k => Q k (PI.HwUniqW.bl m r a)) (fun k => Q k (Formalism.QuantumDeterminants.wI m r (Fin.last m))) =
      Formalism.QuantumDeterminants.Hpk m r (PI.HwUniqW.bl m r a) (Formalism.QuantumDeterminants.wI m r (Fin.last m)) := fun a => by
    rw [cb, cw, ← vec_eq, h7, hpk_bw]; rfl
  have pbs : ∀ a b, bf J (fun k => Q k (PI.HwUniqW.bl m r a)) (fun k => Q k (Formalism.QuantumDeterminants.esI m r b)) =
      Formalism.QuantumDeterminants.Hpk m r (PI.HwUniqW.bl m r a) (Formalism.QuantumDeterminants.esI m r b) := fun a b => by
    rw [cb, cs, ← entry_eq, h6, hpk_bs]; rfl
  have pww : bf J (fun k => Q k (Formalism.QuantumDeterminants.wI m r (Fin.last m))) (fun k => Q k (Formalism.QuantumDeterminants.wI m r (Fin.last m))) =
      Formalism.QuantumDeterminants.Hpk m r (Formalism.QuantumDeterminants.wI m r (Fin.last m)) (Formalism.QuantumDeterminants.wI m r (Fin.last m)) := by
    rw [cw, hpk_ww]; exact h10
  have pws : ∀ b, bf J (fun k => Q k (Formalism.QuantumDeterminants.esI m r b)) (fun k => Q k (Formalism.QuantumDeterminants.wI m r (Fin.last m))) =
      Formalism.QuantumDeterminants.Hpk m r (Formalism.QuantumDeterminants.esI m r b) (Formalism.QuantumDeterminants.wI m r (Fin.last m)) := fun b => by
    refine sym _ _ ?_
    rw [cs, cw, bf_symm hH, ← vec_eq, h9, hpk_ws]; simp
  have pss : ∀ a b, bf J (fun k => Q k (Formalism.QuantumDeterminants.esI m r a)) (fun k => Q k (Formalism.QuantumDeterminants.esI m r b)) =
      Formalism.QuantumDeterminants.Hpk m r (Formalism.QuantumDeterminants.esI m r a) (Formalism.QuantumDeterminants.esI m r b) := fun a b => by
    rw [cs, cs, ← entry_eq, h3, hpk_ss]; rfl
  have key : Qᴴ * J * Q = Formalism.QuantumDeterminants.Hpk m r := by
    ext i j
    rw [entry_eq]
    rcases pos_cases i with ⟨a, rfl⟩ | ⟨a, rfl⟩ | rfl | ⟨a, rfl⟩ <;>
      rcases pos_cases j with ⟨b, rfl⟩ | ⟨b, rfl⟩ | rfl | ⟨b, rfl⟩
    · exact pee a b
    · exact sym _ _ (peb a b)
    · exact pew a
    · exact pes a b
    · exact peb b a
    · exact pbb a b
    · exact pbw a
    · exact pbs a b
    · exact sym _ _ (pew b)
    · exact sym _ _ (pbw b)
    · exact pww
    · exact sym _ _ (pws b)
    · exact sym _ _ (pes b a)
    · exact sym _ _ (pbs b a)
    · exact pws a
    · exact pss a b
  have hsq : Formalism.QuantumDeterminants.Hpk m r * Formalism.QuantumDeterminants.Hpk m r = 1 := PI.HwUniqW.Hpk_mul_self
  have hinv : (Formalism.QuantumDeterminants.Hpk m r * Qᴴ * J) * Q = 1 := by
    rw [Matrix.mul_assoc (Formalism.QuantumDeterminants.Hpk m r), Matrix.mul_assoc (Formalism.QuantumDeterminants.Hpk m r), key, hsq]
  refine ⟨Q, Formalism.QuantumDeterminants.Hpk m r * Qᴴ * J, mul_eq_one_comm.1 hinv, hinv, key, ?_, ?_, ?_⟩
  · ext i a
    rw [Matrix.mul_apply]
    simp only [colE, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact frameMat_eI e f Fa y i a
  · ext i a
    rw [Matrix.mul_apply]
    simp only [colW, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact frameMat_bl e f Fa y i a
  · funext i
    simp only [Formalism.QuantumDeterminants.bvec, Matrix.mulVec_single_one]
    exact frameMat_w e f Fa y i
end UpperTheory.Lit.Bur.BesselFrame
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.RealBessel GlobalTheory.BesselMapOne Formalism.L2.Theta GlobalTheory.SmVec
noncomputable section
open Matrix GlobalTheory.RealBessel GlobalTheory.BesselMapOne Formalism.L2.Theta GlobalTheory.SmVec
set_option maxHeartbeats 1000000
theorem solution : ∀ {m r : ℕ} {J : Matrix (Fin (2 * r + m + 1)) (Fin (2 * r + m + 1)) ℂ} (hH : Jᴴ = J) {Fa : Matrix (Fin (2 * r + m + 1)) (Fin m) ℂ} {e f : Matrix (Fin (2 * r + m + 1)) (Fin r) ℂ} {y : Fin (2 * r + m + 1) → ℂ} (h1 : Faᴴ * J * Fa = 1) (h2 : eᴴ * J * e = 0) (h3 : fᴴ * J * f = 0) (h4 : eᴴ * J * f = 1) (h5 : Faᴴ * J * e = 0) (h6 : Faᴴ * J * f = 0) (h7 : (Faᴴ * J) *ᵥ y = 0) (h8 : (eᴴ * J) *ᵥ y = 0) (h9 : (fᴴ * J) *ᵥ y = 0) (h10 : Formalism.QuantumDeterminants.herm J y y = -1), ∃ Q Qi : Matrix (Fin (2 * r + m + 1)) (Fin (2 * r + m + 1)) ℂ, Q * Qi = 1 ∧ Qi * Q = 1 ∧ Qᴴ * J * Q = Formalism.QuantumDeterminants.Hpk m r ∧ Q * colE m r = e ∧ Q * colW m r = Fa ∧ Q *ᵥ Formalism.QuantumDeterminants.bvec (Formalism.QuantumDeterminants.wI m r (Fin.last m)) = y := by
  first | exact @UpperTheory.Lit.Bur.BesselFrame.exists_frame_matrix | exact UpperTheory.Lit.Bur.BesselFrame.exists_frame_matrix | (intros; apply UpperTheory.Lit.Bur.BesselFrame.exists_frame_matrix <;> assumption)
