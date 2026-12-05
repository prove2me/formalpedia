-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.head_letter_identity
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:52:00.420256+00:00
-- url     : https://prove2.me/submissions/bd0eea01-e50a-4a17-84c9-20dac1f02e2e

import Definitions.hex_bb.hex_0e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeadLetterOfMinusPos
import Definitions.hex_68.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHLMinusPosOfParts
import Definitions.hex_be.hex_48.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHLFinal
import Theorems.hex_82.hex_e7.Thm_Formalism_FourierDecayAlt_P_CutHL_hM_inLie
import Theorems.hex_d2.hex_3c.Thm_Formalism_FourierDecayAlt_P_CutHL_headLetter_of_rest
import Theorems.hex_0b.hex_13.Thm_Formalism_FourierDecayAlt_P_CutHL_hpart1_EE
import Theorems.hex_68.hex_4c.Thm_Formalism_FourierDecayAlt_P_CutHL_hpart1_SS
import Theorems.hex_59.hex_f9.Thm_Formalism_FourierDecayAlt_P_CutHL_hpart2_EE
import Theorems.hex_b5.hex_a4.Thm_Formalism_FourierDecayAlt_P_CutHL_hpart2_SS
import Theorems.hex_31.hex_1d.Thm_Formalism_FourierDecayAlt_P_CutHL_starTorus_id
import Theorems.hex_c2.hex_68.Thm_Formalism_FourierDecayAlt_P_CutHL_torus_id
import Theorems.hex_f8.hex_6b.Thm_Formalism_FourierDecayAlt_P_CutHL_x0_mul_torus_element
import Theorems.hex_99.hex_25.Thm_Formalism_FourierDecayAlt_P_CutHL_zfull_sub
import Theorems.hex_c6.hex_32.Thm_Formalism_FourierDecayAlt_P_HeadLetterLemmas_nL_glev0
import Theorems.hex_a2.hex_8a.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_adjoint_corner_scaled_single_comm
import Theorems.hex_4b.hex_60.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_hM_blk
import Theorems.hex_f9.hex_90.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_hM_lie
import Theorems.hex_f9.hex_02.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_hpart1_single
import Theorems.hex_ce.hex_0d.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_hpart1_single_es
import Theorems.hex_0d.hex_3c.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_hpart2_single
import Theorems.hex_72.hex_ff.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_hpart2_single_es
import Theorems.hex_e7.hex_26.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_level_point_eq_block_three
import Theorems.hex_c1.hex_24.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_nL_eq
import Theorems.hex_15.hex_27.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_nN_smul_real
import Theorems.hex_5a.hex_08.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_plusPosOfParts
import Theorems.hex_f6.hex_26.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_psi_nL_hasDeriv
import Theorems.hex_c1.hex_b8.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_single_eI_blk
import Theorems.hex_e2.hex_c8.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_single_esI_blk
import Theorems.hex_02.hex_a1.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_smul_block_three
import Theorems.hex_69.hex_9e.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_weyl_corner_scaled_single_comm
import Theorems.hex_07.hex_d2.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_x0_GV
import Theorems.hex_a8.hex_ac.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_zfull_conjTranspose_inv
import Theorems.hex_fc.hex_cf.Thm_Formalism_FourierDecayAlt_P_Qx2_hasDeriv_ext
import Theorems.hex_87.hex_2e.Thm_Formalism_FourierDecayAlt_P_Qx3_glev_mul
import Theorems.hex_2c.hex_91.Thm_Formalism_FourierDecayAlt_P_SingleEntryHermitianProducts_glev0
import Theorems.hex_1c.hex_ef.Thm_Formalism_FourierDecayAlt_P_Ux3_block3_apply
import Theorems.hex_f9.hex_8f.Thm_Formalism_FourierDecayAlt_P_Ux3_block3_mul
import Theorems.hex_ce.hex_a2.Thm_Formalism_FourierDecayAlt_P_Ux4_block3_add
import Theorems.hex_c2.hex_c9.Thm_Formalism_FourierDecayAlt_P_Ux4_ext_eB
import Theorems.hex_f5.hex_05.Thm_Formalism_FourierDecayAlt_P_minus_positive_of_parts
import Theorems.hex_a6.hex_45.Thm_Formalism_FourierDecayAlt_P_minus_zero_of_parts
import Theorems.hex_d2.hex_ec.Thm_Formalism_FourierDecayAlt_P_plus_zero_of_parts
import Theorems.hex_26.hex_ab.Thm_P2M_Formalism_FourierDecayAlt_P_LevelPointCoordinates_castM_add__8ea151141307
import Theorems.hex_64.hex_8c.Thm_P2M_Formalism_FourierDecayAlt_P_LevelPointCoordinates_castM_mul__a8f5f4dd86bd
import Theorems.hex_63.hex_d6.Thm_P2M_Formalism_FourierDecayAlt_P_LevelPointCoordinates_castM_smul__6fc5c99835dc
import Theorems.hex_cf.hex_f3.Thm_P2M_Formalism_FourierDecayAlt_P_LevelPointCoordinates_castM_sub__0694ec1d5f22
import Theorems.hex_70.hex_b3.Thm_P2M_Formalism_FourierDecayAlt_P_LevelPointCoordinates_castM_sum__e246d54ce665
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open Matrix Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutHL
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P.LevelPointCoordinates
section torus
variable {k r j : ℕ}
theorem x0_sub_tau_formula (hj : j + 1 ≤ r) {Z : Matrix (Fin j) (Fin j) ℂ} (hZ : Z.det ≠ 0) {τ τ' : ℂ} (hτ : τ ≠ 0)
    (hτ' : τ' ≠ 0) (γ : B.Mat k (r - (j + 1))) :
    x0 k r j hj Z τ' γ = x0 k r j hj Z τ γ + (τ' - τ) • M1 k r j hj +
      ((star τ')⁻¹ - (star τ)⁻¹) • M2 k r j hj := by
  rw [level_point_eq_block_three, level_point_eq_block_three, zfull_conjTranspose_inv hZ hτ', zfull_conjTranspose_inv hZ hτ,
    zfull_sub _ (star τ')⁻¹ (star τ)⁻¹, zfull_sub Z τ' τ]
  unfold M1 M2
  rw [← castM_smul', ← castM_smul', ← castM_add', ← castM_add', smul_block_three, smul_block_three, Ux4.block3_add, Ux4.block3_add]
  congr 1
  congr 1 <;> simp only [smul_zero, add_zero, zero_add, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
    Matrix.mul_smul]
end torus
end Formalism.FourierDecayAlt.P.CutHL
end
end
section
open Matrix Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutHL
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P.LevelPointCoordinates
section deriv
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r j : ℕ}
theorem hasFDerivAt_x0_in_tau (hj : j + 1 ≤ r) {Z : Matrix (Fin j) (Fin j) ℂ} (hZ : Z.det ≠ 0) {τ : ℂ} (hτ : τ ≠ 0)
    (γ : B.Mat k (r - (j + 1))) (s : ℂ) :
    ∃ L : ℂ →L[ℝ] B.Mat k r, HasFDerivAt (fun τ' : ℂ => x0 k r j hj Z τ' γ) L τ ∧
      L (s * τ) = x0 k r j hj Z τ γ * hM k r j hj (Fin.last j) (Fin.last j) s := by
  have hc : HasFDerivAt (⇑Complex.conjCLE) (Complex.conjCLE : ℂ →L[ℝ] ℂ) τ := Complex.conjCLE.hasFDerivAt
  have hτc : Complex.conjCLE τ ≠ 0 := by simpa using hτ
  have hi0 : HasFDerivAt (fun y : ℂ => y⁻¹)
      (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (-((Complex.conjCLE τ) ^ 2)⁻¹)) (Complex.conjCLE τ) :=
    hasFDerivAt_inv hτc
  have hi := (hi0.restrictScalars ℝ).comp τ hc
  have h1 := ((hasFDerivAt_id (𝕜 := ℝ) τ).sub_const τ).smul_const (M1 k r j hj)
  have h2 := (hi.sub_const ((star τ)⁻¹)).smul_const (M2 k r j hj)
  have h3 := (h1.add h2).const_add (x0 k r j hj Z τ γ)
  refine ⟨_, h3.congr_of_eventuallyEq ?_, ?_⟩
  · filter_upwards [isOpen_ne.mem_nhds hτ] with τ' hτ'
    rw [x0_sub_tau_formula hj hZ hτ hτ' γ]
    simp [Complex.conjCLE_apply, Complex.star_def, add_assoc]
  · rw [x0_mul_torus_element hj hZ hτ γ s]
    change (s * τ) • M1 k r j hj + ((starRingEnd ℂ (s * τ)) * (-((starRingEnd ℂ τ) ^ 2)⁻¹)) • M2 k r j hj = _
    rw [sub_eq_add_neg, ← neg_smul]
    congr 2
    rw [map_mul]
    simp only [Complex.star_def]
    have : (starRingEnd ℂ) τ ≠ 0 := by simpa using hτ
    field_simp
end deriv
end Formalism.FourierDecayAlt.P.CutHL
end
end
section
open Matrix Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutHL
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P.LevelPointCoordinates
section deriv
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r j : ℕ}
theorem rdV_torus (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (hj : j + 1 ≤ r) (Dm : Set (Q.Mx k r))
    (Ψ : Q.Mx k r → E) (Z : Matrix (Fin j) (Fin j) ℂ) (τ : ℂ) (γ : B.Mat k (r - (j + 1)))
    (hS : Q.SmoothLev k r 0 Dm Ψ) (hZ : Z.det ≠ 0) (hτ : τ ≠ 0) (hγ : γ ∈ B.GV k (r - (j + 1)))
    (hx : x0 k r j hj Z τ γ ∈ Dm) (s : ℂ) :
    RdV (hM k r j hj (Fin.last j) (Fin.last j) s) Ψ (x0 k r j hj Z τ γ) =
      fderiv ℝ (fun τ' => Ψ (x0 k r j hj Z τ' γ)) τ (s * τ) := by
  have hxG : x0 k r j hj Z τ γ ∈ Q.Glev k r 0 := SingleEntryHermitianProducts.glev0 (x0_GV hj hZ hτ hγ)
  obtain ⟨U, F, hU, hxU, hF, hFU⟩ := hS _ ⟨hxG, hx⟩
  have hd : DifferentiableAt ℝ F (x0 k r j hj Z τ γ) :=
    (hF.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hxU)
  have hrd := (Formalism.FourierDecayAlt.P.Qx2.hasDeriv_ext hU hxU hxG (hM_inLie hj s) hd hFU).deriv
  obtain ⟨L, hL, hLv⟩ := hasFDerivAt_x0_in_tau hj hZ hτ γ s
  have hcomp : HasFDerivAt (fun τ' => F (x0 k r j hj Z τ' γ)) ((fderiv ℝ F (x0 k r j hj Z τ γ)).comp L) τ :=
    hd.hasFDerivAt.comp τ hL
  have hev : (fun τ' => Ψ (x0 k r j hj Z τ' γ)) =ᶠ[𝓝 τ] fun τ' => F (x0 k r j hj Z τ' γ) := by
    have hmem : ∀ᶠ τ' in 𝓝 τ, x0 k r j hj Z τ' γ ∈ U := hL.continuousAt.preimage_mem_nhds (hU.mem_nhds hxU)
    filter_upwards [hmem, isOpen_ne.mem_nhds hτ] with τ' h1 h2
    exact hFU _ h1 (SingleEntryHermitianProducts.glev0 (x0_GV hj hZ h2 hγ))
  unfold RdV
  rw [hrd, (hcomp.congr_of_eventuallyEq hev).fderiv, ContinuousLinearMap.comp_apply, hLv]
end deriv
end Formalism.FourierDecayAlt.P.CutHL
end
end
section
open Matrix Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutHL
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P.LevelPointCoordinates
section final
variable {k r j : ℕ}
theorem star_torus_x0 : ConjugateTorusDirectionAtBasePoint := by
  intro E _ _ k r j hj Dm Ψ Z τ γ hD hS hZ hτ hγ hx
  show EabH (Hpk k r) _ _ Ψ _ = _
  unfold EabH
  rw [hpart1_SS hj, hpart2_SS hj, rdV_torus E hj Dm Ψ Z τ γ hS hZ hτ hγ hx,
    rdV_torus E hj Dm Ψ Z τ γ hS hZ hτ hγ hx]
  unfold PBP.dzb
  exact starTorus_id _ τ
end final
end Formalism.FourierDecayAlt.P.CutHL
end
end
section
open Matrix Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutHL
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P.LevelPointCoordinates
section final
variable {k r j : ℕ}
theorem torus_action_x0 : TorusDirectionAtBasePoint := by
  intro E _ _ k r j hj Dm Ψ Z τ γ hD hS hZ hτ hγ hx
  show EabH (Hpk k r) _ _ Ψ _ = _
  unfold EabH
  rw [hpart1_EE hj, hpart2_EE hj, rdV_torus E hj Dm Ψ Z τ γ hS hZ hτ hγ hx,
    rdV_torus E hj Dm Ψ Z τ γ hS hZ hτ hγ hx]
  unfold PBP.dz
  exact torus_id _ τ
end final
end Formalism.FourierDecayAlt.P.CutHL
end
end
section
open Matrix
open scoped ComplexConjugate
noncomputable section
namespace Formalism.FourierDecayAlt.P.LevelPointCoordinates
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
section conjug
variable {k r j : ℕ}
theorem nN_blk (hj : j + 1 ≤ r) (a : Fin j → ℂ) :
    nN k r j hj a = D.castM (by omega : j + 1 + (r - (j + 1)) = r)
      (U.blk3 (-∑ b : Fin j, conj (a b) • Matrix.single b.castSucc (Fin.last j) 1) 0 0 0 0 0 0 0
        (∑ b : Fin j, a b • Matrix.single (Fin.last j).rev b.castSucc.rev 1)) := by
  unfold nN
  have e1 : ∀ b : Fin j, Matrix.single (esI k r ⟨j, by omega⟩) (esI k r ⟨b, by omega⟩) (1 : ℂ) =
      Matrix.single (esI k r ⟨(Fin.last j).val, by simp; omega⟩) (esI k r ⟨(b.castSucc : Fin (j + 1)).val, by simp; omega⟩) 1 :=
    fun b => rfl
  have e2 : ∀ b : Fin j, Matrix.single (eI k r ⟨b, by omega⟩) (eI k r ⟨j, by omega⟩) (1 : ℂ) =
      Matrix.single (eI k r ⟨(b.castSucc : Fin (j + 1)).val, by simp; omega⟩) (eI k r ⟨(Fin.last j).val, by simp; omega⟩) 1 :=
    fun b => rfl
  simp_rw [e1, e2, single_eI_blk hj, single_esI_blk hj, ← castM_smul', ← castM_sub', ← castM_sum']
  congr 1
  refine Ux4.ext_eB fun p q => ?_
  rw [Ux3.block3_apply, Matrix.sum_apply]
  simp_rw [Matrix.sub_apply, Matrix.smul_apply, Ux3.block3_apply]
  rcases p with ((c | c) | c) <;> rcases q with ((d | d) | d) <;>
    simp [Matrix.sum_apply, Matrix.single_apply]
end conjug
end Formalism.FourierDecayAlt.P.LevelPointCoordinates
end
end
section
open Matrix
open scoped ComplexConjugate
noncomputable section
namespace Formalism.FourierDecayAlt.P.LevelPointCoordinates
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
section conjfinal
variable {k r j : ℕ}
theorem level_point_conj_unipotent (hj : j + 1 ≤ r) {Z : Matrix (Fin j) (Fin j) ℂ} (hZ : Z.det ≠ 0) {τ : ℂ} (hτ : τ ≠ 0)
    (γ : B.Mat k (r - (j + 1))) (b : Fin j) (s : ℂ) :
    x0 k r j hj Z τ γ * hM k r j hj (Fin.last j) b.castSucc s =
      nN k r j hj (fun c => s * τ * Z⁻¹ b c) * x0 k r j hj Z τ γ := by
  rw [level_point_eq_block_three, hM_blk, nN_blk, ← castM_mul', ← castM_mul']
  congr 1
  rw [Ux3.block3_mul, Ux3.block3_mul]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  rw [adjoint_corner_scaled_single_comm Z hZ τ s hτ b, weyl_corner_scaled_single_comm Z hZ τ s b]
end conjfinal
end Formalism.FourierDecayAlt.P.LevelPointCoordinates
end
end
section
open Matrix Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace Formalism.FourierDecayAlt.P.LevelPointCoordinates
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
section deriv
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r j : ℕ}
theorem rdV_hM (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (hj : j + 1 ≤ r)
    (z : Fin (2 * r + k + 1) → ℂ) (Dm : Set (Q.Mx k r)) (Ψ : Q.Mx k r → E) (Z : Matrix (Fin j) (Fin j) ℂ) (τ : ℂ)
    (γ : B.Mat k (r - (j + 1))) (hj1 : 1 ≤ j) (hz : inWb k r z) (hS : Q.SmoothLev k r 0 Dm Ψ) (hZ : Z.det ≠ 0)
    (hτ : τ ≠ 0) (hγ : γ ∈ B.GV k (r - (j + 1))) (hx : x0 k r j hj Z τ γ ∈ Dm)
    (hEq : ∀ a : Fin j → ℂ,
      Ψ (nL k r j hj a * x0 k r j hj Z τ γ) = psi k r z cStd (nL k r j hj a) • Ψ (x0 k r j hj Z τ γ))
    (b : Fin j) (s : ℂ) :
    RdV (hM k r j hj (Fin.last j) b.castSucc s) Ψ (x0 k r j hj Z τ γ) =
      (s * τ * Z⁻¹ b ⟨j - 1, by omega⟩ - conj (s * τ * Z⁻¹ b ⟨j - 1, by omega⟩)) • Ψ (x0 k r j hj Z τ γ) := by
  set x₁ := x0 k r j hj Z τ γ with hx₁
  have hxG : x₁ ∈ Q.Glev k r 0 := SingleEntryHermitianProducts.glev0 (x0_GV hj hZ hτ hγ)
  obtain ⟨U, F, hU, hxU, hF, hFU⟩ := hS x₁ ⟨hxG, hx⟩
  have hd : DifferentiableAt ℝ F x₁ := (hF.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hxU)
  set a : Fin j → ℂ := fun c => s * τ * Z⁻¹ b c with ha
  have hrd : RdV (hM k r j hj (Fin.last j) b.castSucc s) Ψ x₁ =
      fderiv ℝ F x₁ (x₁ * hM k r j hj (Fin.last j) b.castSucc s) :=
    (Formalism.FourierDecayAlt.P.Qx2.hasDeriv_ext hU hxU hxG ⟨hM_lie hj _ _ s, fun a ha => absurd ha (Nat.not_lt_zero _)⟩ hd
      hFU).deriv
  rw [hrd, hx₁, level_point_conj_unipotent hj hZ hτ γ b s, ← hx₁]
  have hc : HasDerivAt (fun t : ℝ => x₁ + (t : ℂ) • (nN k r j hj a * x₁)) (nN k r j hj a * x₁) 0 := by
    have h0 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := by simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp
    have := (h0.smul_const (nN k r j hj a * x₁)).const_add x₁
    rw [one_smul] at this
    exact this
  have hcF := hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hc (by simp)
  have hcurve : ∀ t : ℝ, x₁ + (t : ℂ) • (nN k r j hj a * x₁) = nL k r j hj (fun c => (t : ℂ) * a c) * x₁ := by
    intro t
    rw [nL_eq, nN_smul_real, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]
  have hev : (F ∘ fun t : ℝ => x₁ + (t : ℂ) • (nN k r j hj a * x₁)) =ᶠ[𝓝 0]
      fun t : ℝ => psi k r z cStd (nL k r j hj (fun c => (t : ℂ) * a c)) • Ψ x₁ := by
    have hUn : U ∈ 𝓝 (x₁ + ((0 : ℝ) : ℂ) • (nN k r j hj a * x₁)) := by
      rw [Complex.ofReal_zero, zero_smul, add_zero]; exact hU.mem_nhds hxU
    have hmem : ∀ᶠ t : ℝ in 𝓝 0, x₁ + (t : ℂ) • (nN k r j hj a * x₁) ∈ U :=
      hc.continuousAt.preimage_mem_nhds hUn
    filter_upwards [hmem] with t ht
    have hG : x₁ + (t : ℂ) • (nN k r j hj a * x₁) ∈ Q.Glev k r 0 := by
      rw [hcurve t]; exact Formalism.FourierDecayAlt.P.Qx3.glev_mul (HeadLetterLemmas.nL_glev0 hj _) hxG
    simp only [Function.comp]
    rw [← hFU _ ht hG, hcurve t, hEq]
  have h2 := (psi_nL_hasDeriv hj hj1 z hz a).smul_const (Ψ x₁)
  exact (hcF.congr_of_eventuallyEq hev.symm).unique h2
end deriv
end Formalism.FourierDecayAlt.P.LevelPointCoordinates
end
end
section
open Matrix Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace Formalism.FourierDecayAlt.P.LevelPointCoordinates
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
section deriv
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r j : ℕ}
theorem left_rule_level_point : CutHL.LeftActionRuleAtBasePoint := by
  intro E _ _ k r j hj z Dm Ψ Z τ γ hj1 hz hD hS hZ hτ hγ hx hEq b
  show EabH (Hpk k r) _ _ Ψ _ = _
  unfold EabH
  rw [hpart1_single hj b, hpart2_single hj b, rdV_hM E hj z Dm Ψ Z τ γ hj1 hz hS hZ hτ hγ hx hEq b,
    rdV_hM E hj z Dm Ψ Z τ γ hj1 hz hS hZ hτ hγ hx hEq b, smul_smul, ← add_smul]
  congr 1
  set w := τ * Z⁻¹ b ⟨j - 1, by omega⟩
  have e1 : (1 / 2 : ℂ) * τ * Z⁻¹ b ⟨j - 1, by omega⟩ = w / 2 := by simp only [w]; ring
  have e2 : 1 / (2 * Complex.I) * τ * Z⁻¹ b ⟨j - 1, by omega⟩ = -(Complex.I * w) / 2 := by
    simp only [w]; field_simp; ring_nf; rw [Complex.I_sq]; ring
  rw [e1, e2]
  simp only [map_div₀, map_neg, map_mul, Complex.conj_I, map_ofNat]
  ring_nf
  rw [Complex.I_sq]
  ring
end deriv
end Formalism.FourierDecayAlt.P.LevelPointCoordinates
end
end
section
open Matrix
open scoped ComplexConjugate
noncomputable section
namespace Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P.LevelPointCoordinates
theorem star_rule_x0 : CutHL.ConjugateActionRuleAtBasePoint := by
  intro E _ _ k r j hj z Dm Ψ Z τ γ hj1 hz hD hS hZ hτ hγ hx hEq b
  show EabH (Hpk k r) _ _ Ψ _ = _
  unfold EabH
  rw [hpart1_single_es hj b, hpart2_single_es hj b, rdV_hM E hj z Dm Ψ Z τ γ hj1 hz hS hZ hτ hγ hx hEq b,
    rdV_hM E hj z Dm Ψ Z τ γ hj1 hz hS hZ hτ hγ hx hEq b, smul_smul, ← add_smul, ← map_mul]
  congr 1
  set w := τ * Z⁻¹ b ⟨j - 1, by omega⟩
  have e1 : (-1 / 2 : ℂ) * τ * Z⁻¹ b ⟨j - 1, by omega⟩ = -w / 2 := by simp only [w]; ring
  have e2 : 1 / (2 * Complex.I) * τ * Z⁻¹ b ⟨j - 1, by omega⟩ = -(Complex.I * w) / 2 := by
    simp only [w]; field_simp; ring_nf; rw [Complex.I_sq]; ring
  rw [e1, e2]
  simp only [map_div₀, map_neg, map_mul, Complex.conj_I, map_ofNat]
  ring_nf
  rw [Complex.I_sq]
  ring
end Formalism.FourierDecayAlt.P
end
end
section
namespace Formalism.FourierDecayAlt.P.CutHL
theorem headLetter_of_minusPos (hMP : MinusPosOfParts) : LevelPointCoordinates.HeadLetter :=
  headLetter_of_rest Formalism.FourierDecayAlt.P.LevelPointCoordinates.left_rule_level_point torus_action_x0 Formalism.FourierDecayAlt.P.star_rule_x0 star_torus_x0
    Formalism.FourierDecayAlt.P.LevelPointCoordinates.plusPosOfParts Formalism.FourierDecayAlt.P.plus_zero_of_parts hMP Formalism.FourierDecayAlt.P.minus_zero_of_parts
end Formalism.FourierDecayAlt.P.CutHL
end
section
namespace Formalism.FourierDecayAlt.P.CutHL
theorem head_letter_of_minus_positive : LevelPointCoordinates.HeadLetter :=
  headLetter_of_minusPos Formalism.FourierDecayAlt.P.minus_positive_of_parts
end Formalism.FourierDecayAlt.P.CutHL
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
theorem solution : Formalism.FourierDecayAlt.P.LevelPointCoordinates.HeadLetter := by
  exact Formalism.FourierDecayAlt.P.CutHL.head_letter_of_minus_positive
