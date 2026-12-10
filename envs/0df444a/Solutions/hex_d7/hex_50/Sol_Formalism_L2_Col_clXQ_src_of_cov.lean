-- Prove2me | solution 1 for Formalism.L2.Col.clXQ_src_of_cov
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T14:48:06.492022+00:00
-- url     : https://prove2.me/submissions/0aac8fdc-3948-4fc1-b42d-02092bb841b3

import Definitions.hex_41.hex_d3.Def_Formalism_LocalToGlobal_Columns_ChainLawXiQ
import Definitions.hex_59.hex_8e.Def_Formalism_LocalToGlobal_Columns_XiFirstLawAllLevels
import Definitions.hex_97.hex_e2.Def_Formalism_LocalToGlobal_Columns_ChainTwOk
import Definitions.hex_03.hex_67.Def_Formalism_LocalToGlobal_Columns_ChainTwAn
import Definitions.hex_17.hex_67.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerHypAll
import Definitions.hex_7b.hex_67.Def_Formalism_LocalToGlobal_Columns_UnfoldingPhiCompLeftUnipotentSource
import Theorems.hex_ed.hex_8c.Thm_Formalism_L2_Col_unfoldingPhi_comp_leftUnipotent_source
import Theorems.hex_17.hex_1c.Thm_Formalism_L2_Col_BasePi_ne_zero
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_58.hex_b4.Thm_Formalism_L2_Col_clX_unitV_inv
import Theorems.hex_eb.hex_eb.Thm_Formalism_L2_Col_clX_unitV_ne
import Theorems.hex_cc.hex_17.Thm_Formalism_L2_Col_first_sum_scalar_mul
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_9f.hex_ef.Thm_Formalism_L2_Ker_det_first_parabolic_eq_det_block
import Theorems.hex_d2.hex_fd.Thm_Formalism_L2_Ker_intAt_det
import Theorems.hex_32.hex_b7.Thm_Formalism_L2_Ker_intAt_det_inv
import Theorems.hex_7a.hex_a4.Thm_Formalism_L2_Ker_isUnit_reduction_of_integralAt_inv
import Theorems.hex_08.hex_70.Thm_Formalism_L2_Ker_unitV_inv
import Theorems.hex_bc.hex_a9.Thm_Formalism_L2_Th1_A_Plus_map_inv
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Ker
variable {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
  (cst : LocCst X (rowSG Pr sel mu))
variable {Ch sel mu cst}
namespace Formalism.L2.Col
theorem _root_.solution {i : ℕ} {w : rowSG Pr sel mu} (hw : w.1 ∉ Pr.vGs) (hu : ((qOf w.1 : ℕ) : 𝓞 X.E) ∉ w.1.asIdeal ^ 2)
    (hi : i + 2 ≤ R.m) {hal : AutY X R i} {hbe : AutY X R (i + 1)}
    (hψ : ∀ r ∈ Loc.Cbe (Jat (Pr := Pr) cst.sharp i w.1) hal, cst.psi w (Loc.n1Arg r) ≠ 0)
    (hcov : XiCovSrcQ Ch sel mu cst i w hal hbe) : SourceEquivarianceAtPrime Ch sel mu cst i w hal hbe := by
  classical
  intro r hr c hc hx y
  have e := hcov r hr c hc hx (y ∘ₗ (c⁻¹).toLinearMap)
  rw [show (fun x => omPhi Ch sel mu cst i w hal hbe (x ∘ₗ r.toLinearMap)) = fun x => _ * omPhi Ch sel mu cst i w hal hbe x from
    funext (unfoldingPhi_comp_leftUnipotent_source hw hu hi hbe hr), first_sum_scalar_mul] at e
  change _ * E1at Ch sel mu cst i w hal hbe (y ∘ₗ (c⁻¹).toLinearMap) = _ at e
  have e3 : (y ∘ₗ (c⁻¹).toLinearMap) ∘ₗ c.toLinearMap = y := by
    refine LinearMap.ext fun v => ?_
    show y (c.symm (c v)) = y v
    rw [LinearEquiv.symm_apply_apply]
  rw [e3, det_first_parabolic_eq_det_block (Subgroup.mem_inf.1 hr).1.1 hx] at e
  have hd := intAt_det c hc
  have hd' := intAt_det_inv c hc
  have hd0 : ((LinearEquiv.det c : X.Eˣ) : X.E) ≠ 0 := Units.ne_zero _
  have hne := clX_unitV_ne (resChar (mu : Chr X.F X.E X.K) w.1) (isUnit_reduction_of_integralAt_inv hd hd' hd0)
  have hp := hψ r hr
  have hS : rhoS Ch sel mu i w ((LinearEquiv.det c⁻¹ : X.Eˣ) : X.E) =
      LocE.unitV (resChar (mu : Chr X.F X.E X.K) w.1) ((LinearEquiv.det c : X.Eˣ) : X.E) := by
    unfold rhoS
    rw [if_neg hw, map_inv, Units.val_inv_eq_inv_val, clX_unitV_inv _ hd hd' hd0, unitV_inv, inv_inv]
  rw [hS]
  unfold chiInv
  have e4 : E1at Ch sel mu cst i w hal hbe y = (cst.psi w (Loc.n1Arg r))⁻¹ *
      (LocE.unitV (resChar (mu : Chr X.F X.E X.K) w.1) ((LinearEquiv.det c : X.Eˣ) : X.E) *
        lamRow Ch mu cst.sharp i w.1 ((hal⁻¹ * r * hal : AutY X R i)).toLinearMap *
          E1at Ch sel mu cst i w hal hbe (y ∘ₗ (c⁻¹).toLinearMap)) := by
    rw [e]
    field_simp
  rw [e4]
  ring
end Formalism.L2.Col
