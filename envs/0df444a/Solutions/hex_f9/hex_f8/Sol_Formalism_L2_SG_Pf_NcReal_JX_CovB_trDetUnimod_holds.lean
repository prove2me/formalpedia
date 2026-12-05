-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcReal.JX.CovB.trDetUnimod_holds
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:31:57.923879+00:00
-- url     : https://prove2.me/submissions/1dcb562b-06df-4b30-bf89-e5ea4fefe41f

import Mathlib
import Definitions.hex_74.hex_9f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_CovolBRb
import Definitions.hex_2f.hex_09.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_TrDetPfH
import Definitions.hex_56.hex_25.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_RowBlockCovolOf
import Definitions.hex_33.hex_8c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_ReImESymmAdd
import Definitions.hex_4e.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_CovolBRc
import Theorems.hex_87.hex_3e.Thm_Formalism_L2_SG_NGCut_LeadingMinorIntegrality_dI_ne_bot
import Theorems.hex_4a.hex_55.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_CovolumeSpans_Lb_le_aaLbS
import Theorems.hex_e0.hex_1e.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_CovolumeSpans_fg_aaLbS
import Theorems.hex_08.hex_29.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_TrD_Lb_le_Ldual
import Theorems.hex_77.hex_b9.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_TrD_aaD_inv
import Theorems.hex_46.hex_53.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_TrD_absNorm_mem_smul
import Theorems.hex_89.hex_48.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_TrD_basis_expand
import Theorems.hex_fa.hex_ae.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_TrD_dDual_eq
import Theorems.hex_cb.hex_c4.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_TrD_detHOne_holds
import Theorems.hex_d1.hex_fd.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_TrD_det_gr_change
import Theorems.hex_1a.hex_16.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_TrD_fg_Lb
import Theorems.hex_b9.hex_03.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_TrD_fg_of_smul_le
import Theorems.hex_27.hex_8f.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_TrD_fin_Z
import Theorems.hex_38.hex_dc.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_TrD_finrank_eq_of_sandwich
import Theorems.hex_1d.hex_3f.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_TrD_idx_M
import Theorems.hex_be.hex_ef.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_TrD_idx_dual
import Theorems.hex_91.hex_a7.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_TrD_smul_aaLbS
import Theorems.hex_54.hex_71.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_TrD_trB_sum_left
import Theorems.hex_bc.hex_e8.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_absNorm_ddS_ideal
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open NumberField Formalism.BasicNotions
open scoped nonZeroDivisors
namespace Formalism.L2.SG.Pf.NcReal.JX.CovB.TrD
open Formalism.L2.SG.HidaSetting Formalism.MainNotions.S Formalism.L2.SG.Pf.NcReal.JX Formalism.L2.SG.Pf.NcReal.JX.CovB.CovolumeSpans
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (X : HidaSetting D)
open Formalism.L2.SG.Pf.NcReal.JX.CovB.IdxK
theorem trDetUnimod_of (hH : DetHOne) : TrDetUnimod := by
  intro D X b N m hN
  classical
  have hMfg : (aaLbS X b).FG := fg_aaLbS X b
  have hLfg : X.Lb.FG := fg_Lb X

  set I := Formalism.L2.SG.NGCut.LeadingMinorIntegrality.dI D ^ (D.R.rS - (b : ℕ))
  have hIb : I ≠ ⊥ := Formalism.L2.SG.NGCut.LeadingMinorIntegrality.dI_ne_bot _
  have haM : Ideal.span {((Ideal.absNorm I : ℕ) : 𝓞 D.host.E)} • aaLbS X b ≤ X.Lb :=
    (absNorm_mem_smul _ _).trans (smul_aaLbS X b).le
  have ha0 : Ideal.absNorm I ≠ 0 := Ideal.absNorm_eq_zero_iff.not.2 hIb
  have h𝔇 : differentIdeal ℤ (𝓞 D.host.E) ≠ ⊥ := differentIdeal_ne_bot
  have haD : Ideal.span {((Ideal.absNorm (differentIdeal ℤ (𝓞 D.host.E)) : ℕ) : 𝓞 D.host.E)} • Ldual X ≤ X.Lb :=
    (absNorm_mem_smul _ _).trans (dDual_eq X).le
  have ha0' : Ideal.absNorm (differentIdeal ℤ (𝓞 D.host.E)) ≠ 0 := Ideal.absNorm_eq_zero_iff.not.2 h𝔇
  have hLdfg : (Ldual X).FG := fg_of_smul_le _ (by exact_mod_cast ha0') haD hLfg

  have hMfin : Module.Finite ℤ ((aaLbS X b).restrictScalars ℤ) := Module.Finite.of_basis m
  have hrM : Module.finrank ℤ ((aaLbS X b).restrictScalars ℤ) = N := by rw [Module.finrank_eq_card_basis m, Fintype.card_fin]
  have hrL : Module.finrank ℤ (X.Lb.restrictScalars ℤ) = N := by
    rw [finrank_eq_of_sandwich X.Lb (aaLbS X b) hLfg hMfg (Lb_le_aaLbS X b) _ ha0 haM, hrM]
  have hrLd : Module.finrank ℤ ((Ldual X).restrictScalars ℤ) = N := by
    rw [← finrank_eq_of_sandwich X.Lb (Ldual X) hLfg hLdfg (Lb_le_Ldual X) _ ha0' haD, hrL]
  have := fin_Z X.Lb hLfg
  have := fin_Z (Ldual X) hLdfg
  have : Module.Free ℤ (X.Lb.restrictScalars ℤ) := Module.free_of_finite_type_torsion_free'
  have : Module.Free ℤ ((Ldual X).restrictScalars ℤ) := Module.free_of_finite_type_torsion_free'
  let ℓ : Module.Basis (Fin N) ℤ (X.Lb.restrictScalars ℤ) := Module.finBasisOfFinrankEq ℤ _ hrL
  let ℓs : Module.Basis (Fin N) ℤ ((Ldual X).restrictScalars ℤ) := Module.finBasisOfFinrankEq ℤ _ hrLd

  have hLM : X.Lb.toAddSubgroup ≤ (aaLbS X b).toAddSubgroup := Lb_le_aaLbS X b
  have e1 := AddSubgroup.relIndex_eq_natAbs_det X.Lb.toAddSubgroup (aaLbS X b).toAddSubgroup hLM ℓ m
  rw [idx_M X b] at e1
  let vA : Fin N → (aaLbS X b).restrictScalars ℤ := fun i => ⟨ℓ i, hLM (SetLike.coe_mem _)⟩
  let A := m.toMatrix vA
  have e1' : (m.det vA).natAbs = (((discr D.host.F).natAbs ^ 2) ^ (D.R.rS - (b : ℕ))) ^ (D.R.k + 1) := e1.symm
  rw [Module.Basis.det_apply] at e1'
  have hA : ∀ j, ((ℓ j : X.Lb.restrictScalars ℤ) : (VS D).V) = ∑ i, A i j • ((m i : (aaLbS X b).restrictScalars ℤ) : (VS D).V) :=
    fun j => basis_expand m vA j
  have hGA := det_gr_change (fun i => ((m i : (aaLbS X b).restrictScalars ℤ) : (VS D).V))
    (fun j => ((ℓ j : X.Lb.restrictScalars ℤ) : (VS D).V)) A hA

  have hLLd : X.Lb.toAddSubgroup ≤ (Ldual X).toAddSubgroup := Lb_le_Ldual X
  have e2 := AddSubgroup.relIndex_eq_natAbs_det X.Lb.toAddSubgroup (Ldual X).toAddSubgroup hLLd ℓ ℓs
  rw [idx_dual X] at e2
  let vC : Fin N → (Ldual X).restrictScalars ℤ := fun i => ⟨ℓ i, hLLd (SetLike.coe_mem _)⟩
  let C := ℓs.toMatrix vC
  have e2' : (ℓs.det vC).natAbs = (discr D.host.E).natAbs ^ (D.R.k + 1) := e2.symm
  rw [Module.Basis.det_apply] at e2'
  have hC : ∀ j, ((ℓ j : X.Lb.restrictScalars ℤ) : (VS D).V) = ∑ k, C k j • ((ℓs k : (Ldual X).restrictScalars ℤ) : (VS D).V) :=
    fun j => basis_expand ℓs vC j
  let H := Matrix.of fun k j => Algebra.trace ℚ D.host.E ((VS D).hT (ℓs k : (VS D).V) (ℓ j : (VS D).V))
  have hGC : Gr (fun j => ((ℓ j : X.Lb.restrictScalars ℤ) : (VS D).V)) = (C.map (Int.cast : ℤ → ℚ)).transpose * H := by
    ext i j
    simp only [Gr, H, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply]
    rw [hC i, trB_sum_left]
  have hdetC : (C.map (Int.cast : ℤ → ℚ)).det = ((C.det : ℤ) : ℚ) := by
    have := (RingHom.map_det (Int.castRingHom ℚ) C).symm
    simpa using this
  have hHdet := hH X ℓ ℓs

  have hGm : (Gr (fun i => ((m i : (aaLbS X b).restrictScalars ℤ) : (VS D).V))) =
      Matrix.of fun i j => Algebra.trace ℚ D.host.E ((VS D).hT (m i : (VS D).V) (m j : (VS D).V)) := rfl
  rw [← hGm]
  have hAz : ((A.det : ℤ) : ℚ) ^ 2 = (((((discr D.host.F).natAbs ^ 2) ^ (D.R.rS - (b : ℕ))) ^ (D.R.k + 1) : ℕ) : ℚ) ^ 2 := by
    rw [← e1', Nat.cast_natAbs, Int.cast_abs, sq_abs]
  have hLdet : |(Gr (fun j => ((ℓ j : X.Lb.restrictScalars ℤ) : (VS D).V))).det| =
      (((discr D.host.E).natAbs ^ (D.R.k + 1) : ℕ) : ℚ) := by
    rw [hGC, Matrix.det_mul, Matrix.det_transpose, hdetC, abs_mul, hHdet, mul_one, ← e2', Nat.cast_natAbs, Int.cast_abs]
  have hA0 : ((A.det : ℤ) : ℚ) ≠ 0 := by
    intro h0
    have : (((((discr D.host.F).natAbs ^ 2) ^ (D.R.rS - (b : ℕ))) ^ (D.R.k + 1) : ℕ) : ℚ) = 0 := by
      have := hAz; rw [h0] at this; exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this.symm
    have hne : (discr D.host.F).natAbs ≠ 0 := Int.natAbs_ne_zero.2 (NumberField.discr_ne_zero _)
    exact_mod_cast (pow_ne_zero _ (pow_ne_zero _ (pow_ne_zero _ hne))) (by exact_mod_cast this)
  have key : |(Gr (fun i => ((m i : (aaLbS X b).restrictScalars ℤ) : (VS D).V))).det| =
      (((discr D.host.E).natAbs ^ (D.R.k + 1) : ℕ) : ℚ) /
        (((((discr D.host.F).natAbs ^ 2) ^ (D.R.rS - (b : ℕ))) ^ (D.R.k + 1) : ℕ) : ℚ) ^ 2 := by
    have hP : (((((discr D.host.F).natAbs ^ 2) ^ (D.R.rS - (b : ℕ))) ^ (D.R.k + 1) : ℕ) : ℚ) ≠ 0 := by
      have hne : (discr D.host.F).natAbs ≠ 0 := Int.natAbs_ne_zero.2 (NumberField.discr_ne_zero _)
      exact_mod_cast pow_ne_zero _ (pow_ne_zero _ (pow_ne_zero _ hne))
    rw [← hLdet, hGA, abs_mul, abs_pow, sq_abs, hAz]
    field_simp
  rw [key]

  have hN2 : (FractionalIdeal.absNorm (aaD D b) : ℚ) =
      ((((discr D.host.F).natAbs ^ 2) ^ (D.R.rS - (b : ℕ)) : ℕ) : ℚ)⁻¹ := by
    rw [aaD_inv b, map_inv₀, FractionalIdeal.coeIdeal_absNorm, map_pow, Formalism.L2.SG.NGCut.LeadingMinorIntegrality.dI,
      Formalism.L2.SG.Pf.NcReal.JX.CovB.absNorm_ddS_ideal]
  rw [hN2]
  have hF : ((discr D.host.F : ℤ) : ℚ) ≠ 0 := by exact_mod_cast NumberField.discr_ne_zero _
  have hF' : |((discr D.host.F : ℤ) : ℚ)| ≠ 0 := abs_ne_zero.2 hF
  push_cast [Nat.cast_natAbs, Int.cast_abs]
  rw [inv_pow]
  field_simp
  ring
end Formalism.L2.SG.Pf.NcReal.JX.CovB.TrD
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcReal Formalism.L2.SG.Pf.NcReal.JX Formalism.L2.SG.Pf.NcReal.JX.CovB
theorem solution : TrDetUnimod := by
  exact TrD.trDetUnimod_of TrD.detHOne_holds
