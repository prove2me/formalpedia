-- Prove2me | solution 1 for GlobalTheory.ParHeckeSource.card_filter_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:15:21.427912+00:00
-- url     : https://prove2.me/submissions/13085d56-fcce-4e2b-b35d-4f58b7106f71

import Mathlib
import Definitions.hex_90.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCoType
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_f1.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParahoricDatumEigenvectorTwoBlockParahoric
import Definitions.hex_c5.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LowerDiagonalBlockAsGLMemIntegralGeneralLinear
import Theorems.hex_e1.hex_11.Thm_GlobalTheory_ParHeckeSource_isIntM_mul
import Theorems.hex_ed.hex_81.Thm_GlobalTheory_ParHeckeSource_isIntM_toBlocks
import Theorems.hex_7a.hex_05.Thm_GlobalTheory_ParHeckeSource_isIntM_of_mem_KO
import Theorems.hex_69.hex_c4.Thm_GlobalTheory_ParHeckeSource_fromBlocks_diag_mul
import Theorems.hex_e0.hex_7c.Thm_GlobalTheory_ParHeckeSource_val_dg
import Theorems.hex_f6.hex_59.Thm_GlobalTheory_ParHeckeSource_dg_mem
import Theorems.hex_4e.hex_9e.Thm_GlobalTheory_ParHeckeSource_nmat_mem
import Theorems.hex_47.hex_75.Thm_GlobalTheory_ParHeckeSource_mtor_eq_dg
import Theorems.hex_18.hex_e1.Thm_GlobalTheory_ParHeckeSource_isIntM_of_mem_parahoric
import Theorems.hex_d9.hex_b4.Thm_GlobalTheory_ParHeckeSource_inv_torusElt_int
import Theorems.hex_62.hex_c2.Thm_GlobalTheory_ParHeckeSource_key_mem
import Theorems.hex_ab.hex_4b.Thm_GlobalTheory_ParHeckeSource_lowerDiagonalBlockAsGL_val_eq_toBlocks_two_two
import Theorems.hex_bd.hex_ff.Thm_GlobalTheory_ParHeckeSource_lowerDiagonalBlockAsGL_mem_integralGeneralLinear
import Theorems.hex_9f.hex_24.Thm_GlobalTheory_ParHeckeSource_val_nmat_mul_dg
import Theorems.hex_a1.hex_ee.Thm_GlobalTheory_ParHeckeSource_nmat_mul_22
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] GlobalTheory.Doubling.flatSec_self
attribute [local simp] GlobalTheory.Doubling.val_aOf
attribute [local simp] GlobalTheory.Doubling.val_leviOf



set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound GlobalTheory.ParHecke
noncomputable section
open GlobalTheory GlobalTheory.ParHeckeSource
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {A D : Type} [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]
open Classical
namespace GlobalTheory.ParHeckeSource
theorem _root_.solution {ϖ : kˣ} (hϖ : valuation k (ϖ : k) = uniformizer k) (s : Finset D)
    {R : Finset (GL (A ⊕ D) k)} {d : GL (A ⊕ D) k → kˣ} (hR : IsReps (mtor ϖ (-indic s)) R d)
    {RK : Finset (GL D k)} (hRK : IsRepsK (torusElt k D ϖ (-indic s)) RK) {D' : Type}
    {u : Matrix A D k} (hu : IsIntM u) (S : Matrix D' D k) :
    (R.filter fun j => IsIntM (nmat u * j * mtor ϖ (-indic s)).val.toBlocks₁₂ ∧
        IsIntM (S * (nmat u * j * mtor ϖ (-indic s)).val.toBlocks₂₂)).card =
      (RK.filter fun g => IsIntM (S * g.val)).card := by
  rw [mtor_eq_dg] at hR ⊢
  set T := torusElt k D ϖ (-indic s) with hTdef
  have hTi : IsIntM (T⁻¹).val := inv_torusElt_int hϖ s
  have hW12 : ∀ j : GL (A ⊕ D) k, (nmat u * j * dg A T).val.toBlocks₁₂ = (nmat u * j).val.toBlocks₁₂ * T.val :=
    fun j => by rw [val_nmat_mul_dg, toBlocks_fromBlocks₁₂]
  have hW22 : ∀ j : GL (A ⊕ D) k, (nmat u * j * dg A T).val.toBlocks₂₂ = j.val.toBlocks₂₂ * T.val :=
    fun j => by rw [val_nmat_mul_dg, toBlocks_fromBlocks₂₂]
  have hJR : ∀ j ∈ R, j ∈ parahoric k A D := fun j hj => (hR.1 j hj).1
  let pick : GL (A ⊕ D) k → GL D k := fun j =>
    if h : ∃ g, g ∈ RK ∧ g⁻¹ * (lowerDiagonalBlockAsGL j * T) ∈ KO k D then h.choose else 1
  have spec : ∀ j ∈ parahoric k A D, pick j ∈ RK ∧ (pick j)⁻¹ * (lowerDiagonalBlockAsGL j * T) ∈ KO k D := fun j hj => by
    have h := (hRK.2 (lowerDiagonalBlockAsGL j) (lowerDiagonalBlockAsGL_mem_integralGeneralLinear hj)).exists
    simp only [pick, dif_pos h]; exact h.choose_spec
  have uniq : ∀ j ∈ parahoric k A D, ∀ g ∈ RK, g⁻¹ * (lowerDiagonalBlockAsGL j * T) ∈ KO k D → pick j = g :=
    fun j hj g hg h => (hRK.2 (lowerDiagonalBlockAsGL j) (lowerDiagonalBlockAsGL_mem_integralGeneralLinear hj)).unique (spec j hj) ⟨hg, h⟩
  have hY : ∀ j ∈ parahoric k A D, IsIntM (nmat u * j * dg A T).val.toBlocks₁₂ →
      (dg A (lowerDiagonalBlockAsGL j * T))⁻¹ * (nmat u * j * dg A T) ∈ parahoric k A D := fun j hj h12 => by
    have hNj : nmat u * j ∈ parahoric k A D := mul_mem (nmat_mem hu) hj
    have := key_mem hNj (lowerDiagonalBlockAsGL_mem_integralGeneralLinear hj) (by rw [lowerDiagonalBlockAsGL_val_eq_toBlocks_two_two hj, nmat_mul_22]) hTi (by rw [← hW12]; exact h12)
    simpa [mul_assoc] using this
  apply Finset.card_nbij pick
  · intro j hj
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter] at hj ⊢
    obtain ⟨hjR, -, h22⟩ := hj
    have hJ := hJR j hjR
    obtain ⟨hg, hK⟩ := spec j hJ
    refine ⟨hg, ?_⟩
    have e : (pick j).val = (lowerDiagonalBlockAsGL j * T).val * (((pick j)⁻¹ * (lowerDiagonalBlockAsGL j * T))⁻¹).val := by
      rw [← Units.val_mul]; congr 1; group
    rw [e, ← Matrix.mul_assoc, Units.val_mul (lowerDiagonalBlockAsGL j), lowerDiagonalBlockAsGL_val_eq_toBlocks_two_two hJ, ← hW22]
    exact isIntM_mul h22 (isIntM_of_mem_KO (inv_mem hK))
  · intro j₁ hj₁ j₂ hj₂ he
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at hj₁ hj₂
    obtain ⟨h1R, h1a, -⟩ := hj₁
    obtain ⟨h2R, h2a, -⟩ := hj₂
    have hJ1 := hJR _ h1R
    have hJ2 := hJR _ h2R
    obtain ⟨-, hK1⟩ := spec j₁ hJ1
    obtain ⟨-, hK2⟩ := spec j₂ hJ2
    rw [he] at hK1
    have hκ : dg A ((lowerDiagonalBlockAsGL j₁ * T)⁻¹ * (lowerDiagonalBlockAsGL j₂ * T)) ∈ parahoric k A D := by
      apply dg_mem
      have : (lowerDiagonalBlockAsGL j₁ * T)⁻¹ * (lowerDiagonalBlockAsGL j₂ * T) =
          ((pick j₂)⁻¹ * (lowerDiagonalBlockAsGL j₁ * T))⁻¹ * ((pick j₂)⁻¹ * (lowerDiagonalBlockAsGL j₂ * T)) := by group
      rw [this]; exact mul_mem (inv_mem hK1) hK2
    have hm : (j₁ * dg A T)⁻¹ * (j₂ * dg A T) ∈ parahoric k A D := by
      have := mul_mem (mul_mem (inv_mem (hY j₁ hJ1 h1a)) hκ) (hY j₂ hJ2 h2a)
      convert this using 1
      simp only [map_mul, map_inv]; group
    exact (hR.2 j₂ hJ2).unique ⟨h1R, hm⟩ ⟨h2R, by simp⟩
  · intro g hg
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter] at hg
    obtain ⟨hgR, hSg⟩ := hg
    obtain ⟨κ, hκ, κ', hκ', hgdef⟩ := hRK.1 g hgR
    have hj₀ : (nmat u)⁻¹ * dg A κ ∈ parahoric k A D := mul_mem (inv_mem (nmat_mem hu)) (dg_mem hκ)
    obtain ⟨j, ⟨hjR, hm⟩, -⟩ := hR.2 _ hj₀
    set m' := ((j * dg A T)⁻¹ * ((nmat u)⁻¹ * dg A κ * dg A T))⁻¹ with hm'def
    have hm' : m' ∈ parahoric k A D := inv_mem hm
    have hJ := hJR j hjR
    have eW : nmat u * j * dg A T = dg A (κ * T) * m' := by
      rw [hm'def]; simp only [map_mul, map_inv]; group
    have hv : (nmat u * j * dg A T).val = fromBlocks m'.val.toBlocks₁₁ m'.val.toBlocks₁₂
        ((κ * T).val * m'.val.toBlocks₂₁) ((κ * T).val * m'.val.toBlocks₂₂) := by
      rw [eW, Units.val_mul, val_dg, fromBlocks_diag_mul]
    have hE : lowerDiagonalBlockAsGL j * T = κ * T * lowerDiagonalBlockAsGL m' := by
      ext1
      rw [Units.val_mul, lowerDiagonalBlockAsGL_val_eq_toBlocks_two_two hJ, ← hW22, hv, toBlocks_fromBlocks₂₂, Units.val_mul (κ * T), lowerDiagonalBlockAsGL_val_eq_toBlocks_two_two hm']
    have hE' : g⁻¹ * (lowerDiagonalBlockAsGL j * T) = κ'⁻¹ * lowerDiagonalBlockAsGL m' := by rw [hE, hgdef]; group
    refine ⟨j, ?_, uniq j hJ g hgR (by rw [hE']; exact mul_mem (inv_mem hκ') (lowerDiagonalBlockAsGL_mem_integralGeneralLinear hm'))⟩
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter]
    refine ⟨hjR, ?_, ?_⟩
    · rw [hv, toBlocks_fromBlocks₁₂]; exact (isIntM_toBlocks (isIntM_of_mem_parahoric hm')).2.1
    · have e2 : lowerDiagonalBlockAsGL j * T = g * (κ'⁻¹ * lowerDiagonalBlockAsGL m') := by rw [← hE']; group
      rw [hW22, ← lowerDiagonalBlockAsGL_val_eq_toBlocks_two_two hJ, ← Units.val_mul, e2, Units.val_mul, ← Matrix.mul_assoc]
      exact isIntM_mul hSg (isIntM_of_mem_KO (mul_mem (inv_mem hκ') (lowerDiagonalBlockAsGL_mem_integralGeneralLinear hm')))
end GlobalTheory.ParHeckeSource
