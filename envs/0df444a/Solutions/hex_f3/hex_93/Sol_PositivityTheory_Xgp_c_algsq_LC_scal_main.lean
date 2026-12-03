-- Prove2me | solution 1 for PositivityTheory.Xgp.c_algsq.LC.scal_main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T23:44:37.771166+00:00
-- url     : https://prove2.me/submissions/f9791bf0-8214-43bd-b516-4dc96aecacef

import Mathlib
import Definitions.hex_50.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogPeriodStatement
import Definitions.hex_3f.hex_37.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorEmpty
import Theorems.hex_41.hex_a3.Thm_PositivityTheory_Xgp_c_algsq_LC_prod_xi
import Theorems.hex_5b.hex_64.Thm_PositivityTheory_Xgp_c_algsq_LC_prod_prev
import Theorems.hex_b2.hex_9e.Thm_P2M_PositivityTheory_Xgp_c_algsq_LC_minor_empty__da4a7d899c4a
import Theorems.hex_5c.hex_7f.Thm_GlobalTheory_CompanionTheory_Ar_PB_CPts_detFac_ne_zero
import Theorems.hex_e4.hex_bc.Thm_GlobalTheory_CompanionTheory_Ar_PB_MinorCalc_minorIJ_mul_of_support
import Theorems.hex_e6.hex_ba.Thm_GlobalTheory_CompanionTheory_Ar_PB_MinorCalc_minorIJ_self_of_triangular
import Theorems.hex_86.hex_0b.Thm_GlobalTheory_CompanionTheory_Ar_PB_MinorCalc_support_omIdx
import Theorems.hex_b2.hex_dd.Thm_GlobalTheory_CompanionTheory_Ar_PB_MinorCalc_support_wIdx
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_3a.hex_d8.Thm_GroundTheory_Automorphic_HermitianForm_equivOfIsometry_apply
import Theorems.hex_52.hex_ac.Thm_GroundTheory_Automorphic_HermitianForm_restrict_apply
import Theorems.hex_bc.hex_05.Thm_GroundTheory_Automorphic_conj_conj
import Theorems.hex_a0.hex_42.Thm_GroundTheory_Automorphic_finiteAdeleUnitaryEquiv_apply
import Theorems.hex_76.hex_44.Thm_GroundTheory_Automorphic_matrixCoords_zero
import Theorems.hex_78.hex_8f.Thm_GroundTheory_Automorphic_unitaryPiEquiv_apply
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_65.hex_09.Thm_P2M_PositivityTheory_Xgp_W_minor_empty__39033770aa2a
import Theorems.hex_0b.hex_8b.Thm_PositivityTheory_Xgp_W_Swp_prod_xi
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] GroundTheory.Automorphic.HermitianForm.equivOfIsometry_apply
attribute [local simp] GroundTheory.Automorphic.HermitianForm.restrict_apply
attribute [local simp] GroundTheory.Automorphic.conj_conj
attribute [local simp] GroundTheory.Automorphic.finiteAdeleUnitaryEquiv_apply
attribute [local simp] GroundTheory.Automorphic.matrixCoords_zero
attribute [local simp] GroundTheory.Automorphic.unitaryPiEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MvPolynomial Matrix ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_algsq PositivityTheory.Xgp.c_algsq.LC
open GlobalTheory.CompanionTheory.Ar.PB.CPts
variable {N j : ℕ} {a b ca cb : Fin N} {L : Type} [Field L]
namespace PositivityTheory.Xgp.c_algsq.LC
theorem _root_.solution {Ψ : Type} [DecidableEq Ψ] (τ : Ψ) (hj : j ≤ N) (hb : (b : ℕ) = a + 1)
    (hab : (b : ℕ) < j ∨ j ≤ (a : ℕ)) (hca : (ca : ℕ) = lastCol N j a) (hcb : (cb : ℕ) = ca + 1)
    {T B g U V : Matrix (Fin N) (Fin N) L} (hT : IsBlockDiag j T) (hTd : T.det ≠ 0) (hB : IsBlockDiag j B)
    (hU : IsBlockDiag j U) (hUt : U.BlockTriangular id) (hUd : ∀ c, U c c ≠ 0) (e : T * B = g * U) {x s : L}
    (hx : x * (U ca ca + s * U ca cb) = s * U cb cb)
    (hV : (1 + Matrix.single cb ca x) * V = U * (1 + Matrix.single cb ca s)) (υ : Fin N → L) :
    x * ((∏ c ∈ stepCols N j a, V c c) / ∏ c ∈ stepCols N j a, U c c) *
      ∏ i, (if IsProperStep N j i then (detFac j i T * ∏ c ∈ stepCols N j i, U c c)⁻¹
        else υ i / detFac j i T * facM j a g i) ^ xiCoef τ a (τ, i) =
      s * ((∏ i : Fin N, if (i : ℕ) + 1 = a then (if IsProperStep N j i then 1 else υ i * facM j a B i) else 1) *
        if IsProperStep N j b then 1 else υ b * facM j a B b) := by
  have hbN := b.2
  have hca' := hca
  unfold lastCol at hca'
  have hpa : IsProperStep N j a := ⟨by omega, by omega⟩
  have hcaS : ca ∈ stepCols N j a := by
    simp only [stepCols, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs at hca' ⊢ <;> omega
  have hcbS : cb ∉ stepCols N j a := by
    simp only [stepCols, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs at hca' ⊢ <;> omega
  have hSb : stepCols N j b = insert cb (stepCols N j a) := by
    ext c
    simp only [stepCols, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    split_ifs at hca' ⊢ <;> omega
  have hκ : detFac j a T ≠ 0 := detFac_ne_zero hj a hT hTd
  have hW : minorIJ T (wIdx N j) (wIdx N j) * minorIJ B (wIdx N j) (wIdx N j) =
      minorIJ g (wIdx N j) (wIdx N j) * ∏ c ∈ wIdx N j, U c c := by
    rw [← MinorCalc.minorIJ_mul_of_support T B _ _ (MinorCalc.support_wIdx hB), e,
      MinorCalc.minorIJ_mul_of_support g U _ _ (MinorCalc.support_wIdx hU), MinorCalc.minorIJ_self_of_triangular U hUt]
  have hO : minorIJ T (omIdx N j) (omIdx N j) * minorIJ B (omIdx N j) (omIdx N j) =
      minorIJ g (omIdx N j) (omIdx N j) * ∏ c ∈ omIdx N j, U c c := by
    rw [← MinorCalc.minorIJ_mul_of_support T B _ _ (MinorCalc.support_omIdx hB), e,
      MinorCalc.minorIJ_mul_of_support g U _ _ (MinorCalc.support_omIdx hU), MinorCalc.minorIJ_self_of_triangular U hUt]
  have hne : ∀ S : Finset (Fin N), ∏ c ∈ S, U c c ≠ 0 := fun S => Finset.prod_ne_zero_iff.2 fun c _ => hUd c
  set um := ∏ c ∈ (stepCols N j a).erase ca, U c c with hum
  have hum0 : um ≠ 0 := hne _
  have hUa : ∏ c ∈ stepCols N j a, U c c = U ca ca * um := (Finset.mul_prod_erase _ _ hcaS).symm
  have hUb : ∏ c ∈ stepCols N j b, U c c = U cb cb * (U ca ca * um) := by rw [hSb, Finset.prod_insert hcbS, hUa]
  have hVa : ∏ c ∈ stepCols N j a, V c c = (U ca ca + s * U ca cb) * um := by
    have hne' : ca ≠ cb := fun h => hcbS (h ▸ hcaS)
    have ent : ∀ c, c ≠ cb → V c c = U c c + if c = ca then U c cb * s else 0 := fun c hc => by
      have := congrFun (congrFun hV c) c
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.add_apply, Matrix.add_apply,
        Matrix.single_mul_apply_of_ne _ _ _ _ _ hc, add_zero] at this
      rw [this]
      split_ifs with h
      · subst h; rw [Matrix.mul_single_apply_same]
      · rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ h]
    rw [← Finset.mul_prod_erase _ _ hcaS, ent ca hne', if_pos rfl, mul_comm s]
    congr 1
    refine Finset.prod_congr rfl fun c hc => ?_
    rw [ent c (fun h => hcbS (h ▸ Finset.mem_of_mem_erase hc)), if_neg (Finset.ne_of_mem_erase hc), add_zero]
  rw [prod_xi τ hb, prod_prev _ (fun i => if IsProperStep N j i then 1 else υ i * facM j a B i) (detFac j a T * um)⁻¹
    (fun a' ha' => ?_) (fun h0 => ?_)]
  · have hnb : (if IsProperStep N j b then (detFac j b T * ∏ c ∈ stepCols N j b, U c c)⁻¹
        else υ b / detFac j b T * facM j a g b) = (if IsProperStep N j b then 1 else υ b * facM j a B b) *
          (detFac j a T * ∏ c ∈ stepCols N j b, U c c)⁻¹ := by
      split_ifs with hp
      · rw [one_mul]
        congr 2
        obtain ⟨h1, h2⟩ := hp
        unfold detFac
        split_ifs <;> first | rfl | omega
      · have hdb : detFac j b T ≠ 0 := detFac_ne_zero hj b hT hTd
        have hn := hne (stepCols N j b)
        by_cases h1 : (b : ℕ) + 1 = j
        · have hS : stepCols N j b = wIdx N j := by
            ext c
            have := c.2
            simp only [stepCols, wIdx, Finset.mem_filter, Finset.mem_univ, true_and]
            split_ifs <;> omega
          have d1 : detFac j a T = 1 := by
            unfold detFac
            rw [if_neg (by omega), if_neg (by omega), one_mul]
          have d2 : detFac j b T = minorIJ T (wIdx N j) (wIdx N j) := by
            unfold detFac
            rw [if_pos (by omega)]
            split_ifs with h2
            · have : omIdx N j = ∅ := by
                ext c
                simp only [omIdx, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
                omega
              rw [this, minor_empty', mul_one]
            · rw [mul_one]
          rw [d2] at hdb
          rw [hS] at hn
          simp only [facM, if_pos h1, if_pos (show (a : ℕ) < j by omega), d1, d2, hS]
          field_simp
          linear_combination (-υ b) * hW
        · have h2 : (b : ℕ) + 1 = N := by
            by_contra h2; exact hp ⟨h1, h2⟩
          have hS : stepCols N j b = omIdx N j := by
            ext c
            simp only [stepCols, omIdx, Finset.mem_filter, Finset.mem_univ, true_and]
            split_ifs <;> omega
          have d1 : detFac j a T = minorIJ T (wIdx N j) (wIdx N j) := by
            unfold detFac
            rw [if_pos (by omega), if_neg (by omega), mul_one]
          have d2 : detFac j b T = minorIJ T (wIdx N j) (wIdx N j) * minorIJ T (omIdx N j) (omIdx N j) := by
            unfold detFac
            rw [if_pos (by omega), if_pos h2]
          rw [d2] at hdb
          rw [hS] at hn
          have q1 := left_ne_zero_of_mul hdb
          have q2 := right_ne_zero_of_mul hdb
          simp only [facM, if_neg h1, d1, d2, hS]
          field_simp
          linear_combination (-υ b) * hO
    rw [hnb, if_pos hpa, hUb, hUa, hVa]
    have q1 := hUd ca
    have q2 := hUd cb
    generalize (∏ i : Fin N, if (i : ℕ) + 1 = a then (if IsProperStep N j i then 1 else υ i * facM j a B i) else 1) = P
    generalize (if IsProperStep N j b then 1 else υ b * facM j a B b) = Q
    have hs : s = x * (U ca ca + s * U ca cb) / U cb cb := by rw [hx]; field_simp
    generalize U ca ca + s * U ca cb = w at hs ⊢
    rw [hs]
    field_simp
  · split_ifs with hp
    · rw [one_mul]
      obtain ⟨h1, h2⟩ := hp
      congr 2
      · unfold detFac
        split_ifs <;> first | rfl | omega
      · rw [hum]
        congr 1
        ext c
        simp only [stepCols, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq, Fin.ext_iff]
        split_ifs at hca' ⊢ <;> omega
    · have h1 : (a' : ℕ) + 1 = j := by
        by_contra h1; exact hp ⟨h1, by omega⟩
      have hE : (stepCols N j a).erase ca = ∅ := by
        ext c
        simp only [stepCols, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq, Fin.ext_iff,
          Finset.notMem_empty, iff_false]
        split_ifs at hca' ⊢ <;> omega
      have d : detFac j a' T = detFac j a T := by
        unfold detFac
        split_ifs <;> first | rfl | omega
      simp only [facM, if_pos h1, if_neg (show ¬ (a : ℕ) < j by omega), d, hum, hE, Finset.prod_empty, mul_one,
        div_eq_mul_inv]
  · have hE : (stepCols N j a).erase ca = ∅ := by
      ext c
      simp only [stepCols, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq, Fin.ext_iff,
        Finset.notMem_empty, iff_false]
      split_ifs at hca' ⊢ <;> omega
    have d : detFac j a T = 1 := by
      unfold detFac
      rw [if_neg (show ¬ (a : ℕ) + 1 = N by omega), mul_one]
      split_ifs with h
      · have : wIdx N j = ∅ := by
          ext c
          have := c.2
          simp only [wIdx, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          omega
        rw [this, minor_empty']
      · rfl
    rw [d, hum, hE, Finset.prod_empty, mul_one, _root_.inv_one]
end PositivityTheory.Xgp.c_algsq.LC
