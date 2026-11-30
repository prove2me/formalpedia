-- Prove2me | solution 1 for GroundTheory.Automorphic.Anisotropic.exists_adelicNorm_le_mul_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:42:13.708504+00:00
-- url     : https://prove2.me/submissions/8f052b28-422c-4003-98da-76f6d2a98241

import Mathlib
import Definitions.hex_1a.hex_68.Def_GroundTheory_AutomorphicForms_AnisotropicOrbit
import Definitions.hex_86.hex_1e.Def_GroundTheory_AutomorphicForms_AdelicUnitaryGroups
import Definitions.hex_24.hex_86.Def_GroundTheory_AutomorphicForms_AnisotropicHeight
import Theorems.hex_61.hex_51.Thm_GroundTheory_Automorphic_Anisotropic_norm_le_mul_pow_of_homogeneous
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_ea.hex_0f.Thm_GroundTheory_Automorphic_Reduction_HasFiniteContent_finite_mulSupport
import Theorems.hex_14.hex_cc.Thm_GroundTheory_Automorphic_Reduction_coe_blockOneHom
import Theorems.hex_2d.hex_d9.Thm_GroundTheory_Automorphic_Reduction_coe_diagUnits
import Theorems.hex_4c.hex_42.Thm_GroundTheory_Automorphic_Reduction_euclidNorm_le_sqrt_mul
import Theorems.hex_77.hex_ab.Thm_GroundTheory_Automorphic_Reduction_euclidNorm_nonneg
import Theorems.hex_74.hex_aa.Thm_GroundTheory_Automorphic_Reduction_finAt_apply
import Theorems.hex_a0.hex_32.Thm_GroundTheory_Automorphic_Reduction_finEval_apply
import Theorems.hex_44.hex_41.Thm_GroundTheory_Automorphic_Reduction_infAt_apply
import Theorems.hex_d1.hex_45.Thm_GroundTheory_Automorphic_Reduction_infEval_apply
import Theorems.hex_f5.hex_79.Thm_GroundTheory_Automorphic_Reduction_norm_le_euclidNorm_pi
import Theorems.hex_a5.hex_26.Thm_GroundTheory_Automorphic_RestrictedProduct_matrixUnitsEquiv_apply
import Theorems.hex_4d.hex_d9.Thm_GroundTheory_Automorphic_coe_iwasawaHomeomorph_apply
import Theorems.hex_bc.hex_05.Thm_GroundTheory_Automorphic_conj_conj
import Theorems.hex_a0.hex_42.Thm_GroundTheory_Automorphic_finiteAdeleUnitaryEquiv_apply
import Theorems.hex_76.hex_44.Thm_GroundTheory_Automorphic_matrixCoords_zero
import Theorems.hex_78.hex_8f.Thm_GroundTheory_Automorphic_unitaryPiEquiv_apply
import Theorems.hex_b7.hex_a6.Thm_GroundTheory_Global_IdeleClassGroup_ideleModule_mk
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_c7.hex_30.Thm_GroundTheory_Global_IdeleGroup_coe_standardOpenSubgroupEquiv_symm_apply
import Theorems.hex_f7.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_unitsToUnits
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_32.hex_dd.Thm_GroundTheory_Global_IdeleGroup_finiteProj_infiniteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_7d.hex_23.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_finiteEmbedding
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_f4.hex_50.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_fst
import Theorems.hex_00.hex_61.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_snd
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_17.hex_07.Thm_GroundTheory_Global_coe_integerEquivAdicCompletionIntegers
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.AdelicGLn.diagonal_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Reduction.coe_blockOneHom
attribute [local simp] GroundTheory.Automorphic.Reduction.coe_diagUnits
attribute [local simp] GroundTheory.Automorphic.Reduction.finAt_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.finEval_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.infAt_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.infEval_apply
attribute [local simp] GroundTheory.Automorphic.RestrictedProduct.matrixUnitsEquiv_apply
attribute [local simp] GroundTheory.Automorphic.coe_iwasawaHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.conj_conj
attribute [local simp] GroundTheory.Automorphic.finiteAdeleUnitaryEquiv_apply
attribute [local simp] GroundTheory.Automorphic.matrixCoords_zero
attribute [local simp] GroundTheory.Automorphic.unitaryPiEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleClassGroup.ideleModule_mk
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_standardOpenSubgroupEquiv_symm_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_unitsToUnits
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_snd
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.coe_integerEquivAdicCompletionIntegers
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open NumberField IsDedekindDomain Topology Set Matrix Filter
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.Anisotropic
variable {K : Type*} [Field K] [NumberField K] {N m d : ℕ}
namespace GroundTheory.Automorphic.Anisotropic
theorem _root_.solution (hd : 0 < d) (Φ : (Fin N → 𝔸[K]) → Fin m → 𝔸[K])
    (Φv : ∀ v : HeightOneSpectrum (𝓞 K), (Fin N → v.adicCompletion K) → Fin m → v.adicCompletion K)
    (Φw : ∀ w : InfinitePlace K, (Fin N → w.Completion) → Fin m → w.Completion)
    (hv : ∀ v y, Reduction.finComp v (Φ y) = Φv v (Reduction.finComp v y))
    (hw : ∀ w y, Reduction.infComp w (Φ y) = Φw w (Reduction.infComp w y))
    (hvh : ∀ v (t : v.adicCompletion K) y, Φv v (t • y) = t ^ d • Φv v y)
    (hwh : ∀ w (t : w.Completion) y, Φw w (t • y) = t ^ d • Φw w y)
    (hvB : ∀ v, ∃ B : ℝ, ∀ y, ‖y‖ ≤ 1 → ‖Φv v y‖ ≤ B)
    (hv1 : ∀ᶠ v in cofinite, ∀ y, ‖y‖ ≤ 1 → ‖Φv v y‖ ≤ 1)
    (hwB : ∀ w, ∃ B : ℝ, ∀ y, ‖y‖ ≤ 1 → ‖Φw w y‖ ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ y, Reduction.HasFiniteContent y → Reduction.HasFiniteContent (Φ y) →
      Reduction.adelicNorm (Φ y) ≤ C * Reduction.adelicNorm y ^ d := by
  classical
  choose Bv hBv using hvB
  choose Bw hBw using hwB
  set S := (Filter.eventually_cofinite.1 hv1).toFinset with hS
  let Bf : HeightOneSpectrum (𝓞 K) → ℝ := fun v => if v ∈ S then max 1 (Bv v) else 1
  have hBf1 : ∀ v, 1 ≤ Bf v := fun v => by
    simp only [Bf]
    split_ifs
    · exact le_max_left _ _
    · exact le_rfl
  have hBf : ∀ v y, ‖y‖ ≤ 1 → ‖Φv v y‖ ≤ Bf v := by
    intro v y hy
    simp only [Bf]
    split_ifs with h
    · exact (hBv v y hy).trans (le_max_right _ _)
    · have : v ∉ {v | ¬∀ y, ‖y‖ ≤ 1 → ‖Φv v y‖ ≤ 1} := by
        rwa [hS, Set.Finite.mem_toFinset] at h
      simp only [Set.mem_ofPred_eq, not_not] at this
      exact this y hy
  let cw : InfinitePlace K → ℝ := fun w => max 1 √(m : ℝ) * max 1 (Bw w)
  have hcw1 : ∀ w, 1 ≤ cw w := fun w =>
    one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  have hloc_w : ∀ w (z : Fin N → w.Completion),
      Reduction.euclidNorm (Φw w z) ≤ cw w * Reduction.euclidNorm z ^ d := by
    intro w z
    have h1 := norm_le_mul_pow_of_homogeneous hd (Φw w) (hwh w) (B := max 1 (Bw w))
      (fun y hy => (hBw w y hy).trans (le_max_right _ _)) z
    calc Reduction.euclidNorm (Φw w z) ≤ √(m : ℝ) * ‖Φw w z‖ := Reduction.euclidNorm_le_sqrt_mul _
      _ ≤ max 1 √(m : ℝ) * (max 1 (Bw w) * ‖z‖ ^ d) :=
          mul_le_mul (le_max_right _ _) h1 (norm_nonneg _) (by positivity)
      _ ≤ max 1 √(m : ℝ) * (max 1 (Bw w) * Reduction.euclidNorm z ^ d) := by
          gcongr
          exact Reduction.norm_le_euclidNorm_pi z
      _ = cw w * Reduction.euclidNorm z ^ d := by simp only [cw]; ring
  have hloc_v : ∀ v (z : Fin N → v.adicCompletion K), ‖Φv v z‖ ≤ Bf v * ‖z‖ ^ d :=
    fun v z => norm_le_mul_pow_of_homogeneous hd (Φv v) (hvh v) (hBf v) z
  refine ⟨(∏ w, cw w ^ w.mult) * ∏ v ∈ S, Bf v, ?_, ?_⟩
  · exact mul_pos (Finset.prod_pos fun w _ => pow_pos (zero_lt_one.trans_le (hcw1 w)) _)
      (Finset.prod_pos fun v _ => zero_lt_one.trans_le (hBf1 v))
  intro y hy hΦy
  set T := S ∪ hy.finite_mulSupport.toFinset ∪ hΦy.finite_mulSupport.toFinset with hT
  have hfinΦ : ∏ᶠ v, ‖Reduction.finComp v (Φ y)‖ = ∏ v ∈ T, ‖Reduction.finComp v (Φ y)‖ :=
    finprod_eq_prod_of_mulSupport_subset _ (by
      intro v hv'
      simp only [hT, Finset.coe_union, Set.Finite.coe_toFinset]
      exact Or.inr hv')
  have hfiny : ∏ᶠ v, ‖Reduction.finComp v y‖ = ∏ v ∈ T, ‖Reduction.finComp v y‖ :=
    finprod_eq_prod_of_mulSupport_subset _ (by
      intro v hv'
      simp only [hT, Finset.coe_union, Set.Finite.coe_toFinset]
      exact Or.inl (Or.inr hv'))
  have hST : ∏ v ∈ T, Bf v = ∏ v ∈ S, Bf v := by
    refine (Finset.prod_subset (fun v hv' => ?_) fun v _ hvS => ?_).symm
    · rw [hT, Finset.mem_union, Finset.mem_union]
      exact Or.inl (Or.inl hv')
    · simp only [Bf, if_neg hvS]
  have hfin_le : ∏ᶠ v, ‖Reduction.finComp v (Φ y)‖ ≤
      (∏ v ∈ S, Bf v) * (∏ᶠ v, ‖Reduction.finComp v y‖) ^ d := by
    rw [hfinΦ, hfiny, ← hST, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod (fun v _ => norm_nonneg _) fun v _ => ?_
    rw [hv]
    exact hloc_v v _
  have hinf_le : ∏ w, Reduction.euclidNorm (Reduction.infComp w (Φ y)) ^ w.mult ≤
      (∏ w, cw w ^ w.mult) * (∏ w, Reduction.euclidNorm (Reduction.infComp w y) ^ w.mult) ^ d := by
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod (fun w _ => pow_nonneg (Reduction.euclidNorm_nonneg _) _)
      fun w _ => ?_
    rw [hw]
    calc Reduction.euclidNorm (Φw w (Reduction.infComp w y)) ^ w.mult
        ≤ (cw w * Reduction.euclidNorm (Reduction.infComp w y) ^ d) ^ w.mult :=
          pow_le_pow_left₀ (Reduction.euclidNorm_nonneg _) (hloc_w w _) _
      _ = cw w ^ w.mult * (Reduction.euclidNorm (Reduction.infComp w y) ^ w.mult) ^ d := by ring
  unfold Reduction.adelicNorm
  calc _ ≤ ((∏ w, cw w ^ w.mult) *
          (∏ w, Reduction.euclidNorm (Reduction.infComp w y) ^ w.mult) ^ d) *
        ((∏ v ∈ S, Bf v) * (∏ᶠ v, ‖Reduction.finComp v y‖) ^ d) :=
        mul_le_mul hinf_le hfin_le (finprod_nonneg fun _ => norm_nonneg _)
          (mul_nonneg (Finset.prod_nonneg fun w _ => pow_nonneg (zero_le_one.trans (hcw1 w)) _)
            (pow_nonneg (Finset.prod_nonneg fun w _ =>
              pow_nonneg (Reduction.euclidNorm_nonneg _) _) _))
    _ = _ := by ring
end GroundTheory.Automorphic.Anisotropic
