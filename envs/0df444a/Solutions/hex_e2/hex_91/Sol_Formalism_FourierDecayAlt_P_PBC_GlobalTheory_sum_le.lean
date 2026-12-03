-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBC.GlobalTheory.sum_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T05:31:15.579965+00:00
-- url     : https://prove2.me/submissions/2042983b-d134-473a-923e-b16c26eb5264

import Definitions.hex_af.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCStmt
import Definitions.hex_b3.hex_19.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FirstNormRealNonneg
import Definitions.hex_54.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PairingTriangular
import Definitions.hex_4f.hex_94.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheoremPIntegralOfPlaces
import Definitions.hex_e2.hex_d1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PsdFormConjRewrite
import Definitions.hex_7b.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelSizesJointMean
import Definitions.hex_97.hex_b2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DualCovolumeChangeOfVariables
import Definitions.hex_08.hex_0e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PoissonJointFirstReduction
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_88.hex_0e.Def_Formalism_LatticeRigidity_HeightMinimum_SqrtAbsNormLeProd
import Definitions.hex_30.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCBlk
import Theorems.hex_69.hex_96.Thm_Formalism_FourierDecayAlt_P_PBC_GlobalTheory_dual_to_E
import Theorems.hex_60.hex_08.Thm_Formalism_FourierDecayAlt_P_PBC_GlobalTheory_mfac_nonneg
import Theorems.hex_65.hex_54.Thm_Formalism_FourierDecayAlt_P_PBC_GlobalTheory_mfac_le_one
import Theorems.hex_ca.hex_4d.Thm_Formalism_FourierDecayAlt_P_PBC_GlobalTheory_mL_le_prof
import Theorems.hex_8d.hex_a6.Thm_Formalism_FourierDecayAlt_P_PBC_GlobalTheory_card_places
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_05.hex_19.Thm_Formalism_FourierDecayAlt_P_Cx2_idl_ne_zero
import Theorems.hex_73.hex_b7.Thm_Formalism_FourierDecayAlt_P_Cx2_idl_two_le_one
import Theorems.hex_16.hex_ba.Thm_Formalism_FourierDecayAlt_P_Jx2_idl_ne_zero
import Theorems.hex_3d.hex_f8.Thm_Formalism_FourierDecayAlt_P_Jx3_idl_ne_zero
import Theorems.hex_32.hex_44.Thm_Formalism_FourierDecayAlt_P_Jx7_idl_ne_zero
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_88.hex_7a.Thm_Formalism_FourierDecayAlt_P_S6x2_idl_ne_zero
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_a9.hex_1a.Thm_Formalism_FourierDecayAlt_P_block_lattices
import Theorems.hex_34.hex_d8.Thm_Formalism_FourierDecayAlt_P_different_power_conj_stable
import Theorems.hex_bb.hex_03.Thm_Formalism_FourierDecayAlt_P_dualIdealEqLiftIdeal
import Theorems.hex_60.hex_9b.Thm_Formalism_FourierDecayAlt_P_lattice_facts_general
import Theorems.hex_13.hex_e4.Thm_Formalism_FourierDecayAlt_P_scaledIdealNorm
import Theorems.hex_99.hex_a6.Thm_Formalism_FourierDecayAlt_P_twistedIsRealOrderLattice
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBC Formalism.FourierDecayAlt.P.PBC.GlobalTheory
open Formalism.FourierDecayAlt Finset Filter Topology NumberField MeasureTheory
open scoped ComplexConjugate nonZeroDivisors
noncomputable section
open Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Wp Wq : InfinitePlace E → Type}
  [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)]
  [∀ x, NormedAddCommGroup (Wq x)] [∀ x, InnerProductSpace ℂ (Wq x)]
namespace Formalism.FourierDecayAlt.P.PBC.GlobalTheory
theorem _root_.solution (S : C.HidaSetting E Wp Wq) (hg : 0 < S.g) (hU : S6.Unram E) (b s : ℕ) (C0 : ℝ) (hC0 : 1 ≤ C0)
    (hbox : ∀ (aa : FractionalIdeal (𝓞 E)⁰ E) (L : AddSubgroup E) (x : InfinitePlace E → ℝ) (K : ℕ) (Θ a : ℝ),
      aa ≠ 0 → (∀ l ∈ L, l ∈ aa) → (∀ w, 0 ≤ x w) → 3 ≤ K → 1 ≤ a → 2 * a < Θ →
      ∏ w, x w ≤ (a / Θ) ^ Fintype.card (InfinitePlace E) * √(FractionalIdeal.absNorm aa : ℝ) →
      TA.LatSum L (J.prof x K) ((C0 * a ^ ((K : ℝ) - 5 / 2) * Θ ^ (-((K : ℝ) - 5 / 2))) ^
        Fintype.card (InfinitePlace E)))
    (Λ : Fin S.f → ℝ) (hΛ : ∀ v, 0 ≤ Λ v ∧ Λ v ≤ PBC.thr S b s v) (hvol : S.base.vol b s ≤ 1)
    (T : Finset (crystallineComparison.dualSet (PBC.latV S (J.LaB E S.g S.G.r b s)))) :
    ∑ σ ∈ T, crystallineComparison.mL C.Kst Λ ((S.g : ℝ) • (σ : crystallineComparison.V S.f)) ≤ 1 + ((3 : ℝ) ^ C.Kst) ^ S.f * C0 ^ S.f := by
  set ν := S6.nuBlock S.G.r b s with hν
  set L := S6.perLat E S.g ν s with hLdef
  have hA : S6.idl E S.g 1 ν ≠ 0 := Cx2.idl_ne_zero S.g hg 1 ν
  have hB : S6.idl E S.g 2 ν ≠ 0 := Cx2.idl_ne_zero S.g hg 2 ν
  have hL : ∀ t : E, ∃ n : ℕ, 0 < n ∧ (n : E) * t ∈ L :=
    (twistedIsRealOrderLattice E (S6.idl E S.g 1 ν) (S6.idl E S.g 2 ν) s hB (Cx2.idl_two_le_one S.g ν)
      (different_power_conj_stable E S.g 2 ν)).2
  have hLaB : J.LaB E S.g S.G.r b s = L.toAddSubgroup := rfl
  have hBL := block_lattices lattice_facts_general dualIdealEqLiftIdeal scaledIdealNorm E hU
    S.g S.G.r b s hg
  have hdual : ∀ σ : crystallineComparison.dualSet (PBC.latV S (J.LaB E S.g S.G.r b s)),
      ∃ l ∈ S6.dualLat E S.g L, ∀ v, ((S.g : ℝ) : ℂ) * (σ : crystallineComparison.V S.f) v = S.σ v l := by
    intro σ
    exact dual_to_E S hg L hL σ.1 σ.2
  choose lσ hlσ hlσv using hdual
  have hΛ0 : ∀ v, 0 ≤ Λ v := fun v => (hΛ v).1
  have hF0 : ∀ σ : crystallineComparison.dualSet (PBC.latV S (J.LaB E S.g S.G.r b s)),
      0 ≤ crystallineComparison.mL C.Kst Λ ((S.g : ℝ) • (σ : crystallineComparison.V S.f)) :=
    fun σ => Finset.prod_nonneg fun v _ => mfac_nonneg _ _ _ (hΛ0 v) (norm_nonneg _)
  rw [← Finset.sum_filter_add_sum_filter_not T (fun σ : crystallineComparison.dualSet (PBC.latV S (J.LaB E S.g S.G.r b s)) => σ.1 = 0)]
  refine add_le_add ?_ ?_
  ·
    have hcard : (T.filter (fun σ : crystallineComparison.dualSet (PBC.latV S (J.LaB E S.g S.G.r b s)) => σ.1 = 0)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha a' ha'
      rw [Finset.mem_filter] at ha ha'
      exact Subtype.ext (ha.2.trans ha'.2.symm)
    calc _ ≤ ∑ σ ∈ T.filter (fun σ : crystallineComparison.dualSet (PBC.latV S (J.LaB E S.g S.G.r b s)) => σ.1 = 0), (1 : ℝ) :=
          Finset.sum_le_sum fun σ _ => Finset.prod_le_one (fun v _ => mfac_nonneg _ _ _ (hΛ0 v) (norm_nonneg _))
            fun v _ => mfac_le_one _ _ _
      _ ≤ 1 := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast hcard
  ·
    set T1 := T.filter (fun σ : crystallineComparison.dualSet (PBC.latV S (J.LaB E S.g S.G.r b s)) => ¬ σ.1 = 0) with hT1
    have hl0 : ∀ σ ∈ T1, lσ σ ≠ 0 := by
      intro σ hσ h0
      rw [hT1, Finset.mem_filter] at hσ
      apply hσ.2
      funext v
      have := hlσv σ v
      rw [h0, map_zero] at this
      have hg' : (S.g : ℂ) ≠ 0 := by exact_mod_cast hg.ne'
      push_cast at this
      exact (mul_eq_zero.1 this).resolve_left hg'
    have hinj : Set.InjOn lσ (T1 : Set _) := by
      intro σ _ σ' _ h
      apply Subtype.ext
      funext v
      have h1 := hlσv σ v
      have h2 := hlσv σ' v
      rw [h] at h1
      have hg' : ((S.g : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.cast_pos.mpr hg).ne'
      exact mul_left_cancel₀ hg' (h1.trans h2.symm)
    set x : InfinitePlace E → ℝ := fun w => Λ (S.pl.symm w) / 3 with hx
    have hx0 : ∀ w, 0 ≤ x w := fun w => div_nonneg (hΛ0 _) (by norm_num)
    have hN0 : S6.dualIdl E S.g ν ≠ 0 := hBL.2.2.2.1
    have hNpos : (0 : ℝ) < (FractionalIdeal.absNorm (S6.dualIdl E S.g ν) : ℝ) := by
      have h1 : FractionalIdeal.absNorm (S6.dualIdl E S.g ν) ≠ 0 := by
        rwa [Ne, FractionalIdeal.absNorm_eq_zero_iff]
      have h2 := FractionalIdeal.absNorm_nonneg (S6.dualIdl E S.g ν)
      exact_mod_cast lt_of_le_of_ne h2 (Ne.symm h1)
    have hthr0 : ∀ w, 0 ≤ J.thrS S.G S.CA S.de S.de' S.T S.T' S.l b s w := by
      intro w
      have := hΛ (S.pl.symm w)
      have h' : PBC.thr S b s (S.pl.symm w) = J.thrS S.G S.CA S.de S.de' S.T S.T' S.l b s w := by
        simp [PBC.thr]
      linarith [this.1, this.2, h'.le, h'.ge]
    have hprodthr : ∏ w, J.thrS S.G S.CA S.de S.de' S.T S.T' S.l b s w ≤
        √(FractionalIdeal.absNorm (S6.dualIdl E S.g ν) : ℝ) := by
      have hv : (∏ w, J.thrS S.G S.CA S.de S.de' S.T S.T' S.l b s w) ^ 2 /
          (FractionalIdeal.absNorm (S6.dualIdl E S.g ν) : ℝ) ≤ 1 := hvol
      rw [div_le_one hNpos] at hv
      exact Real.le_sqrt_of_sq_le hv
    have hprodx : ∏ w, x w ≤ (1 / 3) ^ Fintype.card (InfinitePlace E) *
        √(FractionalIdeal.absNorm (S6.dualIdl E S.g ν) : ℝ) := by
      calc ∏ w, x w = (1 / 3) ^ Fintype.card (InfinitePlace E) * ∏ w, Λ (S.pl.symm w) := by
            rw [hx, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, one_div, inv_pow]; ring
        _ ≤ (1 / 3) ^ Fintype.card (InfinitePlace E) * ∏ w, J.thrS S.G S.CA S.de S.de' S.T S.T' S.l b s w := by
            refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun w _ => hΛ0 _) fun w _ => ?_)
              (by positivity)
            have := (hΛ (S.pl.symm w)).2
            simpa [PBC.thr] using this
        _ ≤ _ := mul_le_mul_of_nonneg_left hprodthr (by positivity)
    have hLS := hbox (S6.dualIdl E S.g ν) (S6.dualLat E S.g L).toAddSubgroup x C.Kst 3 1 hN0
      (fun l hl => hBL.2.1 l hl) hx0 (by norm_num [C.Kst]) le_rfl (by norm_num) (by simpa using hprodx)
    rw [card_places S] at hLS
    have hep : (C0 * (1 : ℝ) ^ ((C.Kst : ℝ) - 5 / 2) * (3 : ℝ) ^ (-((C.Kst : ℝ) - 5 / 2))) ^ S.f ≤ C0 ^ S.f := by
      refine pow_le_pow_left₀ (by positivity) ?_ _
      rw [Real.one_rpow, mul_one]
      refine mul_le_of_le_one_right (by linarith) ?_
      exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num [C.Kst])
    calc ∑ σ ∈ T1, crystallineComparison.mL C.Kst Λ ((S.g : ℝ) • (σ : crystallineComparison.V S.f))
        ≤ ∑ σ ∈ T1, ((3 : ℝ) ^ C.Kst) ^ S.f * J.prof x C.Kst (lσ σ) :=
          Finset.sum_le_sum fun σ hσ => mL_le_prof S C.Kst Λ hΛ0 σ (lσ σ) (hl0 σ hσ) (hlσv σ)
      _ = ((3 : ℝ) ^ C.Kst) ^ S.f * ∑ l ∈ T1.image lσ, J.prof x C.Kst l := by
          rw [← Finset.mul_sum, Finset.sum_image hinj]
      _ ≤ ((3 : ℝ) ^ C.Kst) ^ S.f * C0 ^ S.f := by
          refine mul_le_mul_of_nonneg_left ((hLS.2 _ fun l hl => ?_).trans hep) (by positivity)
          obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 hl
          exact ⟨hlσ σ, hl0 σ hσ⟩
end Formalism.FourierDecayAlt.P.PBC.GlobalTheory
