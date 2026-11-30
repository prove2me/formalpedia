-- Prove2me | solution 1 for GlobalTheory.HolSecAlg.exists_sec_of_same_ex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:43:41.59445+00:00
-- url     : https://prove2.me/submissions/97bce1bb-5aac-4a08-b218-41dd1f3c64b1

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_10.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsRegularFnIffOfIsAffineOpen
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_0b.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsUniquePointOfRingHom
import Definitions.hex_2d.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_EqZeroOfForallAlgHomComplex
import Definitions.hex_12.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsIntegralOfIsAbelianSchemeField
import Definitions.hex_dd.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLinearLiftOfIsMonHomPolAVStatement
import Definitions.hex_cb.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsEqMulOfContinuousOnQuotientStatement
import Definitions.hex_ad.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSecLbPowDivNeZeroStatement
import Definitions.hex_bb.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsAlgebraicSectionOfHolomorphicTheta
import Theorems.hex_4b.hex_61.Thm_GlobalTheory_HolSecAlg_dense_ne_zero
import Theorems.hex_e9.hex_5e.Thm_GlobalTheory_HolSecAlg_ex_add_lattice
import Theorems.hex_d1.hex_57.Thm_GlobalTheory_HolSecAlg_exists_chart
import Theorems.hex_32.hex_fb.Thm_GlobalTheory_HolSecAlg_exists_isFn
import Theorems.hex_25.hex_b3.Thm_GlobalTheory_HolSecAlg_ext_val
import Theorems.hex_55.hex_48.Thm_GlobalTheory_HolSecAlg_exists_sec
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_44.hex_87.Thm_GlobalTheory_T_exists_nonzero_sec_lbPow_div
import Theorems.hex_a0.hex_bf.Thm_GlobalTheory_ThetaSeparation_dense_ne_zero
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_9d.hex_28.Thm_GlobalTheory_polAV_isIntegral_of_isAlgClosed
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_10.hex_f4.Thm_GlobalTheory_top_le_preimage_inf
import Theorems.hex_65.hex_fe.Thm_GlobalTheory_top_le_preimage_mono
import Theorems.hex_5e.hex_bd.Thm_P2M_GlobalTheory_T_exists_eq_mul_of_valAt__eq_continuous_mul_9681dd359b4a
import Theorems.hex_3f.hex_06.Thm_P2M_GlobalTheory_valAt__mul_dca2439ccec2
import Theorems.hex_36.hex_3f.Thm_P2M_GlobalTheory_valAt__res_db2aea6d876c
import Theorems.hex_cb.hex_fb.Thm_P2M_GlobalTheory_valAt__zero_f075fc9dd23d
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_f5.hex_a7.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_sec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply



set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.HolSecAlg
variable {A : Over (Sp ℂ)} [GrpObj A] {g : ℕ}
namespace GlobalTheory.HolSecAlg
theorem _root_.solution (hL : Out.Laws) (P : Out.PolAV (Sp ℂ)) (N : LB P.A.left) (hN : N.IsLB)
    (u₀ : HolUnif P.A P.L P.g) (Hm : Matrix (Fin P.g) (Fin P.g) ℂ) (χ : u₀.Λ → ℂ) (hAH : u₀.IsAH Hm χ)
    (hsec : ∀ n θ, u₀.IsThetaFn Hm χ n θ → ∃ s, u₀.IsFnPow n s θ)
    (u : HolUnif P.A N P.g) (hu : u.ex = u₀.ex) (ϑ : (Fin P.g → ℂ) → ℂ) (hϑ : Differentiable ℂ ϑ)
    (hper : ∀ (l : u₀.Λ) i z, ⊤ ≤ (u.ex z).left ⁻¹ᵁ N.U i → ϑ (z + l) * u.fr i (z + l) = ϑ z * u.fr i z) :
    ∃ s : N.Sec, u.IsFn s ϑ := by
  have hint : IsIntegral P.A.left := polAV_isIntegral_of_isAlgClosed ℂ P
  have hsm : Smooth P.A.hom := P.isAb.smooth
  obtain ⟨n, s₀, p₀, hp₀⟩ := GlobalTheory.T.exists_nonzero_sec_lbPow_div hL ℂ P N hN
  have hcov : ∀ (x : P.A.left) (i : N.ι), x ∈ N.U i →
      ∃ j : (lbPow P.L n).ι, x ∈ (LB.div (lbPow P.L n) N).U (j, i) := by
    intro x i hi
    have hx : x ∈ ⨆ j, P.L.U j := by rw [P.isLB.cover]; trivial
    obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.1 hx
    refine ⟨fun _ => j, ?_, hi⟩
    have : x ∈ (lbPow P.L n).U (fun _ => j) := by rw [Cartier.lbPow_U]; exact hj
    exact this
  have hcovD : ⨆ p, (LB.div (lbPow P.L n) N).U p = ⊤ := by
    refine top_le_iff.1 fun x _ => ?_
    have hx : x ∈ ⨆ i, N.U i := by rw [hN.cover]; trivial
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 hx
    obtain ⟨j, hj⟩ := hcov x i hi
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨(j, i), hj⟩
  obtain ⟨σ, hσ, hfn⟩ := exists_isFn hcovD (divUnif u₀ u hu n) s₀
  replace hfn : ∀ p z, ⊤ ≤ (u₀.ex z).left ⁻¹ᵁ (LB.div (lbPow P.L n) N).U p →
      valAt' (u₀.ex z).left ((LB.div (lbPow P.L n) N).U p) (s₀.f p) =
        σ z * (u₀.fr (p.1 PUnit.unit) z ^ n * (u.fr p.2 z)⁻¹) := hfn
  have hL1 : ∀ p z, ⊤ ≤ (u₀.ex z).left ⁻¹ᵁ (LB.div (lbPow P.L n) N).U p →
      ⊤ ≤ (u₀.ex z).left ⁻¹ᵁ (lbPow P.L n).U p.1 := fun p z hz => ((top_le_preimage_inf _ _ _).1 hz).1
  have hL2 : ∀ p z, ⊤ ≤ (u₀.ex z).left ⁻¹ᵁ (LB.div (lbPow P.L n) N).U p →
      ⊤ ≤ (u₀.ex z).left ⁻¹ᵁ P.L.U (p.1 PUnit.unit) := fun p z hz =>
    Cartier.lbPow_U P.L n p.1 ▸ hL1 p z hz
  have hN2 : ∀ p z, ⊤ ≤ (u₀.ex z).left ⁻¹ᵁ (LB.div (lbPow P.L n) N).U p →
      ⊤ ≤ (u.ex z).left ⁻¹ᵁ N.U p.2 := fun p z hz => hu ▸ ((top_le_preimage_inf _ _ _).1 hz).2
  have hσ0 : ∃ w, σ w ≠ 0 := by
    by_contra hc
    push Not at hc
    refine hp₀ (ext_val u₀.ex u₀.ex_onto _ _ _ fun z hz => ?_)
    rw [hfn _ z hz, hc, valAt'_zero, zero_mul]
  obtain ⟨w₀, hw₀⟩ := hσ0
  have hdense := dense_ne_zero hσ hw₀
  obtain ⟨s₁, hs₁⟩ := hsec n (fun z => ϑ z * σ z) ⟨hϑ.mul hσ, fun l z => by
    obtain ⟨p, hp⟩ := exists_chart hcovD (u₀.ex z).left
    have hp' : ⊤ ≤ (u₀.ex (z + l)).left ⁻¹ᵁ (LB.div (lbPow P.L n) N).U p := by
      rw [ex_add_lattice u₀ z l.2]; exact hp
    have e1 := hfn p z hp
    have e2 := hfn p (z + l) hp'
    rw [ex_add_lattice u₀ z l.2, e1, hAH.2.2.2 l _ z (hL2 p z hp)] at e2
    have e3 := hper l p.2 z (hN2 p z hp)
    have n1 := u.fr_ne _ _ (hN2 p z hp)
    have n2 := u.fr_ne _ _ (hN2 p _ hp')
    have n3 := pow_ne_zero n (u₀.fr_ne _ _ (hL2 p _ hp'))
    rw [mul_pow] at e2
    simp only [hermForm]
    generalize (χ l * Complex.exp _) ^ n = c at e2 ⊢
    field_simp at e2
    apply mul_right_cancel₀ (mul_ne_zero n1 n2)
    linear_combination (σ (z + l) * u.fr p.2 z) * e3 - (ϑ z * u.fr p.2 z) * e2⟩
  refine exists_sec u ϑ fun i x hx => ?_
  obtain ⟨j, hj⟩ := hcov x i hx
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUV⟩ :=
    P.A.left.isBasis_affineOpens.exists_subset_of_mem_open hj ((LB.div (lbPow P.L n) N).U (j, i)).isOpen
  replace hUV : U ≤ (LB.div (lbPow P.L n) N).U (j, i) := hUV
  have hUL : U ≤ (lbPow P.L n).U j := hUV.trans inf_le_left
  have hUN : U ≤ N.U i := hUV.trans inf_le_right
  refine ⟨U, hxU, hUN, ?_⟩
  rw [hu]
  have hin : ∀ z, ⊤ ≤ (u₀.ex z).left ⁻¹ᵁ U → ⊤ ≤ (u₀.ex z).left ⁻¹ᵁ (LB.div (lbPow P.L n) N).U (j, i) :=
    fun z hz => top_le_preimage_mono _ hUV hz
  let a : Γ(P.A.left, U) := resG _ hUL (s₁.f j)
  let b : Γ(P.A.left, U) := resG _ hUV (s₀.f (j, i))
  have hb : ∀ z, ⊤ ≤ (u₀.ex z).left ⁻¹ᵁ U →
      valAt' (u₀.ex z).left U b = σ z * (u₀.fr (j PUnit.unit) z ^ n * (u.fr i z)⁻¹) := fun z hz =>
    (valAt'_res _ _ _ hz).trans (hfn (j, i) z (hin z hz))
  have hbne : ∀ z, ⊤ ≤ (u₀.ex z).left ⁻¹ᵁ U → σ z ≠ 0 → valAt' (u₀.ex z).left U b ≠ 0 := fun z hz h0 => by
    rw [hb z hz]
    exact mul_ne_zero h0 (mul_ne_zero (pow_ne_zero _ (u₀.fr_ne _ z (hL2 (j, i) z (hin z hz))))
      (inv_ne_zero (u.fr_ne _ z (hN2 (j, i) z (hin z hz)))))
  have hab : ∀ z, ⊤ ≤ (u₀.ex z).left ⁻¹ᵁ U →
      valAt' (u₀.ex z).left U a = (ϑ z * u.fr i z) * valAt' (u₀.ex z).left U b := fun z hz => by
    have n1 : u.fr i z ≠ 0 := u.fr_ne _ z (hN2 (j, i) z (hin z hz))
    rw [hb z hz]
    refine ((valAt'_res _ _ _ hz).trans (hs₁ j z (hL1 (j, i) z (hin z hz)))).trans ?_
    field_simp
  have hO : IsOpen {z | ⊤ ≤ (u₀.ex z).left ⁻¹ᵁ U} := (u₀.hol U 0).1
  have hcont : ContinuousOn (fun z => ϑ z * u.fr i z) {z | ⊤ ≤ (u₀.ex z).left ⁻¹ᵁ U} :=
    hϑ.continuous.continuousOn.mul
      ((u.fr_hol i).continuousOn.mono fun z hz => hN2 (j, i) z (hin z hz))
  by_cases hb0 : b = 0
  · refine ⟨0, fun z hz => ?_⟩
    obtain ⟨y, hy, hy0⟩ := hdense.inter_open_nonempty _ hO ⟨z, hz⟩
    exact (hbne y hy hy0 (by rw [hb0, valAt'_zero])).elim
  obtain ⟨c, hc⟩ := GlobalTheory.T.exists_eq_mul_of_valAt'_eq_continuous_mul P P.L u₀ U a b _ hL hU hb0 hcont hab
  refine ⟨c, ?_⟩
  have heq : Set.EqOn (fun z => valAt' (u₀.ex z).left U c) (fun z => ϑ z * u.fr i z)
      ({z | ⊤ ≤ (u₀.ex z).left ⁻¹ᵁ U} ∩ {z | σ z ≠ 0}) := fun z hz => by
    have := hab z hz.1
    rw [hc, valAt'_mul] at this
    exact mul_right_cancel₀ (hbne z hz.1 hz.2) this
  exact heq.of_subset_closure (u₀.hol U c).2.continuousOn hcont Set.inter_subset_left
    (hdense.open_subset_closure_inter hO)
end GlobalTheory.HolSecAlg
