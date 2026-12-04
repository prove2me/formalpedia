-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConeLocal.CoefMemCmp.cmp_coef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T07:34:10.720484+00:00
-- url     : https://prove2.me/submissions/f76468a3-0d40-4598-b877-57fd3d13a5ec

import Mathlib
import Definitions.hex_c5.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_LocDefs
import Definitions.hex_01.hex_2f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_GlobSerreSt
import Definitions.hex_08.hex_b0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_TotPairing
import Definitions.hex_86.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RepUnique
import Definitions.hex_d0.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StCocycle
import Definitions.hex_9f.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoordinatesRestrictAffineOpen
import Definitions.hex_3f.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormSumRepresentativeLift
import Definitions.hex_e4.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CupListRepresentativeOfForms
import Definitions.hex_4e.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalGradedClassRepresentative
import Definitions.hex_0c.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsDerivationExt
import Definitions.hex_bd.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsLocalFrameOfCoords
import Definitions.hex_2d.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MinorGroupMul
import Definitions.hex_52.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TaylorOfLocalFrame
import Definitions.hex_a5.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BasicOpenRsLe
import Theorems.hex_07.hex_f4.Thm_GlobalTheory_CompanionTheory_ConeLocal_CoefMemCmp_form_sub
import Theorems.hex_bc.hex_18.Thm_GlobalTheory_CompanionTheory_ConeLocal_CoefMemCmp_sum_sgn
import Theorems.hex_78.hex_61.Thm_GlobalTheory_CompanionTheory_ConeLocal_CoefMemCmp_rep_one
import Theorems.hex_ef.hex_95.Thm_GlobalTheory_CompanionTheory_ConeLocal_CoefMemCmp_rep_sum
import Theorems.hex_63.hex_f6.Thm_CrystallineSemistableComparison_Pb_Cut_frame_shift_domain
import Theorems.hex_6a.hex_38.Thm_GlobalTheory_CompanionTheory_CocProd_rep_form
import Theorems.hex_cb.hex_3f.Thm_GlobalTheory_CompanionTheory_ConeLocal_loc_coef
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_CompanionTheory_ConeLocal_rep_add
import Theorems.hex_3a.hex_10.Thm_GlobalTheory_CompanionTheory_ConeLocal_rep_collapse
import Theorems.hex_67.hex_5b.Thm_GlobalTheory_CompanionTheory_ConeLocal_rep_congr
import Theorems.hex_6b.hex_ff.Thm_GlobalTheory_CompanionTheory_ConeLocal_rep_res
import Theorems.hex_b6.hex_fa.Thm_GlobalTheory_CompanionTheory_ConeLocal_rep_smul
import Theorems.hex_88.hex_cc.Thm_GlobalTheory_CompanionTheory_ConeLocal_rep_unique
import Theorems.hex_04.hex_db.Thm_GlobalTheory_CompanionTheory_DPFil_isFil_sFil
import Theorems.hex_35.hex_3f.Thm_GlobalTheory_CompanionTheory_GrpMain_Res_congr
import Theorems.hex_f4.hex_86.Thm_GlobalTheory_CompanionTheory_LocGrStep_rep_sum
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] CrystallineSemistableComparison.Pb.Cut.frame_shift_domain
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option linter.unusedVariables false
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Pb GlobalTheory.CompanionTheory.ConeLocal
open GlobalTheory.CatH (face toLast)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeLocal GlobalTheory.CompanionTheory.ConeLocal.CoefMemCmp
namespace GlobalTheory.CompanionTheory.ConeLocal.CoefMemCmp
theorem _root_.solution : ∀ {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K)) (s : ℕ) {W U : X.Opens} (hWU : W ≤ U) {d e : ℕ}
    (tW : Fin d → Γ(X, W)) (tU : Fin e → Γ(X, U)) (EW : Frame (sP (KS q s {W})) d) (εW : Γ(X, W) ≃+* (sP (KS q s {W})).A.obj EW.D),
    IsLoc q s tW EW εW → ∀ (EU : Frame (sP (KS q s {U})) e) (εU : Γ(X, U) ≃+* (sP (KS q s {U})).A.obj EU.D), IsLoc q s tU EU εU →
    ∀ (p : Fin d → Γ(X, W) → Γ(X, W)), Taylor (sFil (KS q s {W})) EW (fun k x => εW (p k (εW.symm x))) →
    ∀ (σW : ∀ T, EW.D ⟶ T) (σU : ∀ T, EU.D ⟶ T) (m : ℕ) (r : ℤ), r = m → m + 1 ≤ s →
    ∀ (ξ : HQ (KS q s {W}) r (r + 1) m) (y : Idx m d → Γ(X, W)) (z : Idx m e → Γ(X, U)),
      CrystallineSemistableComparison.Pb.Rep (sFil (KS q s {W}) r) (sFil (KS q s {W}) (r + 1)) (fun u => ∑ I : Idx m d, EW.form σW I.1 (εW (y I)) u) ξ →
      CrystallineSemistableComparison.Pb.Rep (sFil (KS q s {W}) r) (sFil (KS q s {W}) (r + 1))
        (fun u => ∑ L : Idx m e, EU.form σU L.1 (εU (z L)) (u ⋙ ObjectProperty.ιOfLE (ks_le q s hWU))) ξ →
      ∀ I, y I = ∑ L : Idx m e, rs hWU (z L) * (Matrix.of fun k l => p (I.1 k) (rs hWU (tU (L.1 l)))).det := by
  intro K _ _ X q s W U hWU d e tW tU EW εW hW EU εU hU p hT σW σU m r hr hm ξ y z hy hz I
  have hF : IsFil (sP (KS q s {W})) (sFil (KS q s {W})) := GlobalTheory.CompanionTheory.DPFil.isFil_sFil _
  have hF' : IsFil (sP (KS q s {U})) (sFil (KS q s {U})) := GlobalTheory.CompanionTheory.DPFil.isFil_sFil _
  have hL : ∀ L : Idx m e, ∃ c, CrystallineSemistableComparison.Pb.Rep (sFil (KS q s {W}) r) (sFil (KS q s {W}) (r + 1))
      (fun u => EU.form σU L.1 (εU (z L)) (u ⋙ ObjectProperty.ιOfLE (ks_le q s hWU))) c := by
    intro L
    obtain ⟨c, hc⟩ := GlobalTheory.CompanionTheory.CocProd.rep_form hF' EU σU hU.1 m 0 r (by simpa using hr) L.1 (εU (z L))
      (by rw [hF'.top _ (by simp)]; trivial)
    exact ⟨_, rep_res (ks_le q s hWU) r (r + 1) hc⟩
  choose c hc using hL
  have e1 : ∑ L, c L = ξ := rep_unique (rep_sum hc) hz
  have h1 : ∀ L : Idx m e, CrystallineSemistableComparison.Pb.Rep (sFil (KS q s {W}) r) (sFil (KS q s {W}) (r + 1))
      (fun u => ∑ J : Fin m → Fin d, EW.form σW J (εW (rs hWU (z L)) * ∏ k, εW (p (J k) (rs hWU (tU (L.1 k))))) u) (c L) :=
    fun L => rep_one q s hWU hW hU p hT σW σU m r hr L.1 (z L) (c L) (hc L)
  have h2 : CrystallineSemistableComparison.Pb.Rep (sFil (KS q s {W}) r) (sFil (KS q s {W}) (r + 1))
      (fun u => ∑ L : Idx m e, ∑ J : Fin m → Fin d, EW.form σW J (εW (rs hWU (z L)) * ∏ k, εW (p (J k) (rs hWU (tU (L.1 k))))) u) ξ :=
    e1 ▸ rep_sum h1
  have h3 : CrystallineSemistableComparison.Pb.Rep (sFil (KS q s {W}) r) (sFil (KS q s {W}) (r + 1))
      (fun u => ∑ i : Idx m e × (Fin m → Fin d), EW.form σW i.2
        (εW (rs hWU (z i.1)) * ∏ k, εW (p (i.2 k) (rs hWU (tU (i.1.1 k))))) u) ξ := by
    refine rep_congr h2 fun u => ?_
    rw [Fintype.sum_prod_type, sub_self]
    exact Ideal.zero_mem _
  have h4 := GlobalTheory.CompanionTheory.ConeLocal.rep_collapse hF EW σW hW.1 m r hr (fun i : Idx m e × (Fin m → Fin d) => i.2)
    (fun i => εW (rs hWU (z i.1)) * ∏ k, εW (p (i.2 k) (rs hWU (tU (i.1.1 k))))) ξ h3
  let y' : Idx m d → Γ(X, W) := fun I =>
    ∑ L : Idx m e, rs hWU (z L) * (Matrix.of fun k l => p (I.1 k) (rs hWU (tU (L.1 l)))).det
  have e2 : ∀ I : Idx m d, ∑ i : Idx m e × (Fin m → Fin d),
      sgn I i.2 • (εW (rs hWU (z i.1)) * ∏ k, εW (p (i.2 k) (rs hWU (tU (i.1.1 k))))) = εW (y' I) := by
    intro I
    rw [Fintype.sum_prod_type]
    simp only [y', map_sum, map_mul]
    refine Finset.sum_congr rfl fun L _ => ?_
    have e3 : ∀ J : Fin m → Fin d, sgn I J • (εW (rs hWU (z L)) * ∏ k, εW (p (J k) (rs hWU (tU (L.1 k))))) =
        εW (rs hWU (z L)) * sgn I J • ∏ k, εW (p (J k) (rs hWU (tU (L.1 k)))) := fun J => by
      rw [zsmul_eq_mul, zsmul_eq_mul]
      ring
    rw [Finset.sum_congr rfl fun J _ => e3 J, ← Finset.mul_sum]
    congr 1
    rw [sum_sgn I (fun i l => εW (p i (rs hWU (tU (L.1 l)))))]
    exact (RingHom.map_det εW.toRingHom (Matrix.of fun k l => p (I.1 k) (rs hWU (tU (L.1 l))))).symm
  have h5 : CrystallineSemistableComparison.Pb.Rep (sFil (KS q s {W}) r) (sFil (KS q s {W}) (r + 1))
      (fun u => ∑ I : Idx m d, EW.form σW I.1 (εW (y' I)) u) ξ := by
    refine rep_congr h4 fun u => ?_
    simp only [e2, sub_self]
    exact Ideal.zero_mem _
  have h6 : CrystallineSemistableComparison.Pb.Rep (sFil (KS q s {W}) r) (sFil (KS q s {W}) (r + 1))
      (fun u => ∑ I : Idx m d, EW.form σW I.1 (εW (y I - y' I)) u) 0 := by
    have h := rep_add hy (rep_smul (-1 : K) h5)
    rw [neg_one_smul, add_neg_cancel] at h
    refine rep_congr h fun u => ?_
    simp only [map_sub, form_sub, Finset.sum_sub_distrib, neg_one_smul]
    convert Ideal.zero_mem _ using 1
    ring
  have h7 := (GlobalTheory.CompanionTheory.ConeLocal.loc_coef q tW s EW εW hW σW m r hr hm).2 _ h6
  exact sub_eq_zero.1 (congrFun h7 I)
end GlobalTheory.CompanionTheory.ConeLocal.CoefMemCmp
