-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConeLocal.CoefMemLoc.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T07:47:35.242678+00:00
-- url     : https://prove2.me/submissions/841a66ab-0c6a-4c52-a89b-ee5c35061f04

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
import Theorems.hex_d9.hex_64.Thm_GlobalTheory_CompanionTheory_ConeLocal_CoefMemCmp_cmp_coef
import Theorems.hex_2c.hex_a2.Thm_GlobalTheory_CompanionTheory_ConeLocal_CoefMemLoc_resKS_resKS
import Theorems.hex_78.hex_82.Thm_GlobalTheory_CompanionTheory_ConeLocal_CoefMemLoc_rs_rs
import Theorems.hex_b7.hex_26.Thm_GlobalTheory_CompanionTheory_ConeLocal_CoefMemLoc_sum_delta
import Theorems.hex_ca.hex_05.Thm_GlobalTheory_CompanionTheory_ConeLocal_CoefMemLoc_basicOpen_rs_le
import Theorems.hex_63.hex_f6.Thm_CrystallineSemistableComparison_Pb_Cut_frame_shift_domain
import Theorems.hex_fb.hex_76.Thm_GlobalTheory_CompanionTheory_ConeLocal_DerivExt_main
import Theorems.hex_1e.hex_7a.Thm_GlobalTheory_CompanionTheory_ConeLocal_JacAlg_clear_sum
import Theorems.hex_7e.hex_1c.Thm_GlobalTheory_CompanionTheory_ConeLocal_exists_loc
import Theorems.hex_cb.hex_3f.Thm_GlobalTheory_CompanionTheory_ConeLocal_loc_coef
import Theorems.hex_6b.hex_ff.Thm_GlobalTheory_CompanionTheory_ConeLocal_rep_res
import Theorems.hex_be.hex_4e.Thm_GlobalTheory_CompanionTheory_ConeLocal_taylor_loc
import Theorems.hex_b3.hex_fd.Thm_GlobalTheory_CompanionTheory_CoordRes_main
import Theorems.hex_38.hex_07.Thm_GlobalTheory_CompanionTheory_LocGrStep_main
import Theorems.hex_6d.hex_a6.Thm_GlobalTheory_CompanionTheory_LocGrStep_sum_delta
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeLocal GlobalTheory.CompanionTheory.ConeLocal.CoefMemLoc
namespace GlobalTheory.CompanionTheory.ConeLocal.CoefMemLoc
theorem _root_.solution : ∀ {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K)) [Smooth q] (s : ℕ) {V V' : X.Opens} (hVV : V ≤ V'), IsAffineOpen V' → ∀ {d : ℕ} (c : Coord q V d),
    letI := (strV q V).toAlgebra
    ∀ (D : Fin d → Derivation K Γ(X, V) Γ(X, V)), (∀ k j, D k (c.t j) = if k = j then 1 else 0) →
    ∀ (E : Frame (sP (KS q s {V})) d) (ε : Γ(X, V) ≃+* (sP (KS q s {V})).A.obj E.D), IsLoc q s c.t E ε →
    ∀ (σ : ∀ T, E.D ⟶ T) (m : ℕ) (r : ℤ), r = m → m + 1 ≤ s → ∀ (f : Γ(X, V')) (e : ℕ) (cu : Coord q (X.basicOpen f) e) (ξ : HQ (KS q s {V'}) r (r + 1) m) (y : Idx m d → Γ(X, V)),
      CrystallineSemistableComparison.Pb.Rep (sFil (KS q s {V}) r) (sFil (KS q s {V}) (r + 1)) (fun u => ∑ I : Idx m d, E.form σ I.1 (ε (y I)) u) (resKS q s hVV _ _ _ ξ) →
      ∀ I, ∃ M : ℕ, rs hVV (f ^ M) * y I ∈ jacSpan hVV (RingHom.id _) (fun k => D k) I.1 := by
  intro K _ _ X q _ s V V' hVV hV' d c
  letI := (strV q V).toAlgebra
  intro D hD E ε hloc σ m r hr hs f e cu ξ y hy I
  have hWV : X.basicOpen (rs hVV f) ≤ V := X.basicOpen_le _
  have hUf : X.basicOpen f ≤ V' := X.basicOpen_le f
  have hWU : X.basicOpen (rs hVV f) ≤ X.basicOpen f := basicOpen_rs_le hVV f
  have hW : IsAffineOpen (X.basicOpen (rs hVV f)) := c.affine.basicOpen _
  obtain ⟨cW, hcW⟩ := GlobalTheory.CompanionTheory.CoordRes.main c hWV hW
  letI := (strV q (X.basicOpen (rs hVV f))).toAlgebra
  obtain ⟨p, hp⟩ := GlobalTheory.CompanionTheory.ConeLocal.DerivExt.main q c.affine (rs hVV f) D
  have hs1 : 1 ≤ s := by omega
  obtain ⟨EW, εW, lW⟩ := GlobalTheory.CompanionTheory.ConeLocal.exists_loc q cW s hs1
  obtain ⟨EU, εU, lU⟩ := GlobalTheory.CompanionTheory.ConeLocal.exists_loc q cu s hs1
  have hpδ : ∀ k j, p k (rs hWV (c.t j)) = if k = j then 1 else 0 := by
    intro k j
    rw [hp, hD]
    split_ifs <;> simp
  have hδ : ∀ k j, p k (cW.t j) = if k = j then 1 else 0 := by
    intro k j
    rw [hcW, hpδ]
  have hT := GlobalTheory.CompanionTheory.ConeLocal.taylor_loc q cW s EW εW lW p hδ
  let σW : ∀ T, EW.D ⟶ T := fun T => (EW.ne T).some
  let σU : ∀ T, EU.D ⟶ T := fun T => (EU.ne T).some
  obtain ⟨z, hz⟩ := (GlobalTheory.CompanionTheory.ConeLocal.loc_coef q cu.t s EU εU lU σU m r hr hs).1 (resKS q s hUf _ _ _ ξ)
  obtain ⟨yW, hyW⟩ := (GlobalTheory.CompanionTheory.ConeLocal.loc_coef q cW.t s EW εW lW σW m r hr hs).1
    (resKS q s hWV _ _ _ (resKS q s hVV _ _ _ ξ))
  have h1 := rep_res (ks_le q s hWV) r (r + 1) hy
  have h2 := rep_res (ks_le q s hWU) r (r + 1) hz
  have e1 := GlobalTheory.CompanionTheory.ConeLocal.CoefMemCmp.cmp_coef q s hWV cW.t c.t EW εW lW E ε hloc (fun k => p k) hT σW σ m r hr hs _ yW y hyW h1 I
  have hyW' := hyW
  rw [resKS_resKS q s hWV hVV hWU hUf] at hyW'
  have e2 := GlobalTheory.CompanionTheory.ConeLocal.CoefMemCmp.cmp_coef q s hWU cW.t cu.t EW εW lW EU εU lU (fun k => p k) hT σW σU m r hr hs _ yW z hyW' h2 I
  have e3 : yW I = rs hWV (y I) := by
    rw [e1]
    simp only [hpδ]
    exact sum_delta (fun L => rs hWV (y L)) I
  have hcomp : (rs hWU).comp (rs hUf) = (rs hWV).comp (rs hVV) := by
    ext x
    simp only [RingHom.comp_apply]
    rw [rs_rs hUf hWU (hWV.trans hVV), rs_rs hVV hWV (hWV.trans hVV)]
  have hsurj : ∀ a : Γ(X, X.basicOpen f), ∃ (b : Γ(X, V')) (N : ℕ), rs hUf f ^ N * a = rs hUf b := by
    intro a
    obtain ⟨n, b, hb⟩ := exists_eq_pow_mul_of_isAffineOpen X V' hV' f a
    exact ⟨b, n, hb.symm⟩
  have hinj : ∀ x : Γ(X, V), rs hWV x = 0 → ∃ N : ℕ, rs hVV f ^ N * x = 0 := by
    intro x hx
    exact exists_pow_mul_eq_zero_of_res_basicOpen_eq_zero_of_isAffineOpen X c.affine x (rs hVV f) hx
  obtain ⟨M, hM⟩ := GlobalTheory.CompanionTheory.ConeLocal.JacAlg.clear_sum (rs hVV) (rs hWV) (rs hUf) (rs hWU) f hcomp hsurj hinj (fun k => D k) (fun k => p k)
    (fun k x y => map_add _ _ _) (fun k x y => by simpa using (p k).leibniz x y) (fun k x => hp k x) I.1 z
    (fun L l => cu.t (L.1 l)) (y I) (by rw [← e3]; exact e2)
  refine ⟨M, ?_⟩
  rw [map_pow]
  exact hM
end GlobalTheory.CompanionTheory.ConeLocal.CoefMemLoc
