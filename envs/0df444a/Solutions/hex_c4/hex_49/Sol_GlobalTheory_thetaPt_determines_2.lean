-- Prove2me | solution 2 for GlobalTheory.thetaPt_determines
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T21:42:41.247632+00:00
-- url     : https://prove2.me/submissions/9e5341c5-08d7-408f-b818-c93f7c65924f

import Mathlib
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Definitions.hex_88.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_VanishingIdealConePrimeHomogeneous
import Definitions.hex_53.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsHomogenisation
import Definitions.hex_17.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HilbEqFinrankQuotPiece
import Definitions.hex_87.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_EqOfValHomEq
import Definitions.hex_12.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsIntegralOfIsAbelianSchemeField
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_23.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PullChartIsLB
import Definitions.hex_23.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsVVGenOfIsThetaFamily
import Definitions.hex_4d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsIndepSections
import Definitions.hex_d3.hex_80.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_DegreeFormsDimensionAbelianConeLe
import Definitions.hex_77.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_MemVanishingIdealOfFormVanishingTorsionStatement
import Definitions.hex_9c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ExistsIsoOfEqualCoordinateConesStatement
import Definitions.hex_0c.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsClosedImmersionOfSpanLinePowerSectionsStatement
import Definitions.hex_fd.hex_65.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_HomogeneousCoordsOfIsValueAtFrameStatement
import Definitions.hex_00.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ThetaFamilyOriginGermOfMultiplicationStatement
import Definitions.hex_c0.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_LbIsoPullOfHomPreservingCoordinatesStatement
import Definitions.hex_8f.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ThetaPtSupportMeetsEveryCosetStatement
import Definitions.hex_70.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_LevelBasisEqOfSameThetaPtStatement
import Definitions.hex_f2.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ExistsLevelThetaPtOfPolarisedIsoStatement
import Definitions.hex_20.hex_db.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ThetaPointDeterminesPolarisedLevel
import Theorems.hex_10.hex_8b.Thm_GlobalTheory_ThetaDet_cone_subset
import Theorems.hex_7a.hex_f4.Thm_GlobalTheory_ThetaDet_levelPoint_zero
import Theorems.hex_be.hex_00.Thm_GlobalTheory_ThetaDet_levelPoint_single
import Theorems.hex_5b.hex_11.Thm_GlobalTheory_ThetaDet_exists_embedding
import Theorems.hex_f8.hex_0c.Thm_GlobalTheory_T_exists_iso_of_equal_coordinateCones
import Theorems.hex_24.hex_31.Thm_GlobalTheory_T_exists_level_thetaPt_of_polarisedIso
import Theorems.hex_a2.hex_0b.Thm_GlobalTheory_T_lbIso_pull_of_hom_preserving_coordinates
import Theorems.hex_0b.hex_8f.Thm_GlobalTheory_T_levelBasis_eq_of_same_thetaPt
import Theorems.hex_37.hex_0b.Thm_GlobalTheory_T_thetaPt_support_meets_every_coset
import Theorems.hex_bd.hex_3c.Thm_GlobalTheory_ZH_ImmSep_eq_of_crd_eq
import Theorems.hex_fd.hex_e1.Thm_GlobalTheory_isLB_lbPow
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_9d.hex_28.Thm_GlobalTheory_polAV_isIntegral_of_isAlgClosed
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_2a.hex_ca.Thm_GlobalTheory_theta_coordinates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ZH
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory
open ThetaDet
namespace GlobalTheory
theorem _root_.solution : Out.Laws → ThetaPtDeterminesSt := by
  intro h g n k j N N' hn hodd hk hN hN' hb K _ _ hn0 P P' hg hg' ze lev lev' v hv hv'
  haveI := P.isAb
  haveI := P'.isAb
  haveI : IsProper P.A.hom := IsAbelianScheme.proper
  haveI : IsProper P'.A.hom := IsAbelianScheme.proper
  haveI : AlgebraicGeometry.IsIntegral P.A.left := polAV_isIntegral_of_isAlgClosed K P
  haveI : AlgebraicGeometry.IsIntegral P'.A.left := polAV_isIntegral_of_isAlgClosed K P'
  have hN'' : N' = n ^ j * n ^ k * n ^ k := by rw [hN', hN]; ring
  have hn3 : 3 ≤ n := by
    have h2 := hn.two_le
    have hne : n ≠ 2 := by
      rintro rfl
      exact (by decide : ¬ Odd 2) hodd
    omega
  have h4 : 4 ≤ N := by
    have h1 : 3 ≤ n ^ k := le_trans hn3 (Nat.le_self_pow (by omega) n)
    rw [hN]
    nlinarith
  have hK : ((N' : ℕ) : K) ≠ 0 := by
    rw [hN'']
    push_cast
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hn0) (pow_ne_zero _ hn0)) (pow_ne_zero _ hn0)
  have hN'0 : N' ≠ 0 := by
    rintro h0
    rw [h0, Nat.cast_zero] at hK
    exact hK rfl
  haveI : NeZero (N' ^ 2) := ⟨pow_ne_zero 2 hN'0⟩
  have hoddN' : Odd N' := hv.1
  obtain ⟨s, θ, hs, hcrd, hθ, hass⟩ := ThetaDet.exists_embedding h hN hN'' h4 hK P hg lev hv
  obtain ⟨s', θ', hs', hcrd', hθ', hass'⟩ := ThetaDet.exists_embedding h hN hN'' h4 hK P' hg' lev' hv'
  have hcone1 : cone P'.A.hom _ s' ⊆ cone P.A.hom _ s := by
    refine ThetaDet.cone_subset h P P' hg hg' h4 hK hb hs hs' ?_
    intro x hx
    obtain ⟨c, rfl⟩ := ((theta_coordinates h g (n ^ k) (n ^ j * n ^ k) N N' hN hN'').2 K hoddN' hK P' hg' ze
      lev').2.1 x |>.1 hx
    exact ⟨_, hcrd' c, _, Over.w _, hcrd c⟩
  have hcone2 : cone P.A.hom _ s ⊆ cone P'.A.hom _ s' := by
    refine ThetaDet.cone_subset h P' P hg' hg h4 hK hb hs' hs ?_
    intro x hx
    obtain ⟨c, rfl⟩ := ((theta_coordinates h g (n ^ k) (n ^ j * n ^ k) N N' hN hN'').2 K hoddN' hK P hg ze
      lev).2.1 x |>.1 hx
    exact ⟨_, hcrd c, _, Over.w _, hcrd' c⟩
  obtain ⟨φ, hφ⟩ := T.exists_iso_of_equal_coordinateCones K P.A P'.A (lbPow P.L N) (lbPow P'.L N) _ s s' (isLB_lbPow P.isLB N)
    (isLB_lbPow P'.isLB N) hs hs' (Set.Subset.antisymm hcone2 hcone1)
  have heq : ∀ c, (levelPoint lev hg c ^ N') ≫ φ.hom = levelPoint lev' hg' c ^ N' := by
    intro c
    apply Over.OverMorphism.ext
    rw [Over.comp_left]
    exact ZH.ImmSep.eq_of_crd_eq K P'.A.left P'.A.hom (lbPow P'.L N) _ s' Set.univ (isLB_lbPow P'.isLB N) hs' K
      _ _ _ (by rw [Category.assoc, Over.w φ.hom, Over.w, Over.w]) (hφ K _ _ (hcrd c)) (hcrd' c)
  have hη : η ≫ φ.hom = η := by
    have h0 := heq 0
    rw [ThetaDet.levelPoint_zero, ThetaDet.levelPoint_zero, one_pow, one_pow] at h0
    have e1 : (1 : Out.baseOver (Sp K) ⟶ P.A) = η := Over.OverMorphism.ext rfl
    have e2 : (1 : Out.baseOver (Sp K) ⟶ P'.A) = η := Over.OverMorphism.ext rfl
    rw [e1, e2] at h0
    exact h0
  haveI hmon : IsMonHom φ.hom := h.rigidity (Sp K) P.A P'.A P.isAb P'.isAb φ.hom hη
  have hLBiso := T.lbIso_pull_of_hom_preserving_coordinates h K P P' N (n ^ k) _ s s' 0 θ θ' φ.hom
    (Nat.one_le_iff_ne_zero.2 (pow_ne_zero _ (by omega))) hmon
    (by simpa only [Set.mem_univ, iSup_pos] using hs.1) (fun F _ y w hw => hφ F y w hw) hθ hass hass'
  have hpol : IsPolIso P P' φ := ⟨hmon, hLBiso⟩
  obtain ⟨lev'', hb'', hv''⟩ := T.exists_level_thetaPt_of_polarisedIso h g N' K P P' hg hg' φ hpol ze lev' v hv'
  have hnv := T.thetaPt_support_meets_every_coset h g n N' hn.two_le (by rw [hN'']; exact Dvd.dvd.mul_left (pow_dvd_pow n hk) _) K P hg ze
    lev v hv
  have hpowN : N' = n ^ (j + 2 * k) := by rw [hN'']; ring
  have hpw : ∀ i, levelBasis lev hg i ^ N' = levelBasis lev'' hg i ^ N' := by
    intro i
    apply (cancel_mono φ.hom).1
    rw [pow_comp, pow_comp, hb'' i, ← pow_comp, ← ThetaDet.levelPoint_single lev hg i, heq,
      ThetaDet.levelPoint_single]
  refine ⟨φ, hpol, fun i => ?_⟩
  rw [T.levelBasis_eq_of_same_thetaPt h g n (j + 2 * k) N' hodd hpowN K P hg ze lev lev'' v hv hv'' hpw hnv i, hb'' i]
end GlobalTheory
