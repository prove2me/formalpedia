-- Prove2me | solution 1 for GlobalTheory.KerStab.xiAt_stab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T03:40:49.130267+00:00
-- url     : https://prove2.me/submissions/36603077-5341-494a-97a8-6d4fe6279200

import Mathlib
import Definitions.hex_95.hex_62.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_OffSmall
import Definitions.hex_78.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsTwIffCanonEq
import Definitions.hex_6d.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_HermitianCodeWordWeilElementMemQuadraticField
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_TrueWtAddSSNonneg
import Definitions.hex_99.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_KmapEq
import Definitions.hex_09.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_KmapMemValCTrue
import Definitions.hex_13.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsPrimesOk
import Definitions.hex_73.hex_80.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrdSubConjEqNeg
import Definitions.hex_94.hex_84.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_XiEntryInvariant
import Definitions.hex_1e.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FirstCoupledKernelEquivariantCosets
import Definitions.hex_a3.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KAtTopEquiv
import Definitions.hex_a1.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DifferentiableSumU
import Definitions.hex_a9.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PairKernelTermTargetStabiliserLaw
import Definitions.hex_97.hex_71.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PairKernelLawOfFiniteDatumLaw
import Definitions.hex_70.hex_22.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ColumnFieldRamificationIdxInEqOne
import Definitions.hex_6d.hex_35.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemberBadPrimesNoConjugatePair
import Definitions.hex_5b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DetUnitaryStabiliserSelfDualLatticeNormOne
import Definitions.hex_7f.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StabilizerFormValueStep
import Theorems.hex_a5.hex_24.Thm_GlobalTheory_KerStab_factor_of_fix
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_f0.hex_1d.Thm_Formalism_BranchingDeterminantCap_VacLev_sharp
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_94.hex_ac.Thm_Formalism_L2_Th1_B_Jets_key
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_22.hex_6e.Thm_GlobalTheory_CoupledLaw_xiCpl1_law
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_c7.hex_8a.Thm_GlobalTheory_MatLaw_xiEntry_law
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_95.hex_ef.Thm_GlobalTheory_Mem_Col2_Idx_of_get
import Theorems.hex_47.hex_27.Thm_GlobalTheory_Mem_Col2_PtAt_mem_ybSet
import Theorems.hex_0e.hex_b5.Thm_GlobalTheory_Mem_Col2_levGAt_of_le
import Theorems.hex_fb.hex_f6.Thm_GlobalTheory_Mem_Col2_levQAt_of_le
import Theorems.hex_7c.hex_34.Thm_GlobalTheory_Mem_Col2_topLev_levG_m_eq
import Theorems.hex_96.hex_92.Thm_GlobalTheory_Mem_Col2_topLev_levQ_m_eq
import Theorems.hex_1e.hex_b6.Thm_GlobalTheory_Mem_Col2_xiOver_rfl
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_03.hex_fd.Thm_GlobalTheory_ThetaMove_Dom_trans
import Theorems.hex_f4.hex_7f.Thm_GlobalTheory_TopLaw_phiT_act
import Theorems.hex_2c.hex_1a.Thm_GlobalTheory_TopLaw_xiTop_law
import Theorems.hex_2b.hex_c7.Thm_GlobalTheory_TopStep_tilOk_of_avoid
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_8e.hex_e6.Thm_PI_KerTens_W_key
import Theorems.hex_9a.hex_1f.Thm_PI_TwoDivisibility_key
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KerStab
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.TopStep GlobalTheory.TopLaw GlobalTheory.Mem.Col2
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ} {mu : Tup X.F X.E X.K S}
  {cst : LocCst X (rowSG Pr sel mu)} {L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K))} {G : ChGlob X R.m} {m2 : ℕ} {u : Pr.Word}
namespace GlobalTheory.KerStab
theorem _root_.solution (hX : X.Ok) (hPr : Pr.Ok) (hsel : IsSel X sel) (hS : Pr.T u ∈ S ∧ ∀ i, Pr.g i ∈ S)
    (hL : L.Ok Ch sel mu cst G m2) (hs : cst.sharp = true) {i : ℕ} (hi : i < R.m) (b : Idx sel mu L i) (b' : Idx sel mu L (i + 1))
    (p : PtAt R sel mu cst u i) (p' : PtAt R sel mu cst u (i + 1))
    (g : FrmG (levGAt sel mu L (topLev Ch sel mu cst (rPsymF (R := R) Ch)) (i + 1) b')
      (levQAt sel mu L (topLev Ch sel mu cst (rPsymF (R := R) Ch)) (i + 1) b'))
    (h1 : g • p'.1.1 = p'.1.1) (h2 : (fun v => g.1.1 v) '' p'.1.2 = p'.1.2) (x : HomE X.E (R.N i) (R.N (i + 1))) :
    xiAt Ch sel mu cst L u i b b' p p' (g.1.1.toLinearMap ∘ₗ x) *
        ∏ P : rowSG Pr sel mu, muAt Ch sel mu cst i P ((LinearEquiv.det g.1.1 : X.Eˣ) : X.E) =
      (((levGAt sel mu L (topLev Ch sel mu cst (rPsymF (R := R) Ch)) (i + 1) b').chr g.2.1 *
        (levQAt sel mu L (topLev Ch sel mu cst (rPsymF (R := R) Ch)) (i + 1) b').chr g.2.2 : X.Kˣ) : X.K) *
        xiAt Ch sel mu cst L u i b b' p p' x := by
  have hd := (tilOk_of_avoid (mu := mu) hPr hsel u hS).2.2
  have hm := hL.hm
  have e0 : phiT X.K p.1.1.deco.1 p'.1.1.deco.1 (g.1.1.toLinearMap ∘ₗ x ∘ₗ (1 : UF X.E (R.N i)).1.symm.toLinearMap) =
      phiT X.K p.1.1.deco.1 p'.1.1.deco.1 x :=
    (congrArg₂ (fun (q : ChPt (R := R) sel mu u i) (q' : ChPt (R := R) sel mu u (i + 1)) =>
      phiT X.K q.deco.1 q'.deco.1 (g.1.1.toLinearMap ∘ₗ x ∘ₗ (1 : UF X.E (R.N i)).1.symm.toLinearMap))
      (one_smul (FrmG (levGAt sel mu L (topLev Ch sel mu cst (rPsymF (R := R) Ch)) i b)
        (levQAt sel mu L (topLev Ch sel mu cst (rPsymF (R := R) Ch)) i b)) p.1.1) h1).symm.trans (phiT_act _ _ _ _ _ _ _)
  rcases lt_trichotomy (i + 2) R.m with h | h | h
  · obtain ⟨al, rfl⟩ : ∃ al, b = Idx.of al (by omega) := ⟨_, (Idx.of_get b (by omega) _).symm⟩
    obtain ⟨be, rfl⟩ : ∃ be, b' = Idx.of be (by omega) := ⟨_, (Idx.of_get b' (by omega) _).symm⟩
    obtain ⟨κ, κ', a, a', hκ, hκ', ha, ha', e1, e2⟩ := factor_of_fix (Ch := Ch) (cst := cst) (Λ := L.levG i al) (Θ := L.levQ i al) i hd p.1.1 p'.1.1 g h1
    rw [xiAt_entry Ch sel mu cst L h rfl rfl, ← e1, ← e2]
    exact GlobalTheory.MatLaw.xiEntry_law hX hPr hsel hL (by omega) hκ hκ' ha ha' x e0
  · obtain rfl : m2 = i := by omega
    obtain ⟨al, rfl⟩ : ∃ al, b = Idx.of al (by omega) := ⟨_, (Idx.of_get b (by omega) _).symm⟩
    obtain ⟨be, rfl⟩ : ∃ be, b' = Idx.of be (by omega) := ⟨_, (Idx.of_get b' (by omega) _).symm⟩
    obtain ⟨κ, κ', a, a', hκ, hκ', ha, ha', e1, e2⟩ := factor_of_fix (Ch := Ch) (cst := cst) (Λ := L.levG m2 al) (Θ := L.levQ m2 al) m2 hd p.1.1 p'.1.1 g h1
    have hY := PtAt.mem_ybSet p' h
    have key := GlobalTheory.CoupledLaw.xiCpl1_law (b := be) hX hPr hL hY (h2.symm ▸ hY) hκ hκ' ha ha' x e0
    rw [h2] at key
    rw [xiAt_penultimate_eq_xiCpl1 Ch sel mu cst L h rfl, ← e1, ← e2]
    exact key
  · obtain rfl : i = m2 + 1 := by omega
    have hj : m2 + 1 + 1 = R.m := by omega
    have hY := PtAt.mem_ybSet p hj
    obtain ⟨al, rfl⟩ : ∃ al, b = Idx.of al (by omega) := ⟨_, (Idx.of_get b (by omega) _).symm⟩
    rw [xiAt_last Ch sel mu cst L hj]
    have key : ∀ (j : ℕ) (h : j = R.m) {Λ : LevFam X.E X.K (R.N j) Pr.vGs} {Θ : LevQFam X.E X.K (R.N j) (QE sel (mu : Chr X.F X.E X.K))}
        (_ : Λ = (topLev Ch sel mu cst (rPsymF (R := R) Ch)).levG j) (_ : Θ = (topLev Ch sel mu cst (rPsymF (R := R) Ch)).levQ j)
        (q : ChPt (R := R) sel mu u j) (g : FrmG Λ Θ) (_ : g • q = q) (x : HomE X.E (R.N (m2 + 1)) (R.N j))
        (_ : phiT X.K p.1.1.deco.1 q.deco.1 (g.1.1.toLinearMap ∘ₗ x ∘ₗ (1 : UF X.E (R.N (m2 + 1))).1.symm.toLinearMap) =
          phiT X.K p.1.1.deco.1 q.deco.1 x),
        xiOver Ch sel mu cst m2 h p.1.1 p.1.2 q (g.1.1.toLinearMap ∘ₗ x) *
          ∏ P : rowSG Pr sel mu, muAt Ch sel mu cst (m2 + 1) P ((LinearEquiv.det g.1.1 : X.Eˣ) : X.E) =
        ((Λ.chr g.2.1 * Θ.chr g.2.2 : X.Kˣ) : X.K) * xiOver Ch sel mu cst m2 h p.1.1 p.1.2 q x := by
      rintro _ rfl Λ Θ hΛ hΘ q g h1 x e0
      obtain rfl := hΛ.trans (topLev_levG_m_eq Ch sel mu cst _)
      obtain rfl := hΘ.trans (topLev_levQ_m_eq Ch sel mu cst _)
      obtain ⟨κ, κ', a, a', hκ, hκ', ha, ha', e1, e2⟩ :=
        factor_of_fix (Ch := Ch) (cst := cst) (Λ := L.levG (m2 + 1) al) (Θ := L.levQ (m2 + 1) al) (m2 + 1) hd p.1.1 q g h1
      have hI : (fun v => (1 : UF X.E (R.N (m2 + 1))).1 v) '' p.1.2 = p.1.2 := Set.image_id _
      have key := xiTop_law default hX hPr hsel hL (Or.inr ⟨hs, rfl⟩) hY (hI.symm ▸ hY) hκ hκ' ha ha' x e0
      rw [hI] at key
      rw [xiOver_rfl, ← e1, ← e2]
      exact key
    exact key _ hj (levGAt_of_le sel mu L _ hj.ge b') (levQAt_of_le sel mu L _ hj.ge b') _ g h1 x e0
end GlobalTheory.KerStab
