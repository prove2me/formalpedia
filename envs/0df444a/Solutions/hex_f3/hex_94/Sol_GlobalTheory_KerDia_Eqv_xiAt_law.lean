-- Prove2me | solution 1 for GlobalTheory.KerDia.Eqv.xiAt_law
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T03:33:03.028061+00:00
-- url     : https://prove2.me/submissions/f54f6845-32ce-44c9-8d1c-0492c8d2dcdb

import Mathlib
import Definitions.hex_99.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_KmapEq
import Definitions.hex_2e.hex_11.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KmapOfOkOfVecP
import Definitions.hex_7a.hex_75.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ThetaStepDistributionEquivariantRational
import Definitions.hex_94.hex_84.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_XiEntryInvariant
import Definitions.hex_1e.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FirstCoupledKernelEquivariantCosets
import Definitions.hex_a3.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KAtTopEquiv
import Definitions.hex_b9.hex_83.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThetaLocalEquivalence_ThEquivPOf
import Definitions.hex_79.hex_f5.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThetaLocalEquivalence_ThEquivPStepCIff
import Definitions.hex_22.hex_99.Def_Formalism_LocalToGlobal_KernelLattices_ENatEq
import Definitions.hex_73.hex_80.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrdSubConjEqNeg
import Definitions.hex_d7.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GmapToAddSubgroup
import Definitions.hex_72.hex_98.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_RkVolLaHyp
import Definitions.hex_e4.hex_b6.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_RkConj
import Definitions.hex_3c.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PolOfFnOfOne
import Theorems.hex_89.hex_38.Thm_GlobalTheory_KerDia_Eqv_xiOver_law
import Theorems.hex_f0.hex_1d.Thm_Formalism_BranchingDeterminantCap_VacLev_sharp
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_22.hex_6e.Thm_GlobalTheory_CoupledLaw_xiCpl1_law
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_c7.hex_8a.Thm_GlobalTheory_MatLaw_xiEntry_law
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_95.hex_ef.Thm_GlobalTheory_Mem_Col2_Idx_of_get
import Theorems.hex_47.hex_27.Thm_GlobalTheory_Mem_Col2_PtAt_mem_ybSet
import Theorems.hex_0e.hex_b5.Thm_GlobalTheory_Mem_Col2_levGAt_of_le
import Theorems.hex_fb.hex_f6.Thm_GlobalTheory_Mem_Col2_levQAt_of_le
import Theorems.hex_eb.hex_f6.Thm_GlobalTheory_TopLaw_exists_pass
import Theorems.hex_f4.hex_7f.Thm_GlobalTheory_TopLaw_phiT_act
import Theorems.hex_2b.hex_c7.Thm_GlobalTheory_TopStep_tilOk_of_avoid
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
open GlobalTheory GlobalTheory.KerDia GlobalTheory.KerDia.Eqv
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem.Col2 GlobalTheory.TopStep GlobalTheory.TopLaw
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ} {mu : Tup X.F X.E X.K S}
  {cst : LocCst X (rowSG Pr sel mu)} {L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K))} {G : ChGlob X R.m} {m2 : ℕ} {u : Pr.Word}
set_option maxHeartbeats 1000000
namespace GlobalTheory.KerDia.Eqv
theorem _root_.solution (hX : X.Ok) (hPr : Pr.Ok) (hsel : IsSel X sel) (hT : Pr.T u ∈ S) (hg : ∀ k, Pr.g k ∈ S)
    (hL : L.Ok Ch sel mu cst G m2) (hs : cst.sharp = true) {i : ℕ} (hi : i < R.m) (b : Idx sel mu L i) (b' : Idx sel mu L (i + 1))
    (g : (St Ch sel mu cst L u i).G b) (g' : (St Ch sel mu cst L u (i + 1)).G b') (p : (St Ch sel mu cst L u i).D b)
    (p' : (St Ch sel mu cst L u (i + 1)).D b') :
    ∃ (κ : GLQ X.E (R.N i) (rowSG Pr sel mu)) (κ' : GLQ X.E (R.N (i + 1)) (rowSG Pr sel mu)),
      (∀ P, frsF sel mu ((St Ch sel mu cst L u i).act b g p).1.1 P = g.1.1 * (frsF sel mu p.1.1 P * (κ P).1)) ∧
      (∀ P, frsF sel mu ((St Ch sel mu cst L u (i + 1)).act b' g' p').1.1 P = g'.1.1 * (frsF sel mu p'.1.1 P * (κ' P).1)) ∧
      ∀ x, xiAt Ch sel mu cst L u i b b' ((St Ch sel mu cst L u i).act b g p) ((St Ch sel mu cst L u (i + 1)).act b' g' p')
          (g'.1.1.toLinearMap ∘ₗ x ∘ₗ g.1.1.symm.toLinearMap) *
        ∏ P : rowSG Pr sel mu, (rhoS Ch sel mu i P ((LinearEquiv.det (κ P).1 : X.Eˣ) : X.E) *
          rhoT Ch sel mu i P ((LinearEquiv.det (κ' P).1 : X.Eˣ) : X.E)) =
        (((St Ch sel mu cst L u (i + 1)).chr b' g' * ((St Ch sel mu cst L u i).chr b g)⁻¹ : X.Kˣ) : X.K) *
          xiAt Ch sel mu cst L u i b b' p p' x := by
  have hm := hL.hm
  have hd := (tilOk_of_avoid (mu := mu) hPr hsel u ⟨hT, hg⟩).2.2
  obtain ⟨κ, a, hκ, ha, ea⟩ := exists_pass hd g p.1.1
  obtain ⟨κ', a', hκ', ha', ea'⟩ := exists_pass hd g' p'.1.1
  refine ⟨κ⁻¹, κ'⁻¹, hκ, hκ', fun x => ?_⟩
  have e1 : (St Ch sel mu cst L u i).chr b g = ∏ P, a P := ea.symm
  have e2 : (St Ch sel mu cst L u (i + 1)).chr b' g' = ∏ P, a' P := ea'.symm
  rw [e1, e2]
  obtain ⟨al, rfl⟩ : ∃ al, b = Idx.of al hi := ⟨_, (Idx.of_get b hi _).symm⟩
  rcases lt_trichotomy (i + 2) R.m with h | h | h
  · obtain ⟨be, rfl⟩ : ∃ be, b' = Idx.of be (by omega) := ⟨_, (Idx.of_get b' (by omega) _).symm⟩
    rw [xiAt_entry Ch sel mu cst L h rfl rfl, xiAt_entry Ch sel mu cst L h rfl rfl]
    exact MatLaw.xiEntry_law hX hPr hsel hL (by omega) hκ hκ' ha ha' x (phiT_act _ _ _ _ _ _ _)
  · obtain rfl : m2 = i := by omega
    obtain ⟨be, rfl⟩ : ∃ be, b' = Idx.of be (by omega) := ⟨_, (Idx.of_get b' (by omega) _).symm⟩
    rw [xiAt_penultimate_eq_xiCpl1 Ch sel mu cst L h rfl, xiAt_penultimate_eq_xiCpl1 Ch sel mu cst L h rfl]
    have hY := PtAt.mem_ybSet p' h
    exact CoupledLaw.xiCpl1_law hX hPr hL hY (PtAt.mem_ybSet ((St Ch sel mu cst L u (m2 + 1)).act _ g' p') h) hκ hκ' ha ha' x (phiT_act _ _ _ _ _ _ _)
  · obtain rfl : i = m2 + 1 := by omega
    have h1 : m2 + 1 + 1 = R.m := by omega
    rw [xiAt_last Ch sel mu cst L h1, xiAt_last Ch sel mu cst L h1]
    have hY := PtAt.mem_ybSet p h1
    exact xiOver_law hX hPr hsel hL hs h1 al (levGAt_of_le sel mu L _ h1.ge b') (levQAt_of_le sel mu L _ h1.ge b') hY
      (PtAt.mem_ybSet ((St Ch sel mu cst L u (m2 + 1)).act _ g p) h1) hκ hκ' ha ha' x (phiT_act _ _ _ _ _ _ _)
end GlobalTheory.KerDia.Eqv
