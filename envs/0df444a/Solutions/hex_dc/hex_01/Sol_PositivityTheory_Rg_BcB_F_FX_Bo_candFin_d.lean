-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.FX.Bo.candFin_d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T01:26:56.454519+00:00
-- url     : https://prove2.me/submissions/442e1ae3-0f91-4e53-a2fe-6dfff0b21ba8

import Definitions.hex_fe.hex_07.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_StrictJoinCandidates_IntertwiningCandidates_FinReps
import Definitions.hex_dd.hex_25.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_StrictJoinCandidates_IntertwiningCandidates_PreEquivSymm
import Theorems.hex_72.hex_a7.Thm_PositivityTheory_Rg_BcB_F_FX_Bo_preEquiv_symm
import Theorems.hex_28.hex_5e.Thm_PositivityTheory_Rg_BcB_F_FX_Bo_rl_levels
import Theorems.hex_73.hex_4f.Thm_PositivityTheory_Rg_BcB_F_FX_Bo_rl_ktypes
import Theorems.hex_95.hex_7e.Thm_PositivityTheory_Rg_BcB_F_FX_Bo_ub_fin
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_e5.hex_19.Thm_GroundTheory_Automorphic_HermitianForm_Isometric_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_8c.hex_71.Thm_PositivityTheory_Rg_BcB_F_FX_Bo_He2_candB
import Theorems.hex_29.hex_a2.Thm_PositivityTheory_Rg_BcB_F_LemDd_cand_sum
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT PositivityTheory.Rg.BcB.F.F5 PositivityTheory.Rg.BcB.F.Tail PositivityTheory.Rg.BcB.SpectralAccumulation
open scoped Classical
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.FX PositivityTheory.Rg.BcB.F.FX.Bo
open PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.RS PositivityTheory.Rg.BcB.CG
set_option maxHeartbeats 4000000
namespace PositivityTheory.Rg.BcB.F.FX.Bo
theorem _root_.solution (hJ : JEigFin) (hFS : FinStrict) (hEq : StrictEqv) (hSP : StrictPre) (hSPr : StrictProd)
    (hSJ : StrictJoin) (hCP : CandParts) (hII : IsoInv) (hAd : AdmProd)
    {hR : Rd.ReadLimit} {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {π : Submodule ℂ (UA E n → ℂ)}
    {S : Finset (Pl E)} (F₀ : Frame0 hR π S) (T' : Finset (Pl E)) (d : LocData E n)
    (hO : ∀ i : F₀.C.ι, IsOpen (lev₁ F₀.Sec d (F₀.C.a i) : Set (GL (Fin (F₀.C.a i)) (Af E))) ∧
      IsOpen (lev₂ F₀.Sec d (F₀.C.a i) : Set (GL (Fin (n - F₀.C.a i)) (Af E)))) :
    ClauseA F₀ T' d ∧ He2.ClauseB F₀ d ∧ ClauseC F₀ T' d := by
  have hLA : ∀ i : F₀.C.ι, Levels E (rlΘ₁ hR E _ _ (F₀.A i).Ma (F₀.A i).Mb (lev₁ F₀.Sec d (F₀.C.a i)) (lev₂ F₀.Sec d (F₀.C.a i))) ∧
      Levels E (rlΘ₂ hR E _ _ (F₀.A i).Ma (F₀.A i).Mb (lev₁ F₀.Sec d (F₀.C.a i)) (lev₂ F₀.Sec d (F₀.C.a i))) := fun i =>
    rl_levels hR E _ _ _ _ _ _ (hO i).1 (hO i).2
  have hKA : ∀ i : F₀.C.ι, KTypes E (rlΩ₁ hR E (F₀.C.a i) (n - F₀.C.a i) (F₀.A i).Ma (F₀.A i).Mb) ∧
      KTypes E (rlΩ₂ hR E (F₀.C.a i) (n - F₀.C.a i) (F₀.A i).Ma (F₀.A i).Mb) := fun i => rl_ktypes hR E _ _ _ _
  choose kA PA hPA using fun i : F₀.C.ι => hFS E (F₀.C.a i) _ _ (hLA i).1 (hKA i).1 (mOf (F₀.A i).χa)
  choose kB PB hPB using fun i : F₀.C.ι => hFS E (n - F₀.C.a i) _ _ (hLA i).2 (hKA i).2 (mOf (F₀.A i).χb)

  have hcls : ∀ i s₁ s₂ Pa Pb D, F₀.Cand d i s₁ s₂ Pa Pb D → (∃ ja, Strict Pa (PA i ja)) ∧ ∃ jb, Strict Pb (PB i jb) := by
    intro i s₁ s₂ Pa Pb D hc
    have hp := hCP hR E n π S F₀ d i s₁ s₂ Pa Pb D hc
    have hm := LemDd.cand_sum hc
    exact ⟨hPA i Pa hp.1 hm.1, hPB i Pb hp.2 hm.2⟩
  have hunif : ∀ w, ordL ((F₀.d₀.ϖ w : (w.adicCompletion E)ˣ) : w.adicCompletion E) = 1 := fun w => (F₀.unif w).1.1
  choose Z mZ hZ using fun (i : F₀.C.ι) (w : Pl E) (ja : Fin (kA i)) (jb : Fin (kB i)) =>
    hJ E _ _ (PA i ja) (PB i jb) w (F₀.d₀.ϖ w) (hunif w)
  obtain ⟨m₀, hub⟩ := ub_fin (κ := fun i => Fin (kA i) × Fin (kB i)) T' (fun i k w => mZ i w k.1 k.2)
  refine ⟨fun i w => ⟨⋃ ja, ⋃ jb, Z i w ja jb, Set.finite_iUnion fun ja => Set.finite_iUnion fun jb => (hZ i w ja jb).1,
    fun s₁ s₂ Pa Pb D hc _ ξa ξb hj => ?_⟩, fun w hw => ?_, ⟨m₀,
    fun i s₁ s₂ Pa Pb D hc w hw => ?_⟩⟩
  · obtain ⟨⟨ja, ha⟩, ⟨jb, hb⟩⟩ := hcls i s₁ s₂ Pa Pb D hc
    have := ((hZ i w ja jb).2 Pa Pb (preEquiv_symm (hSP E _ _ _ ha)) (preEquiv_symm (hSP E _ _ _ hb))).2 ξa ξb hj
    exact Set.mem_iUnion.2 ⟨ja, Set.mem_iUnion.2 ⟨jb, this⟩⟩
  · exact He2.candB hEq hSPr hSJ hII hAd F₀ d kA kB PA PB hcls w hw
  · obtain ⟨⟨ja, ha⟩, ⟨jb, hb⟩⟩ := hcls i s₁ s₂ Pa Pb D hc
    have h1 := ((hZ i w ja jb).2 Pa Pb (preEquiv_symm (hSP E _ _ _ ha)) (preEquiv_symm (hSP E _ _ _ hb))).1
    exact h1.trans (hub i (ja, jb) w hw)
end PositivityTheory.Rg.BcB.F.FX.Bo
