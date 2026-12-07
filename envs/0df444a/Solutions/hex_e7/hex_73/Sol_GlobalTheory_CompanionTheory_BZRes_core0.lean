-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZRes.core0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:18:53.106141+00:00
-- url     : https://prove2.me/submissions/1851f873-6bcd-4b1a-91d4-61025c6bbcb0

import Mathlib
import Definitions.hex_a7.hex_58.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_LeibnizOrders_LeibnizOrd
import Definitions.hex_c7.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EGPgTrueEqLastIff
import Definitions.hex_98.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SectionConstructedFromDoubleCosetStatement
import Definitions.hex_a4.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InducedFunctionFromCompactDataStatement
import Definitions.hex_6c.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactTransversalDoubleCosetStatement
import Definitions.hex_7c.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SupportInducedFunctionClosedStatement
import Definitions.hex_29.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SurjectiveIntertwinerQuotientEquivStatement
import Definitions.hex_e7.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BijectiveIntertwinerSubrepEquivStatement
import Definitions.hex_8c.hex_db.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedDoubleCosetCriterionStatement
import Definitions.hex_85.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenDoubleCosetCriterionStatement
import Definitions.hex_d1.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalSectionClosedCellStatement
import Definitions.hex_f4.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalSectionOpenCellStatement
import Definitions.hex_49.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicClosedStatement
import Definitions.hex_bf.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemHPGIffConjugateParabolicStatement
import Definitions.hex_cc.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedCellInducingCharacterStatement
import Definitions.hex_c0.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenCellInducingCharacterStatement
import Definitions.hex_46.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothParabolicInductionProductStatement
import Definitions.hex_2b.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ResidueSequenceHolds
import Theorems.hex_80.hex_66.Thm_GlobalTheory_CompanionTheory_BZRes_two_orbits
import Theorems.hex_a1.hex_1f.Thm_GlobalTheory_CompanionTheory_BZRes_orbit_cover
import Theorems.hex_bb.hex_3d.Thm_GlobalTheory_CompanionTheory_BZRes_isClosed_orbit
import Theorems.hex_80.hex_7b.Thm_GlobalTheory_CompanionTheory_BZRes_orbits_disjoint
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_e2.hex_0e.Thm_GlobalTheory_LocGL_IsSpeh_tw
import Theorems.hex_aa.hex_97.Thm_GlobalTheory_LocRankBig_nonarchimedeanGroup_GL
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_85.hex_8c.Thm_GlobalTheory_SmGL_JacquetFiniteLength_two
import Theorems.hex_d8.hex_80.Thm_GlobalTheory_SmGL_Stages_iwasawa_two
import Theorems.hex_fb.hex_54.Thm_GlobalTheory_T_closed_cell_inducing_character
import Theorems.hex_5b.hex_da.Thm_GlobalTheory_T_local_section_closed_cell
import Theorems.hex_37.hex_96.Thm_GlobalTheory_T_local_section_open_cell
import Theorems.hex_a5.hex_e8.Thm_GlobalTheory_T_mem_HPG_iff_conjugate_parabolic
import Theorems.hex_cb.hex_c8.Thm_GlobalTheory_T_mirabolic_closed
import Theorems.hex_da.hex_c7.Thm_GlobalTheory_T_open_cell_inducing_character
import Theorems.hex_a3.hex_54.Thm_GlobalTheory_T_smooth_parabolic_induction_product
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib Topology
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZRes
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CompanionTheory.BZRes
theorem _root_.solution (i j : ℕ) (h₀ : (i + 1) + (j + 1) = i + (j + 1) + 1) (h₁ : (i + 1) + j = i + (j + 1))
    {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (π₁ : Representation ℂ (GL (Fin (i + 1)) k) V) (π₂ : Representation ℂ (GL (Fin (j + 1)) k) W)
    (s₁ : IsSmooth π₁) (s₂ : IsSmooth π₂) :
    ∃ S : Subrepresentation ((smInd (parab k (two (stdSum h₀))) (sQ h₀ π₁ π₂)).comp (Mir k (i + (j + 1))).subtype),
      Nonempty ((subQuot S ⊥).Equiv (cInd (HPG k i (j + 1))
        ((extTensor (mtw (gres (⟨V, π₁⟩ : GRep k (i + 1))) (((j + 1 : ℕ) : ℝ) / 2)).ρ
        (GRep.tw (⟨W, π₂⟩ : GRep k (j + 1)) (-((i + 1 : ℕ) : ℝ) / 2)).ρ).comp (pgProj k i (j + 1))))) ∧
      Nonempty ((subQuot ⊤ S).Equiv (cInd (HGPg k h₁)
        ((extTensor (GRep.tw (⟨V, π₁⟩ : GRep k (i + 1)) (((j + 1 : ℕ) : ℝ) / 2)).ρ
        (mtw (gres (⟨W, π₂⟩ : GRep k (j + 1))) (-((i + 1 : ℕ) : ℝ) / 2)).ρ).comp (gpProjg k h₁)))) := by
  haveI := GlobalTheory.LocRankBig.nonarchimedeanGroup_GL (k := k) (i + (j + 1) + 1)
  have ho := (GlobalTheory.SplitFlip.isOpen_KO (k := k) (n := Fin (i + (j + 1) + 1))).mem_nhds (one_mem _)
  have ht : 0 < j + 1 := by omega
  refine two_orbits (Q := parab k (two (stdSum h₀))) (P := Mir k (i + (j + 1))) (w := wGL k h₀)
    (GlobalTheory.T.local_section_closed_cell k h₀ ht) (GlobalTheory.T.local_section_open_cell k h₀) (GlobalTheory.T.mirabolic_closed k _)
    _ GlobalTheory.SplitFlip.isCompact_KO ho
    _ GlobalTheory.SplitFlip.isCompact_KO (fun g => ?_)
    (orbit_cover k h₀ ht) (isClosed_orbit k h₀ ht) (orbits_disjoint k h₀ ht)
    (sQ h₀ π₁ π₂) (GlobalTheory.T.smooth_parabolic_induction_product h₀ _ _ s₁ s₂)
    (HGPg k h₁) (fun p => ?_) _ (tE V W) (GlobalTheory.T.closed_cell_inducing_character h₁ π₁ π₂)
    (HPG k i (j + 1)) (GlobalTheory.T.mem_HPG_iff_conjugate_parabolic k h₀) _ (tE V W) (GlobalTheory.T.open_cell_inducing_character h₀ π₁ π₂)
  · obtain ⟨p, c, hc, e⟩ := GlobalTheory.SmGL.Stages.iwasawa_two (stdSum h₀) g
    exact ⟨p, p.2, c, hc, e⟩
  · rw [one_mul, inv_one, mul_one]
    rfl
end GlobalTheory.CompanionTheory.BZRes
