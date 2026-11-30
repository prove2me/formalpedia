-- Prove2me | solution 1 for GlobalTheory.ValZeroSection.exists_ratio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T06:34:11.028351+00:00
-- url     : https://prove2.me/submissions/411f7c03-ad4d-4df9-bd74-40697d2eb254

import Mathlib
import Definitions.hex_c0.hex_9b.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegXInst
import Definitions.hex_c1.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveLocInst
import Definitions.hex_d5.hex_a9.Def_Formalism_LocalToGlobal_ProjectiveLattices_LocRingPf
import Definitions.hex_f2.hex_4a.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieInst
import Definitions.hex_8c.hex_87.Def_Formalism_LocalToGlobal_ProjectiveLattices_RealPtPf
import Definitions.hex_47.hex_ab.Def_Formalism_LocalToGlobal_ProjectiveLattices_ESecPfA
import Definitions.hex_b7.hex_14.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveSec
import Definitions.hex_d3.hex_17.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_FinitePtsOfCurve
import Definitions.hex_2a.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ValuationLifting_RApprox
import Definitions.hex_e0.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_GenericSectionPointsInequivalentValuations
import Definitions.hex_98.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CurveSectionStatement
import Theorems.hex_dc.hex_49.Thm_GlobalTheory_ValZeroSection_glue_ratios
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_f9.hex_6b.Thm_Formalism_L2_Pj_esec_evC_aeval
import Theorems.hex_1e.hex_14.Thm_Formalism_L2_Pj_esec_hom_mem
import Theorems.hex_b7.hex_f5.Thm_Formalism_L2_Pj_esec_mem_mulL
import Theorems.hex_70.hex_49.Thm_Formalism_L2_Pj_evCAlg_apply
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped WithZero
open GlobalTheory GlobalTheory.ValZeroSection
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
namespace GlobalTheory.ValZeroSection
theorem _root_.solution {D : D7} {T : Top D} (h : LawsP T) {j : ℕ} (hj : InR D j) (hG : GenFrEx (T.Q.Xo j) T.Q.c)
    (hT : GenFromTest (T.Q.Xo j) T.Q.c hG) {ka wL wF : WeightFamilies.Wt D j} (G : GlobalFamilyData (recPlus h j hj) ka wL wF)
    (hC : CompSplitSt h j hG) (hB : BIRSt h j hj hG G) (S : Finset (Comp (T.Q.Xo j) T.Q.c))
    (hS : ∀ Z ∈ S, ∃ i, evC hG Z ((G.w i : (recB h.toLawsCore).Cusp j wL) : T.R j) ≠ 0)
    (a : ∀ Z : Comp (T.Q.Xo j) T.Q.c, Om Z) :
    ∃ k, ∃ p q : (recB h.toLawsCore).Cusp j (addL (wt0 D j) wL (k + 1)), ∀ Z ∈ S,
      evC hG Z ((q : (recB h.toLawsCore).Cusp j _) : T.R j) ≠ 0 ∧
      evC hG Z ((p : (recB h.toLawsCore).Cusp j _) : T.R j) =
        a Z * evC hG Z ((q : (recB h.toLawsCore).Cusp j _) : T.R j) := by
  have hw1 : ∀ i, ((G.w i : (recB h.toLawsCore).Cusp j wL) : T.R j) ∈ cutR T.C j (addL (wt0 D j) wL 1) := by
    intro i
    rw [add_zero_weight_one_eq]
    exact (G.w i).2
  obtain ⟨k, p, hp, q, hq, hpq⟩ := glue_ratios (R := T.R j) (fun Z : Comp (T.Q.Xo j) T.Q.c => Om Z)
    (fun Z => (evCAlg hG hT Z).toRingHom) (fun k => (cutR T.C j (addL (wt0 D j) wL k)).toAddSubgroup) S a
    (fun k f g hf hg => esec_mem_mulL h hj hf hg)
    (fun Z hZ => by
      obtain ⟨i, hi⟩ := hS Z hZ
      exact ⟨_, hw1 i, fun h0 => hi ((evCAlg_apply hG hT Z _).symm.trans h0)⟩)
    (fun Z k g hg => by
      obtain ⟨g', h1, h2⟩ := hC Z (addL (wt0 D j) wL k) ⟨g, hg⟩
      refine ⟨(g' : T.R j), g'.2, ?_, fun Z' hZ' => ?_⟩
      · exact (evCAlg_apply hG hT Z _).trans (h1.trans (evCAlg_apply hG hT Z _).symm)
      · exact (evCAlg_apply hG hT Z' _).trans (h2 Z' hZ'))
    (fun Z hZ => by
      obtain ⟨i, hi⟩ := hS Z hZ
      obtain ⟨k, g, Pw, hP, hne, he⟩ := hB Z (a Z)
      have hg : (g : T.R j) ∈ cutR T.C j (addL (wt0 D j) wL k) := by
        rw [addL, zero_weight_add]
        exact g.2
      have hq := esec_hom_mem h hj (fun i => ((G.w i : (recB h.toLawsCore).Cusp j wL) : T.R j))
        (fun i => (G.w i).2) (Pw * MvPolynomial.X i) (hP.mul (MvPolynomial.isHomogeneous_X _ i))
      have hv := (evCAlg_apply hG hT Z _).trans (esec_evC_aeval h hj hG hT Z
        (fun i => ((G.w i : (recB h.toLawsCore).Cusp j wL) : T.R j)) (Pw * MvPolynomial.X i))
      rw [map_mul (MvPolynomial.aeval fun i => evC hG Z _), MvPolynomial.aeval_X] at hv
      refine ⟨k + 1, _, esec_mem_mulL h hj hg (hw1 i), _, hq, ?_, ?_⟩
      · exact fun h0 => mul_ne_zero hne hi (hv.symm.trans h0)
      · refine Eq.trans ?_ (congrArg (fun t => a Z * t) hv).symm
        refine (map_mul (evCAlg hG hT Z) _ _).trans ?_
        rw [evCAlg_apply, evCAlg_apply, ← mul_assoc, he])
  refine ⟨k, ⟨p, hp⟩, ⟨q, hq⟩, fun Z hZ => ?_⟩
  obtain ⟨h1, h2⟩ := hpq Z hZ
  refine ⟨fun h0 => h1 ((evCAlg_apply hG hT Z _).trans h0), ?_⟩
  refine (evCAlg_apply hG hT Z _).symm.trans (h2.trans ?_)
  exact congrArg (fun t => a Z * t) (evCAlg_apply hG hT Z _)
end GlobalTheory.ValZeroSection
