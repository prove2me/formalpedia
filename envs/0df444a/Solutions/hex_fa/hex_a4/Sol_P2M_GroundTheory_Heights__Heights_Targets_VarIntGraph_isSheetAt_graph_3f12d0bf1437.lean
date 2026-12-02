-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Targets_VarIntGraph_isSheetAt_graph_3f12d0bf1437
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T18:15:47.676166+00:00
-- url     : https://prove2.me/submissions/95bfad67-99a6-4ba1-8c24-5808c150f17b

import Mathlib
import Definitions.hex_ed.hex_b2.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StVarIntGraphInt
import Definitions.hex_8f.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PVarIntAdd
import Definitions.hex_91.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffDominated
import Definitions.hex_88.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PLinearNoetherNormalization
import Definitions.hex_0f.hex_83.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_CovLog
import Definitions.hex_c8.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PVarIntGraph
import Theorems.hex_8c.hex_f0.Thm_P2M_GroundTheory_Heights__Heights_Targets_VarIntGraph_graphProj_mulVec_fce5ab89453a
import Theorems.hex_6a.hex_ad.Thm_P2M_GroundTheory_Heights__Heights_Targets_VarIntGraph_graphProj_mulVec_graphPt_7e3e883c325a
import Theorems.hex_2d.hex_f0.Thm_P2M_GroundTheory_Heights__Heights_Targets_VarIntGraph_differentiable_graphPt_a9934f044891
import Theorems.hex_e0.hex_f1.Thm_P2M_GroundTheory_Heights__Heights_Targets_VarIntGraph_differentiable_init_5cf7291fcd13
import Theorems.hex_3b.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_Targets_graphPt_init_8aea41c255c8
import Theorems.hex_10.hex_02.Thm_P2M_GroundTheory_Heights__Heights_Targets_graphPt_init_of_mem_zeroSet_f2731bcc1047
import Theorems.hex_16.hex_84.Thm_P2M_GroundTheory_Heights__Heights_Targets_graphPt_mem_zeroSet_f6842dd73243
import Theorems.hex_ad.hex_66.Thm_P2M_GroundTheory_Heights__Heights_Targets_init_mem_zeroSet_874e3cb9df4e


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial MeasureTheory Matrix Filter Topology
open GroundTheory.Heights₂.Heights (varInt SmoothNear chartInt chartDens chartAbsDens sheetSum IsSheetAt)
open GroundTheory.Heights₂.Heights.ComplexSets (zeroSet fibre IsFiniteProjection projHom pullback linPoly)
open GroundTheory.Heights₂.Heights.Targets.VarIntGraph
variable {n e : ℕ}
namespace GroundTheory.Heights₂.Heights.Targets.VarIntGraph
theorem _root_.solution {J : Ideal (MvPolynomial (Fin n) ℂ)} {A : Matrix (Fin e) (Fin n) ℂ}
    {p : MvPolynomial (Fin n) ℂ} {x : Fin n → ℂ} {s : (Fin e → ℂ) → Fin n → ℂ} (hs : IsSheetAt J A x s) :
    IsSheetAt (graphIdeal J p) (graphProj A) (graphPt p x) (graphPt p ∘ s) := by
  obtain ⟨U, hU, hxU, hsd, hsx, hsZ, V, hV, hsV⟩ := hs
  refine ⟨U, hU, by rwa [graphProj_mulVec_graphPt], (differentiable_graphPt p).comp_differentiableOn hsd,
    by rw [graphProj_mulVec_graphPt, Function.comp_apply, hsx], fun y hy => ⟨?_, graphPt_mem_zeroSet p (hsZ y hy).2⟩,
    (fun z => Fin.init z) ⁻¹' V, ?_, ?_⟩
  · rw [Function.comp_apply, graphProj_mulVec_graphPt, (hsZ y hy).1]
  · exact differentiable_init.continuous.continuousAt.preimage_mem_nhds (by rwa [graphPt_init])
  · rintro z ⟨hz, hzV⟩ hzU
    rw [graphProj_mulVec] at hzU ⊢
    have h := hsV (Fin.init z) ⟨init_mem_zeroSet p hz, hzV⟩ hzU
    rw [Function.comp_apply, ← h, graphPt_init_of_mem_zeroSet p hz]
end GroundTheory.Heights₂.Heights.Targets.VarIntGraph
