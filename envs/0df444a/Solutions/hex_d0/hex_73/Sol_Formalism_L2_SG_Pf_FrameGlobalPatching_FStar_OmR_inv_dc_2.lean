-- Prove2me | solution 2 for Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.OmR.inv_dc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:32:13.532217+00:00
-- url     : https://prove2.me/submissions/75bece0c-a719-487f-b9ba-d0baa99a9b56

import Mathlib
import Definitions.hex_a8.hex_09.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarOmPart
import Definitions.hex_8a.hex_7a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarNMove
import Definitions.hex_e6.hex_a9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarOmRepPf
import Theorems.hex_23.hex_e2.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_OmR_om_orthX
import Theorems.hex_82.hex_5f.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_OmR_nl_orth
import Theorems.hex_6a.hex_28.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_OmR_nl_symm_orth
import Theorems.hex_a9.hex_71.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_OmR_sp_dc
import Theorems.hex_54.hex_1b.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_NMoveP_hT_f_X
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_71.hex_89.Thm_PI_UnitaryGroupMassFormula_ScalRelRepFree_nl_orth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut
  Formalism.L2.SG.LsDatumB Formalism.L2.SG.TermLoc Formalism.L2.SG.Pf.PCount Formalism.L2.SG.Pf.FrameGlobalPatching Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
open OmP
open Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.OmR
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {Λ : Submodule (𝓞 E) S.V} {T T' : E} (F : LFlag S r T)
variable {F}
namespace Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.OmR
theorem _root_.solution {Ωγ : S.V} {F₁ F₂ : LFlag S r T'} (h : DCRel Λ F F₁ F₂) : Inv F Ωγ F₁ ↔ Inv F Ωγ F₂ := by
  obtain ⟨n, hn, m, hm, hf, -⟩ := h
  have hsp := sp_dc hm hf
  constructor
  · rintro ⟨v, hv, hvγ⟩
    have hd := nl_orth hn (om_orthX hv)
    refine ⟨n v, ⟨?_, fun a => ?_⟩, ?_⟩
    · rw [hsp, Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]; exact hv.1
    · have e : n v = v + (n v - v) := by abel
      rw [e, map_add, NMoveP.hT_f_X F.fl a hd, add_zero, hv.2]
    · have e : n v - Ωγ = (n v - v) + (v - Ωγ) := by abel
      rw [e]; exact Submodule.add_mem _ hd hvγ
  · rintro ⟨v, hv, hvγ⟩
    have ho := nl_symm_orth hn (om_orthX hv)
    have hd := nl_orth hn ho
    rw [LinearEquiv.apply_symm_apply] at hd
    refine ⟨n.symm v, ⟨?_, fun a => ?_⟩, ?_⟩
    · have h1 := hv.1
      rw [hsp, Submodule.mem_map_equiv] at h1
      exact h1
    · have e : n.symm v = v - (v - n.symm v) := by abel
      rw [e, map_sub, NMoveP.hT_f_X F.fl a hd, sub_zero, hv.2]
    · have e : n.symm v - Ωγ = (v - Ωγ) - (v - n.symm v) := by abel
      rw [e]; exact Submodule.sub_mem _ hvγ hd
end Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.OmR
