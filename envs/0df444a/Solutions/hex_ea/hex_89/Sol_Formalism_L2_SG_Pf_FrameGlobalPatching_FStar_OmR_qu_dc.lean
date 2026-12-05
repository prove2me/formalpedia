-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.OmR.qu_dc
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:36:02.49856+00:00
-- url     : https://prove2.me/submissions/049b67b4-69f2-4382-8943-498b12bc72b1

import Mathlib
import Definitions.hex_a8.hex_09.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarOmPart
import Definitions.hex_8a.hex_7a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarNMove
import Definitions.hex_e6.hex_a9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarOmRepPf
import Theorems.hex_54.hex_1b.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_NMoveP_hT_f_X
import Theorems.hex_82.hex_5f.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_OmR_nl_orth
import Theorems.hex_6a.hex_28.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_OmR_nl_symm_orth
import Theorems.hex_fc.hex_39.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_OmR_orthX_of_f
import Theorems.hex_a9.hex_71.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_OmR_sp_dc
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
theorem solution {F₁ F₂ : LFlag S r T'} (h : DCRel Λ F F₁ F₂) : QU F F₁ ↔ QU F F₂ := by
  obtain ⟨n, hn, m, hm, hf, -⟩ := h
  have hsp := sp_dc hm hf
  constructor
  · intro hq d hd h0
    have ho : d ∈ orth S (Xsp F) := orthX_of_f F.fl h0
    have ho' := nl_symm_orth hn ho
    have hdd := nl_orth hn ho'
    rw [LinearEquiv.apply_symm_apply] at hdd
    rw [hsp, Submodule.mem_map_equiv] at hd
    have : n.symm d = 0 := hq _ hd fun a => by
      have e : n.symm d = d - (d - n.symm d) := by abel
      rw [e, map_sub, NMoveP.hT_f_X F.fl a hdd, sub_zero, h0]
    simpa using congrArg n this
  · intro hq d hd h0
    have ho : d ∈ orth S (Xsp F) := orthX_of_f F.fl h0
    have hdd := nl_orth hn ho
    have hnd : n d ∈ Submodule.span E (Set.range F₂.fl.fvec) := by
      rw [hsp, Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]; exact hd
    have : n d = 0 := hq _ hnd fun a => by
      have e : n d = d + (n d - d) := by abel
      rw [e, map_add, NMoveP.hT_f_X F.fl a hdd, add_zero, h0]
    simpa using this
