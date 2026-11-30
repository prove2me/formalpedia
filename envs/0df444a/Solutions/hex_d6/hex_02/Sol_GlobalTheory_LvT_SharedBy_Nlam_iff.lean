-- Prove2me | solution 1 for GlobalTheory.LvT.SharedBy.Nlam_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:33:18.269347+00:00
-- url     : https://prove2.me/submissions/9282f5cf-91d0-4377-8f15-16681f9e81c7

import Mathlib
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_b6.hex_ab.Def_Formalism_LocalRingCardinality_DataKerP
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_d2.hex_74.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LevelChainSharpColumnValuationOwnChainIff
import Theorems.hex_c7.hex_a7.Thm_GlobalTheory_LvT_emb_mem_Fi
import Theorems.hex_bc.hex_55.Thm_GlobalTheory_LvT_SharedBy_Sram_iff
import Theorems.hex_d8.hex_8e.Thm_GlobalTheory_LvT_SharedBy_expT_eq
import Theorems.hex_4d.hex_06.Thm_GlobalTheory_LvT_SharedBy_Uprod_pow_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT
open Formalism.BasicNotions Classical NumberField
open Formalism.MainNotions.product_first_zeroth_parts (Ow tops wsum ten blk nfAll CSpan IntSpan Nm_succ wSh cTw)
variable {D : D7} {u : D.what₂.Word} (X : Ch D u)
variable {X}
open GlobalTheory.LvT.SharedBy
variable {Y : Ch D u} {e : Fn X 0 ≃ₗ[ℂ] Fn Y 0} {eL : Vl X 0 ≃ₗ[D.what₂.LL] Vl Y 0}
  {ev : X.A.vT ≃ Y.A.vT} {eF : ∀ v, X.A.Fv v ≃+* Y.A.Fv (ev v)} (h : SharedBy X Y e eL ev eF)
include h
namespace GlobalTheory.LvT.SharedBy
theorem _root_.solution (hU : UComm X) {w : D.what₂.places.Pl} (hw : OverT X w) (x : Vl X 0) :
    eL x ∈ Nlam Y w ↔ x ∈ Nlam X w := by
  have key : ∀ z : Vl X 0, Y.fm.emb 0 (eL x) = (((Y.A.T : ℂ) ^ expT Y w) • (Uprod Y 0 w) ^ D.R.m) (Y.fm.emb 0 (eL z)) ↔
      X.fm.emb 0 x = (((X.A.T : ℂ) ^ expT X w) • (Uprod X 0 w) ^ D.R.m) (X.fm.emb 0 z) := by
    intro z
    rw [h.emb_eq, h.emb_eq, LinearMap.smul_apply, LinearMap.smul_apply, ← h.Uprod_pow_eq hU hw _ (emb_mem_Fi X 0 z),
      h.T_eq, h.expT_eq hw, ← map_smul, e.injective.eq_iff]
  constructor
  · rintro ⟨y, hy, hh⟩
    obtain ⟨z, rfl⟩ := eL.surjective y
    exact ⟨z, (h.Sram_iff w z).mp hy, (key z).mp hh⟩
  · rintro ⟨z, hz, hh⟩
    exact ⟨eL z, (h.Sram_iff w z).mpr hz, (key z).mpr hh⟩
end GlobalTheory.LvT.SharedBy
