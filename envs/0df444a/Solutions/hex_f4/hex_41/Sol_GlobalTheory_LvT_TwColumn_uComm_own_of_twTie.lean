-- Prove2me | solution 1 for GlobalTheory.LvT.TwColumn.uComm_own_of_twTie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:37:26.574384+00:00
-- url     : https://prove2.me/submissions/e5805237-0b86-4996-8e96-d90f05fc3e5b

import Mathlib
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FormsStable
import Definitions.hex_07.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FormsStableOfTgtEq
import Definitions.hex_de.hex_76.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelChainUOperatorCommutationOfPointPairLaw
import Definitions.hex_4f.hex_18.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExtInOfValIn
import Definitions.hex_fb.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelChainSharpColumnValuationOfStability
import Definitions.hex_60.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TupleChainSharpColumnValuationOfTwisted
import Definitions.hex_12.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WtBoundsOfNonneg
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelChainSharpColumnValuationOfPointKernelLiftL
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_70.hex_64.Thm_GlobalTheory_LvT_UKS_emb_mem_Fi
import Theorems.hex_c7.hex_a7.Thm_GlobalTheory_LvT_emb_mem_Fi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open Formalism.BasicNotions Classical NumberField GlobalTheory.LvT
open Formalism.MainNotions.product_first_zeroth_parts (Ow tops wsum ten blk nfAll CSpan IntSpan Nm_succ wSh cTw)
noncomputable section
namespace GlobalTheory.LvT.TwColumn
variable {D : D7} {u : D.what₂.Word}
private theorem Fi_zero_eq_span_range_emb (Z : Ch D u) :
    Z.fm.Fi 0 = Submodule.span ℂ (Set.range (Z.fm.emb 0)) := by
  apply le_antisymm
  · rw [← (Z.fm.emb_basis 0).2]
    exact Submodule.span_mono (by rintro _ ⟨a, rfl⟩; exact ⟨_, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    exact emb_mem_Fi Z 0 x
private theorem mem_Fi_zero_iff_of_shared {X Y : Ch D u} {e : Fn X 0 ≃ₗ[ℂ] Fn Y 0} {eL : Vl X 0 ≃ₗ[D.what₂.LL] Vl Y 0}
    (h : Shared X Y e eL) (φ : Fn X 0) : e φ ∈ Y.fm.Fi 0 ↔ φ ∈ X.fm.Fi 0 := by
  obtain ⟨ev, eF, hs⟩ := h
  have hmap : Y.fm.Fi 0 = (X.fm.Fi 0).map (e : Fn X 0 →ₗ[ℂ] Fn Y 0) := by
    rw [Fi_zero_eq_span_range_emb, Fi_zero_eq_span_range_emb, Submodule.map_span]
    congr 1
    ext ψ
    constructor
    · rintro ⟨y, rfl⟩
      have hy := hs.emb_eq (eL.symm y)
      rw [eL.apply_symm_apply] at hy
      exact ⟨X.fm.emb 0 (eL.symm y), ⟨_, rfl⟩, hy.symm⟩
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨eL x, hs.emb_eq x⟩
  rw [hmap]
  constructor
  · rintro ⟨ψ, hψ, hψe⟩
    rwa [← e.injective hψe]
  · intro hφ
    exact ⟨φ, hφ, rfl⟩
end GlobalTheory.LvT.TwColumn
end
end

set_option autoImplicit false
open Formalism.BasicNotions Classical NumberField GlobalTheory.LvT
open Formalism.MainNotions.product_first_zeroth_parts (Ow tops wsum ten blk nfAll CSpan IntSpan Nm_succ wSh cTw)
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.TwColumn
variable {D : D7} {u : D.what₂.Word}
namespace GlobalTheory.LvT.TwColumn
theorem _root_.solution (Tw : TwForms D) (μ : D.what₂.Tup) (h : TwTie Tw u μ) (hU : UComm (tw Tw u μ)) :
    UComm (own D u) := by
  have hF := mem_Fi_zero_iff_of_shared h
  obtain ⟨ev, eF, hs⟩ := h

  have hmem : ∀ v, ∀ φ ∈ (own D u).fm.Fi 0, Uop (own D u) 0 v φ ∈ (own D u).fm.Fi 0 := by
    intro v φ hφ
    rw [← hF, hs.U_eq v φ hφ]
    exact hU.1 _ _ ((hF φ).2 hφ)
  refine ⟨hmem, fun v v' hvv' φ hφ => (D.e0Tw u μ).injective ?_⟩
  rw [hs.U_eq v _ (hmem v' φ hφ), hs.U_eq v' φ hφ, hs.U_eq v' _ (hmem v φ hφ), hs.U_eq v φ hφ]
  exact hU.2 _ _ (fun he => hvv' (ev.injective he)) _ ((hF φ).2 hφ)
end GlobalTheory.LvT.TwColumn
