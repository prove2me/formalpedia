-- Prove2me | solution 1 for GlobalTheory.WeilM.SiegelModel.split_char_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:36:19.621805+00:00
-- url     : https://prove2.me/submissions/9602c302-ff6e-4de2-a4f7-2a0ad789ed5c

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_4e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocallyConstantSplitOm
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_cc.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AdelicAdmissibleSmul
import Theorems.hex_df.hex_cd.Thm_GlobalTheory_WeilM_SiegelModel_siegel_char_unique
import Theorems.hex_02.hex_28.Thm_GlobalTheory_WeilM_SiegelModel_hasDiagForm_sb
import Theorems.hex_12.hex_c0.Thm_GlobalTheory_WeilM_isDblCoord_split
import Theorems.hex_5c.hex_c5.Thm_GlobalTheory_WeilM_isQuad_split
import Theorems.hex_35.hex_de.Thm_GlobalTheory_WeilM_isUWeilSplit_split


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix ValuativeRel NumberField
open scoped NNReal Topology
open GlobalTheory GlobalTheory.WeilM GlobalTheory.WeilM.SiegelModel
namespace GlobalTheory.WeilM.SiegelModel
theorem _root_.solution {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Invertible (2 : F)] {α κ : Type} [Fintype α] [DecidableEq α] [Fintype κ] (ψ : AddChar F ℂ) (hψ : Continuous ψ)
    (hψ1 : ψ ≠ 1) {JA : Matrix α α (F × F)} {JB : Matrix Unit Unit (F × F)} (hA : IsHerm (swapA F) JA)
    (hB : IsHerm (swapA F) JB) (σ : κ ≃ α × Unit) (χ χ' : (F × F)ˣ →* Circle) (hc : Continuous χ)
    (hχ : ResEtaPow (⊥ : Subgroup Fˣ) χ (Fintype.card α)) :
    IsUWeilSplit (swapA F) (sbClass F) ψ (1, -1) JA (dbl JB) (splitDarboux hA hB.dbl (dblNum σ)) χ' (diagCols Unit)
      (splitOm (distribHaarChar F) χ (dbl JB) (dblNum σ)) ↔ χ' = χ :=
  ⟨fun h => siegel_char_unique (hasDiagForm_sb F κ) isQuad_split (isDblCoord_split hA hB σ) h.2.2
    (isUWeilSplit_split ψ hψ hψ1 hA hB σ χ hc hχ).2.2, fun h => h ▸ isUWeilSplit_split ψ hψ hψ1 hA hB σ χ hc hχ⟩
end GlobalTheory.WeilM.SiegelModel
