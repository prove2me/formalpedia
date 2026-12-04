-- Prove2me | solution 1 for GlobalTheory.BCT.CtLevel.isLevel_lev_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T13:15:27.287392+00:00
-- url     : https://prove2.me/submissions/f6cb729a-a134-4f88-81cc-37377f8f5e30

import Definitions.hex_83.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DgMatOne
import Definitions.hex_93.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLevelBlockLevelsSplitPlace
import Theorems.hex_2a.hex_55.Thm_GlobalTheory_BCT_CtLevel_continuous_dgM_inl
import Theorems.hex_f0.hex_c4.Thm_GlobalTheory_BCT_CtLevel_continuous_dgM_inr
import Theorems.hex_55.hex_12.Thm_GlobalTheory_BCT_CtLevel_isOpen_detKer
import Theorems.hex_54.hex_a0.Thm_GlobalTheory_BCT_CtLevel_thL_split
import Theorems.hex_3f.hex_bd.Thm_GlobalTheory_LFun_SatCompare_isOpen_isCompact_KGL
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_26.hex_99.Thm_GlobalTheory_UnitarySwap_SelfDual_inter


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.BCT.CtLevel
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace GlobalTheory.BCT.CtLevel
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (a b n : ℕ) (h : a + b = n) (w : Pl E)
    (N : Subgroup (GLw n w)) (μ : (w.adicCompletion E)ˣ →* ℂˣ), IsSplitAt w → IsOpen (N : Set (GLw n w)) →
    IsOpen {x | μ x = 1} →
    IsLevel (thL a w) (GlobalTheory.LFun.KGL w a) (lev₁ h w N μ) ∧ IsLevel (thL b w) (GlobalTheory.LFun.KGL w b) (lev₂ h w N μ) := by
  intro E _ _ _ a b n h w N μ hw hN hμ
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · exact (((GlobalTheory.LFun.SatCompare.isOpen_isCompact_KGL w a).1.inter
      (hN.preimage (continuous_dgM_inl h w))).inter (isOpen_detKer a w μ hμ))
  · exact inf_le_left.trans inf_le_left
  · intro k hk
    rw [thL_split a w hw]
    exact hk
  · exact (((GlobalTheory.LFun.SatCompare.isOpen_isCompact_KGL w b).1.inter
      (hN.preimage (continuous_dgM_inr h w))).inter (isOpen_detKer b w μ hμ))
  · exact inf_le_left.trans inf_le_left
  · intro k hk
    rw [thL_split b w hw]
    exact hk
end GlobalTheory.BCT.CtLevel
