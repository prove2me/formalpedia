-- Prove2me | solution 1 for GlobalTheory.GO.ChSrc.exampleExt_emb_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T04:33:23.307487+00:00
-- url     : https://prove2.me/submissions/79f61086-906e-4d53-945c-1080ffe4e80b

import Mathlib
import Definitions.hex_e2.hex_c1.Def_Formalism_LocalRingCardinality_DataForms
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_b9.hex_93.Def_Formalism_LocalToGlobal_Columns_PolyFn
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_TrueWtAddSSNonneg
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_e5.hex_61.Thm_Formalism_L2_Col_evV_extV_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GO
open NumberField Formalism.L2.Col Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Forms
open GlobalTheory.GO.ChSrc
variable {X : Fields} {R : Ranks} (A : ChSrc X R) (σ : X.K →+* ℂ)
namespace GlobalTheory.GO.ChSrc
theorem _root_.solution (hc : X.Tau → HCParam R) (i : ℕ) : (toyExample hc).emb σ i (exampleExt hc i) ≠ 0 := fun h =>
  evV_extV_ne_zero X.emb 1 (trueWt hc i) σ (stdFrC _) (congrFun h ⟨(), Quotient.mk _ ()⟩)
end GlobalTheory.GO.ChSrc
