-- Prove2me | solution 1 for GlobalTheory.EX.Pt.has_reqPt_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:14:01.074218+00:00
-- url     : https://prove2.me/submissions/03e519b6-a0f3-49eb-b391-fbc4ddcd7019

import Mathlib
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_87.hex_10.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_Scales
import Definitions.hex_9e.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DisjointExceptional
import Theorems.hex_71.hex_51.Thm_GlobalTheory_EX_Val_qdRows
import Theorems.hex_28.hex_a6.Thm_GlobalTheory_EX_Val_mem_box

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EX
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab NumberField
namespace GlobalTheory.EX
namespace Pt
theorem _root_.solution {C : FC} {cD ch : ℝ} (p : Pt C) (h : Val C cD ch p.L) :
    p.Has ReqPt ↔ AuxBlock8.WReq p.ta.Gx C.GK (G.aL p.L) (G.bL p.L) ∧ BoxesW p.D p.L.sc :=
  ⟨fun hp => ⟨hp.1.2.2, hp.2.1⟩, fun hp => ⟨⟨h.mem_box.1, h.mem_box.2, hp.1⟩, hp.2, h.qdRows⟩⟩
end Pt
end GlobalTheory.EX
