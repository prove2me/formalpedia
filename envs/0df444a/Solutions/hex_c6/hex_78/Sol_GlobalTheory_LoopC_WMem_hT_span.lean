-- Prove2me | solution 1 for GlobalTheory.LoopC.WMem.hT_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:01:05.845681+00:00
-- url     : https://prove2.me/submissions/bf20f5d4-fc7e-48b1-b073-c24e31efbe01

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_3f.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StandardBaseFlagComplementIntegralLatticeStatement
import Definitions.hex_fa.hex_2e.Def_Formalism_FlagUnipotentLattices_CardSubgroupsOfIndexLe
import Definitions.hex_98.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ImportsExtra
import Definitions.hex_0e.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FixedFramesPerpendicularVectors
import Theorems.hex_e0.hex_6f.Thm_GlobalTheory_LoopC_WMem_hT_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.WMem
namespace GlobalTheory.LoopC.WMem
theorem _root_.solution {E : Type} [Field E] [NumberField E] [StarRing E] (S : Formalism.BasicNotions.HSpace E)
    {s : Set S.V} {x y : S.V} (hx : x ∈ Submodule.span E s) (h : ∀ v ∈ s, S.hT v y = 0) :
    S.hT x y = 0 := by
  have : Submodule.span E s ≤ LinearMap.ker (S.hT y) :=
    Submodule.span_le.2 fun v hv => hT_zero S (h v hv)
  exact hT_zero S (this hx)
end GlobalTheory.LoopC.WMem
