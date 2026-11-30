-- Prove2me | solution 1 for Formalism.MainNotions.G.KapIDef.mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T03:40:55.680302+00:00
-- url     : https://prove2.me/submissions/b8946783-20f5-4915-b691-285982423910

import Definitions.hex_bd.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_IsResidueClassZero
import Definitions.hex_42.hex_a7.Def_Formalism_SharpRestriction_GrowthBounds_UnramifiedQuadraticSetting
import Definitions.hex_00.hex_0c.Def_Formalism_SharpRestriction_GrowthBounds_DataG
import Definitions.hex_b4.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_DefsInst
import Theorems.hex_94.hex_9a.Thm_Formalism_MainNotions_G_sInf_mem_kapISet

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G
namespace Formalism.MainNotions.G
namespace KapIDef
theorem _root_.solution {D : D7} {L : SizeData₂ D} {X : Inst D L} {K : Consts} (h : KapIDef X K) (p n' : ℕ)
    (TT : Finset (Fin n')) (a b : Fin n' → ℤ) : X.kapI p n' TT a b ∈ kapISet L K p n' TT a b := by
  rw [h]; exact sInf_mem_kapISet L K p n' TT a b
end KapIDef
end Formalism.MainNotions.G
