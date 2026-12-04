-- Prove2me | solution 1 for GlobalTheory.Fc.IsSel.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T14:26:21.272355+00:00
-- url     : https://prove2.me/submissions/76251e20-8e0a-4f17-bfa4-264232f96c6f

import Mathlib
import Definitions.hex_86.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RationalRootsDef
import Definitions.hex_30.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FamilyClassSevenDutiesAndStableLattices
import Definitions.hex_26.hex_05.Def_Formalism_SharpRestriction_SmoothDesignExistence_DGamSmooth
import Definitions.hex_87.hex_10.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_Scales
import Definitions.hex_aa.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ValidForConstructedPointClassesEventuallyWorking

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Fc
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top
variable {Bd : BdT} (Q : V4.Slot) (Lk : LkT Bd)
variable {Q Lk}
namespace GlobalTheory.Fc
namespace IsSel
theorem _root_.solution {E E' : Par → BdP Bd} (h : ∀ κ D O c b, E κ D O c b → E' κ D O c b) {𝒜 : FamClass} {σ : RawSel Bd 𝒜}
    (s : IsSel Q Lk E 𝒜 σ) : IsSel Q Lk E' 𝒜 σ := fun Fm hc =>
  let ⟨κ, h1, h2, h3⟩ := s Fm hc
  ⟨κ, h1, h2, fun x hx i => ⟨(h3 x hx i).1, h _ _ _ _ _ (h3 x hx i).2⟩⟩
end IsSel
end GlobalTheory.Fc
