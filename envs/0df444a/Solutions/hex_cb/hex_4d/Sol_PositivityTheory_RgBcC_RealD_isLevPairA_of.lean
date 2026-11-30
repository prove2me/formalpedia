-- Prove2me | solution 1 for PositivityTheory.RgBcC.RealD.isLevPairA_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:08:22.808934+00:00
-- url     : https://prove2.me/submissions/32575593-4124-4446-9221-03aa8db810f4

import Definitions.hex_e1.hex_2e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_IsLevPairA
import Definitions.hex_b9.hex_7e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_InjectiveDecompositionAction

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.RealD
variable {n : ℕ}
namespace PositivityTheory.RgBcC.RealD
theorem _root_.solution {V : Type} [AddCommGroup V] [Module ℂ V] {E1 E2 : Fin n → Fin n → Module.End ℂ V}
    (h : IsPairA E1 E2) (lev : Fin n → ℕ) : IsLevPairA lev E1 E2 :=
  fun a b c d _ _ => ⟨h.1 a b c d, h.2.1 a b c d, h.2.2 a b c d⟩
end PositivityTheory.RgBcC.RealD
