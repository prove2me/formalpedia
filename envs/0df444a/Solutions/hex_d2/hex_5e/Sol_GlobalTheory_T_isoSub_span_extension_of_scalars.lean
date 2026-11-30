-- Prove2me | solution 1 for GlobalTheory.T.isoSub_span_extension_of_scalars
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T03:46:12.824458+00:00
-- url     : https://prove2.me/submissions/d64dbbd8-a0ca-4b77-a7f1-404451f52f8c

import Mathlib
import Definitions.hex_d1.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsoSubSpanExtensionOfScalars
import Mathlib
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_58.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsoSubSpanExtensionOfScalarsStatement
import Theorems.hex_99.hex_6f.Thm_GlobalTheory_isoSub_span_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {k Γ : Type} [Field k] [Group Γ] {L : Type} [Field L] (f : k →+* L) {a : ℕ} (ρ : Γ →* GL (Fin a) k) (W₁ W₂ : Submodule k (Fin a → k)), IsInv ρ W₁ → IsInv ρ W₂ → IsoSub ρ W₁ W₂ → IsoSub (mapRep f ρ) (Submodule.span L ((fun v => f ∘ v) '' (W₁ : Set (Fin a → k)))) (Submodule.span L ((fun v => f ∘ v) '' (W₂ : Set (Fin a → k)))) := by
  first | exact @GlobalTheory.isoSub_span_map | exact GlobalTheory.isoSub_span_map | (intros; apply GlobalTheory.isoSub_span_map <;> assumption)
end _root_.GlobalTheory.T
