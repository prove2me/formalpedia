-- Prove2me | Theorems.hex_3b.hex_f2.Thm_UpperTheory_V_Pa_Det_evenPart
-- name    : UpperTheory.V.Pa.Det.evenPart
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T13:26:57.540501+00:00
-- url     : https://prove2.me/theorems/3bf2aba8-0564-5dc1-af79-73e084f1417b
-- title:
--   Det: even Part
-- statement:
--   The Det construction uses the even Part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/DeterminantPadicFree/EvenPart.lean#L169-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/DeterminantPadicFree/EvenPart.lean#L169-L214

import Definitions.hex_76.hex_e3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DeterminantPadicFree_FrameWith
import Definitions.hex_a7.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DeterminantPadicFree_DTw
import Definitions.hex_37.hex_ac.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DeterminantPadicFree_Central
import Definitions.hex_4e.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DeterminantPadicFree_DSigma
import Definitions.hex_55.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DeterminantPadicFree_EvenPart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix IsLocalRing UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.Pa

theorem UpperTheory.V.Pa.Det.evenPart :
    ∀ {F G : Type} [Field F] [Group G] {n : ℕ} (D : DetFr F G n) (s : F) (ph : G → Matrix (Fin n) (Fin n) F), s * s = 1 → TwCoc D.χF D.r Set.univ ph → (∀ g, ph g ∈ Ev F F n D.a) → (∀ g, ph (D.σ g) = s • (ph g)ᵀ) → (∀ g ∈ D.G', (ph g * D.r g).trace = 0) → ∃ Y ∈ Ev F F n D.a, s • Yᵀ = Y ∧ ∀ g, ph g = dTw D.χF D.r Y g := by sorry
