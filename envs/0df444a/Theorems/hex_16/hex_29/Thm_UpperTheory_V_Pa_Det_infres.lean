-- Prove2me | Theorems.hex_16.hex_29.Thm_UpperTheory_V_Pa_Det_infres
-- name    : UpperTheory.V.Pa.Det.infres
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T13:13:19.467373+00:00
-- url     : https://prove2.me/theorems/16298707-cfe1-5f7b-a127-9f7282ef2bdb
-- title:
--   Det: infres
-- statement:
--   The Det construction uses the infres property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/DeterminantPadicFree/Infres.lean#L70-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/DeterminantPadicFree/Infres.lean#L70-L142

import Definitions.hex_76.hex_e3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DeterminantPadicFree_FrameWith
import Definitions.hex_37.hex_ac.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DeterminantPadicFree_Central
import Definitions.hex_7c.hex_fd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DeterminantPadicFree_Infres
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix IsLocalRing UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.Pa

theorem UpperTheory.V.Pa.Det.infres :
    ∀ {F G : Type} [Field F] [Group G] {n : ℕ} (D : DetFr F G n) (χ : G → F) (z : G → Matrix (Fin n) (Fin n) F) (Y : Matrix (Fin n) (Fin n) F), (∀ g h, χ (g * h) = χ g * χ h) → (∀ g ∈ D.G', χ g = 1) → TwCoc χ D.r Set.univ z → (∀ g, z g ∈ Od F F n D.a) → (∀ g ∈ D.G', z g = dTw χ D.r Y g) → ∃ Y' ∈ Od F F n D.a, ∀ g, z g = dTw χ D.r Y' g := by sorry
