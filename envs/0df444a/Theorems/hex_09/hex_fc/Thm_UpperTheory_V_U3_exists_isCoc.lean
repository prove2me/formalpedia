-- Prove2me | Theorems.hex_09.hex_fc.Thm_UpperTheory_V_U3_exists_isCoc
-- name    : UpperTheory.V.U3.exists_isCoc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:29:30.775606+00:00
-- url     : https://prove2.me/theorems/09fc976b-4f4a-4f87-ad8b-c2d5250873d7
-- title:
--   U3: exists is Coc
-- statement:
--   The U3 construction uses the exists is Coc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/DefCoc.lean#L65-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeGroups/DefCoc.lean#L65-L123

import Definitions.hex_dd.hex_49.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_BaseRepGL3NormalisedOfPsiEqOne
import Definitions.hex_11.hex_58.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_DefCoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix UpperTheory.V.U3

theorem UpperTheory.V.U3.exists_isCoc :
    ∀ {G C : Type} [Group G] [CommRing C] {m : ℕ} (I : Ideal C) (r r' : G →* GG m C), I * I = ⊥ →
      (GG.map (Ideal.Quotient.mk I)).comp r' = (GG.map (Ideal.Quotient.mk I)).comp r →
      ∃ γ : G → Matrix (Fin m) (Fin m) C, (∀ g, EntIn I (γ g)) ∧ IsCoc r γ ∧ IsDeform r γ r' := by sorry
