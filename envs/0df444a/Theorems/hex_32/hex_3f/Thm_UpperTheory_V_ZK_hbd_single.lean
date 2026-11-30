-- Prove2me | Theorems.hex_32.hex_3f.Thm_UpperTheory_V_ZK_hbd_single
-- name    : UpperTheory.V.ZK.hbd_single
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T15:30:32.62627+00:00
-- url     : https://prove2.me/theorems/323f38e4-cd82-5a24-938f-3c78cd77640d
-- title:
--   ZK: hbd single
-- statement:
--   The ZK construction uses the hbd single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ClassCounting/ToInhPartialProd.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ClassCounting/ToInhPartialProd.lean#L19-L21

import Definitions.hex_d0.hex_4e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_HasVal
import Definitions.hex_8e.hex_f9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_ToInhPartialProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.ZK
variable (A : Type) [CommRing A] {G : Type}

theorem UpperTheory.V.ZK.hbd_single (n : ℕ) (x : Fin (n + 1) → G) (c : A) : hbd A G n (Finsupp.single x c) =
    c • ∑ j : Fin (n + 1), ((-1 : A) ^ (j : ℕ)) • Finsupp.single (fun i => x (j.succAbove i)) 1 := by sorry
