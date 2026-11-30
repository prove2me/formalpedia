-- Prove2me | Theorems.hex_02.hex_02.Thm_UpperTheory_V_ZK_hmap_single
-- name    : UpperTheory.V.ZK.hmap_single
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T15:30:33.274149+00:00
-- url     : https://prove2.me/theorems/020205f4-42f1-58c0-a8f4-65a18c415906
-- title:
--   ZK: hmap single
-- statement:
--   The ZK construction uses the hmap single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ClassCounting/ToInhPartialProd.lean#L27-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ClassCounting/ToInhPartialProd.lean#L27-L29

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

theorem UpperTheory.V.ZK.hmap_single {H : Type} (f : G → H) (n : ℕ) (x : Fin n → G) (c : A) :
    hmap A f n (Finsupp.single x c) = Finsupp.single (fun i => f (x i)) c := by sorry
