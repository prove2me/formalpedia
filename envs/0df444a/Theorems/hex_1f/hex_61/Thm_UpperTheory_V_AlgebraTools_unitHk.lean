-- Prove2me | Theorems.hex_1f.hex_61.Thm_UpperTheory_V_AlgebraTools_unitHk
-- name    : UpperTheory.V.AlgebraTools.unitHk
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T16:11:13.914152+00:00
-- url     : https://prove2.me/theorems/1f61ec14-09fb-5508-8fbb-a995eb208fe8
-- title:
--   Algebra Tools: unit Hk
-- statement:
--   The Algebra Tools construction uses the unit Hk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/IwUnitHk.lean#L193-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/IwUnitHk.lean#L193-L198

import Definitions.hex_5a.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HeckePairTop
import Definitions.hex_56.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwPermUnit
import Definitions.hex_2b.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwHkApply
import Definitions.hex_cf.hex_69.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwDomMul
import Definitions.hex_a0.hex_8a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwHeckePairIwC
import Definitions.hex_29.hex_34.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwUnitHk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix GlobalTheory.SmGL GlobalTheory.SplitWeil UpperTheory.V.Hi UpperTheory.V.AlgebraTools

theorem UpperTheory.V.AlgebraTools.unitHk :
    ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ) (A : Type) [CommRing A], IsUnit (resCard k : A) → (∀ w : Equiv.Perm (Fin n), IsUnit (hT A (iwC k n ⊤) (pm k n w))) ∧ ∀ t : Fin n → kˣ, Dom t → IsUnit (hT A (iwC k n ⊤) (diagT k (Fin n) t)) := by sorry
