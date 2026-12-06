-- Prove2me | Theorems.hex_12.hex_27.Thm_Cmp6_mem_ker_pow_iff_of_equiv
-- name    : Cmp6.mem_ker_pow_iff_of_equiv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:09:03.894224+00:00
-- url     : https://prove2.me/theorems/12275a3d-e125-53f0-8126-40fad80270a7
-- title:
--   Cmp6: mem ker pow iff of equiv
-- statement:
--   The Cmp6 construction uses the mem ker pow iff of equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PeriodRingComparison/RationalRingEquivalences/IsLogCore.lean#L14-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PeriodRingComparison/RationalRingEquivalences/IsLogCore.lean#L14-L21

import Mathlib
import Definitions.hex_0b.hex_fd.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_CrystallinePeriodRings_AcrisNAlgebraMapAinf
import Definitions.hex_85.hex_d8.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_RationalRingEquivalences_IsLogCore
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory.PAdicHodge
open Cmp6
variable (l : ℕ) [Fact l.Prime]

theorem Cmp6.mem_ker_pow_iff_of_equiv {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    (c : A ≃+* B) (f : A →+* C) (g : B →+* C) (h : ∀ y, g (c y) = f y) (n : ℕ) (y : A) :
    y ∈ RingHom.ker f ^ n ↔ c y ∈ RingHom.ker g ^ n := by sorry
