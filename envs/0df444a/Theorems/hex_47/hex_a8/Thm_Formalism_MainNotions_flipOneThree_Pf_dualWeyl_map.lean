-- Prove2me | Theorems.hex_47.hex_a8.Thm_Formalism_MainNotions_flipOneThree_Pf_dualWeyl_map
-- name    : Formalism.MainNotions.flipOneThree.Pf.dualWeyl_map
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:10:08.477864+00:00
-- url     : https://prove2.me/theorems/47a84f12-9b24-4a14-afe3-3677eae4529e
-- title:
--   Pf: dual Weyl map
-- statement:
--   The Pf construction uses the dual Weyl map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/IsLatticeMapSubIff.lean#L35-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/IsLatticeMapSubIff.lean#L35-L48

import Definitions.hex_4b.hex_43.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_RingIndep
import Definitions.hex_fd.hex_32.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_MemColSpanIff
import Definitions.hex_84.hex_5f.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_IsLatticeMapSubIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.GradedWeylDivisibility MvPolynomial
variable {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)

theorem Formalism.MainNotions.flipOneThree.Pf.dualWeyl_map {r n : ℕ} {ν : Fin n → ℕ} {f : MvPolynomial (Fin r × Fin n) A} (hf : f ∈ dualWeyl A r n ν) :
    map φ f ∈ dualWeyl B r n ν := by sorry
