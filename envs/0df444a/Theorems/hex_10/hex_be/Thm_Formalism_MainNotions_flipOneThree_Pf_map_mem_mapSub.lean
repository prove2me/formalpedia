-- Prove2me | Theorems.hex_10.hex_be.Thm_Formalism_MainNotions_flipOneThree_Pf_map_mem_mapSub
-- name    : Formalism.MainNotions.flipOneThree.Pf.map_mem_mapSub
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T11:51:18.70826+00:00
-- url     : https://prove2.me/theorems/10be227d-05c0-4806-b192-1dff4a1a08e1
-- title:
--   Pf: map mem map Sub
-- statement:
--   The Pf construction uses the map mem map Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/IsLatticeMapSubIff.lean#L104-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/IsLatticeMapSubIff.lean#L104-L107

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
variable {R₁ F₁ R₂ F₂ : Type} [CommRing R₁] [Field F₁] [Algebra R₁ F₁] [CommRing R₂] [Field F₂] [Algebra R₂ F₂]
variable (J : Iso2 R₁ F₁ R₂ F₂) {k : ℕ}

theorem Formalism.MainNotions.flipOneThree.Pf.map_mem_mapSub (L : Submodule R₁ (Fin k → F₁)) (x : Fin k → F₁) :
    (fun i => J.φF (x i)) ∈ mapSub J L ↔ x ∈ L := by sorry
