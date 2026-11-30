-- Prove2me | Theorems.hex_24.hex_8a.Thm_Formalism_RepresentationBoundsCohomology_BR_ycoc_eq
-- name    : Formalism.RepresentationBoundsCohomology.BR.ycoc_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:11:30.995546+00:00
-- url     : https://prove2.me/theorems/248a1d86-7733-4414-b944-38438261c378
-- title:
--   BR: ycoc eq
-- statement:
--   The BR construction uses the ycoc eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/CoprimeLiftBounds/CoprimeLiftProofs/SmulYGenEqZero.lean#L36-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/CoprimeLiftBounds/CoprimeLiftProofs/SmulYGenEqZero.lean#L36-L42

import Definitions.hex_74.hex_62.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_ImportsAlt
import Definitions.hex_59.hex_d7.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_SmulYGenEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.BR
open Formalism.NG
variable {A T' G : Type*} [Ring A] [CommRing T'] [Algebra T' A] [Group G]

theorem Formalism.RepresentationBoundsCohomology.BR.ycoc_eq (r : G →* A) (χ : G →* T'ˣ) (E : A) (g : G) :
    ycoc r χ E g =
      (((χ g)⁻¹ : T'ˣ) : T') • ((r g - algebraMap T' A ((χ g : T'ˣ) : T')) * E) := by sorry
