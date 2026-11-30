-- Prove2me | Theorems.hex_04.hex_3c.Thm_Formalism_L2_G_Model_Nv_mem
-- name    : Formalism.L2.G.Model.Nv_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T17:15:20.264662+00:00
-- url     : https://prove2.me/theorems/043cdda3-10b4-5eb3-86b3-eff8904fb638
-- title:
--   Model: Nv mem
-- statement:
--   The Model construction uses the Nv mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/FlatModels/LetterB.lean#L123-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/FlatModels/LetterB.lean#L123-L165

import Definitions.hex_73.hex_90.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_Letter
import Definitions.hex_95.hex_e4.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_LetterB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.G.LatticeSystems

theorem Formalism.L2.G.Model.Nv_mem (R : Type) [CommRing R] (m : ℕ) (vec : Bool) (c : Fin (m + 1)) :
    Nv R m vec c ∈ dualWeyl R (m + 1) (m + 1) (nuL m 1 vec) := by sorry
