-- Prove2me | Theorems.hex_47.hex_37.Thm_Formalism_L2_NG_AutRep_iso_equivalence
-- name    : Formalism.L2.NG.AutRep.iso_equivalence
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T04:40:31.970745+00:00
-- url     : https://prove2.me/theorems/473742d8-5a29-5e73-a6be-15f0ec8c9022
-- title:
--   Aut Rep: iso equivalence
-- statement:
--   The Aut Rep construction uses the iso equivalence property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GaloisLevelStructure/Checks.lean#L78-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GaloisLevelStructure/Checks.lean#L78-L81

import Definitions.hex_b9.hex_7f.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedHecke
import Definitions.hex_5b.hex_86.Def_Formalism_LocalToGlobal_GaloisLevelStructure_Checks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions ReciprocityTheory.Aut Formalism.AUTREP
open Formalism Formalism.L2
open Formalism.L2.NG
open NumberField ReciprocityTheory.Aut Formalism.AUTREP
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
  {W W' W'' : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W'] [AddCommGroup W''] [Module ℂ W'']

theorem Formalism.L2.NG.AutRep.iso_equivalence : Equivalence (AutRep.Iso (L := L) (n := n)) := by sorry
