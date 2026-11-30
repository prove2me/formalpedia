-- Prove2me | Theorems.hex_48.hex_3f.Thm_PI_CharIdemW_coeff_charIdem
-- name    : PI.CharIdemW.coeff_charIdem
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T08:16:20.536682+00:00
-- url     : https://prove2.me/theorems/483f3fe8-5068-4a1e-ac24-a4f686c443bc
-- title:
--   Char Idem W: coeff char Idem
-- statement:
--   The Char Idem W construction uses the coeff char Idem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CharacterIdempotents/Central.lean#L13-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CharacterIdempotents/Central.lean#L13-L18

import Mathlib
import Definitions.hex_95.hex_93.Def_Formalism_PeriodIntegrals_CharIdem
import Definitions.hex_53.hex_36.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CharacterIdempotents_Development
import Definitions.hex_31.hex_84.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CharacterIdempotents_Central
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory
open PI PI.CharIdemW
open PI.CharIdem
variable {G : Type} [Group G] [Fintype G]

theorem PI.CharIdemW.coeff_charIdem (V : FDRep ℂ G) (g : G) :
    (charIdem V).coeff g =
      ((Module.finrank ℂ V : ℂ) / (Fintype.card G : ℂ)) * V.character g⁻¹ := by sorry
