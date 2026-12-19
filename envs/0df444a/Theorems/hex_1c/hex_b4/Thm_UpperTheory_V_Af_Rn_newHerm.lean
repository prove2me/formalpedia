-- Prove2me | Theorems.hex_1c.hex_b4.Thm_UpperTheory_V_Af_Rn_newHerm
-- name    : UpperTheory.V.Af.Rn.newHerm
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T17:20:00.62343+00:00
-- url     : https://prove2.me/theorems/1cb45ad8-110c-5101-9f12-761634d4ac49
-- title:
--   Rn: new Herm
-- statement:
--   The Rn construction uses the new Herm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/HermitianTwists/NewHerm.lean#L15-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/HermitianTwists/NewHerm.lean#L15-L32

import Definitions.hex_70.hex_70.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_HermitianTwists_RepNewformOf
import Definitions.hex_f8.hex_17.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_NewformCoefficients_Places
import Definitions.hex_08.hex_c5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_HermitianTwists_NewHerm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial UpperTheory.V UpperTheory.V.Af Formalism.ConjugateSelfDual
open scoped ComplexConjugate

theorem UpperTheory.V.Af.Rn.newHerm :
    UpperTheory.V.Published.NewformRep → UpperTheory.V.Af.Rn.UnitTw → UpperTheory.V.Af.Rn.HermOf → UpperTheory.V.Af.Rn.SatHerm → UpperTheory.V.Af.Rn.NewHerm := by sorry
