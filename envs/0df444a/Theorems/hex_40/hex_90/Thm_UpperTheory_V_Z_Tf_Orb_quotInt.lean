-- Prove2me | Theorems.hex_40.hex_90.Thm_UpperTheory_V_Z_Tf_Orb_quotInt
-- name    : UpperTheory.V.Z.Tf.Orb.quotInt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T15:25:46.349488+00:00
-- url     : https://prove2.me/theorems/40905ccb-5995-53b2-965f-b72238550a0c
-- title:
--   Orb: quot Int
-- statement:
--   The Orb construction uses the quot Int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/OrbitalIntegrals/TwistedOrbitalIntegrals/QuotInt.lean#L6-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/TraceFormula/OrbitalIntegrals/TwistedOrbitalIntegrals/QuotInt.lean#L6-L25

import Definitions.hex_4b.hex_b2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_OrbitalIntegrals_QuotFubini
import Definitions.hex_7b.hex_42.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_OrbitalIntegrals_TwistedOrbitalIntegrals_QuotInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology PositivityTheory.Rg.Tf.Loc
open scoped ENNReal

theorem UpperTheory.V.Z.Tf.Orb.quotInt :
    UpperTheory.V.Z.Tf.Orb.QuotMass → UpperTheory.V.Z.Tf.Orb.QuotInt := by sorry
