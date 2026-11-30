-- Prove2me | Theorems.hex_04.hex_b6.Thm_MassDataIdxLatFree_fg
-- name    : MassDataIdxLatFree.fg
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:51:53.765162+00:00
-- url     : https://prove2.me/theorems/04b6ec2c-d7fb-5db1-a89f-a38497a050e6
-- title:
--   Mass Data Idx Lat Free: fg
-- statement:
--   The Mass Data Idx Lat Free construction uses the fg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/LatFreeHolds.lean#L25-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/LatFreeHolds.lean#L25-L50

import Mathlib
import Definitions.hex_d7.hex_e0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_LatBasisAllOf
import Definitions.hex_c9.hex_64.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ExistsGl
import Definitions.hex_e0.hex_23.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SpanTopFamily
import Definitions.hex_a1.hex_f8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_LatFreeHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataIdxLatFree
open NumberField
variable {E K : Type} [Field E] [NumberField E] [Field K] (O : ValuationSubring K) (ι : E →+* K)
  {n : Type} [Fintype n] [DecidableEq n]

theorem MassDataIdxLatFree.fg (L : Submodule (𝓞 E) (n → E)) (hL : L.FG) : (Mι O ι L).FG := by sorry
