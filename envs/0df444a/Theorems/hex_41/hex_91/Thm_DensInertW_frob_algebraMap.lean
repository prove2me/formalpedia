-- Prove2me | Theorems.hex_41.hex_91.Thm_DensInertW_frob_algebraMap
-- name    : DensInertW.frob_algebraMap
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T09:38:51.737114+00:00
-- url     : https://prove2.me/theorems/4191c1ec-d92a-41db-b2b4-f6b6e642eadb
-- title:
--   Dens Inert W: frob algebra Map
-- statement:
--   The Dens Inert W construction uses the frob algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/InertDensity/ExistsTraceNeZero.lean#L38-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/InertDensity/ExistsTraceNeZero.lean#L38-L40

import Mathlib
import Definitions.hex_56.hex_97.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InertDensity_ExistsTraceNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Polynomial
open DensInertW
variable {K L : Type} [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
omit [Fintype L]

theorem DensInertW.frob_algebraMap (a : K) :
    (algebraMap K L a) ^ Fintype.card K = algebraMap K L a := by sorry
