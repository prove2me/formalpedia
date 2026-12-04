-- Prove2me | Theorems.hex_25.hex_8d.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_column_lattice_exact_slope
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.column_lattice_exact_slope
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T19:57:32.612248+00:00
-- url     : https://prove2.me/theorems/258da5a7-778d-527f-950f-a30ab4ef5dfb
-- title:
--   Trace Integrality: column lattice exact slope
-- statement:
--   The Trace Integrality construction uses the column lattice exact slope property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/ColumnLatticeExactSlope.lean#L204-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/ColumnLatticeExactSlope.lean#L204-L204

import Mathlib
import Definitions.hex_75.hex_18.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_MemDualCrdLat
import Definitions.hex_92.hex_93.Def_Formalism_LocalToGlobal_Columns_BrpStarLatLattice
import Definitions.hex_d3.hex_3e.Def_Formalism_SharpRestriction_GlobalSchurBounds_TotallyPositiveTraceGeOfNormDiscr
import Definitions.hex_87.hex_03.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PZBasis
import Definitions.hex_2d.hex_11.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_ColumnLatticeExactSlope
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.HN Formalism.MainNotions.flipTwoThree Formalism.L2.Herm Formalism.L2.Geo.Def.G1
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.column_lattice_exact_slope (D : D7) : ColSlopeEq D := by sorry
