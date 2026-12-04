-- Prove2me | Theorems.hex_07.hex_42.Thm_GroundTheory_Global_Elliptic_endConst_latticeEndEquiv
-- name    : GroundTheory.Global.Elliptic.endConst_latticeEndEquiv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T10:19:46.25691+00:00
-- url     : https://prove2.me/theorems/0742a0a0-10d3-5e3e-b0ae-cf3c722d991a
-- title:
--   Elliptic: end Const lattice End Equiv
-- statement:
--   The Elliptic construction uses the end Const lattice End Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/ClassGroupActionIso.lean#L188-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/ClassGroupActionIso.lean#L188-L190

import Mathlib
import Definitions.hex_97.hex_8b.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticAlgebraic
import Definitions.hex_91.hex_d5.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeron
import Definitions.hex_50.hex_dd.Def_GroundTheory_GlobalFields_ComplexMultiplication_JInvariantSurjective
import Definitions.hex_56.hex_dc.Def_GroundTheory_GlobalFields_ComplexMultiplication_ClassGroupActionIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open WeierstrassCurve WeierstrassCurve.Affine GroundTheory.Arith.Abelian
noncomputable section
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
universe u
variable {E : WeierstrassCurve ℂ} [E.IsElliptic]

theorem GroundTheory.Global.Elliptic.endConst_latticeEndEquiv (L : PeriodPair) (α : latticeEnd L) :
    endConst (weierstrassCurve L) (latticeEndEquiv L α) = α := by sorry
