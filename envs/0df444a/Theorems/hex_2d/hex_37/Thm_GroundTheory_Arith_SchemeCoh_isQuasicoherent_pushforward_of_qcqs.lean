-- Prove2me | Theorems.hex_2d.hex_37.Thm_GroundTheory_Arith_SchemeCoh_isQuasicoherent_pushforward_of_qcqs
-- name    : GroundTheory.Arith.SchemeCoh.isQuasicoherent_pushforward_of_qcqs
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:51:15.04074+00:00
-- url     : https://prove2.me/theorems/2d37b915-7bdb-42bb-9f15-c564045b3b65
-- title:
--   Scheme Coh: is Quasicoherent pushforward of qcqs
-- statement:
--   The Scheme Coh construction uses the is Quasicoherent pushforward of qcqs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/QcqsPushforward.lean#L126-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/QcqsPushforward.lean#L126-L156

import Mathlib
import Definitions.hex_b6.hex_79.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_ImmersionPush
import Definitions.hex_f1.hex_ea.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_QcqsPushforward
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
universe u
noncomputable section
variable {Y : Scheme.{u}} (G : Y.Modules)
variable [G.IsQuasicoherent]

theorem GroundTheory.Arith.SchemeCoh.isQuasicoherent_pushforward_of_qcqs {X : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f]
    [QuasiSeparated f] (F : X.Modules) [F.IsQuasicoherent] :
    ((Scheme.Modules.pushforward f).obj F).IsQuasicoherent := by sorry
