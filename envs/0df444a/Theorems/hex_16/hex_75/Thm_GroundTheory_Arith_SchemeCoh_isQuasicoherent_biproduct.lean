-- Prove2me | Theorems.hex_16.hex_75.Thm_GroundTheory_Arith_SchemeCoh_isQuasicoherent_biproduct
-- name    : GroundTheory.Arith.SchemeCoh.isQuasicoherent_biproduct
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T09:44:04.412275+00:00
-- url     : https://prove2.me/theorems/16751de0-47aa-57e1-b07b-3ae1606bdf2b
-- title:
--   Scheme Coh: is Quasicoherent biproduct
-- statement:
--   The Scheme Coh construction uses the is Quasicoherent biproduct property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/HasFiniteBiproductsModules.lean#L53-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/HasFiniteBiproductsModules.lean#L53-L79

import Mathlib
import Definitions.hex_dd.hex_df.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_CokernelCoherent
import Definitions.hex_5d.hex_d4.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_HasFiniteBiproductsModules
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
variable {X : Scheme.{u}}
variable {ι : Type} [Fintype ι] [DecidableEq ι] (M : ι → X.Modules)

theorem GroundTheory.Arith.SchemeCoh.isQuasicoherent_biproduct [∀ i, (M i).IsQuasicoherent] : (⨁ M).IsQuasicoherent := by sorry
