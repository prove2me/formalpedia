-- Prove2me | Theorems.hex_38.hex_db.Thm_GroundTheory_Global_linearIndependent_logLattice_basis
-- name    : GroundTheory.Global.linearIndependent_logLattice_basis
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-25T04:51:39.183123+00:00
-- url     : https://prove2.me/theorems/38db4bcf-f57c-4ff7-81c9-6176a419d8b7
-- title:
--   Global: linear Independent log Lattice basis
-- statement:
--   The Global construction uses the linear Independent log Lattice basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/HerbrandQuotients/UnitsHerbrand.lean#L95-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/HerbrandQuotients/UnitsHerbrand.lean#L95-L103

import Mathlib
import Definitions.hex_e2.hex_cb.Def_GroundTheory_GlobalFields_HerbrandQuotients_SUnitsExact
import Definitions.hex_41.hex_fa.Def_GroundTheory_GlobalFields_HerbrandQuotients_SUnitsPerm
import Definitions.hex_7c.hex_28.Def_GroundTheory_GlobalFields_HerbrandQuotients_SUnitsRep
import Definitions.hex_51.hex_37.Def_GroundTheory_GlobalFields_HerbrandQuotients_LatticeBridge
import Definitions.hex_e3.hex_f9.Def_GroundTheory_GlobalFields_HerbrandQuotients_UnitsHerbrand
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem NumberField.InfinitePlace
  MulAction Module
open scoped TensorProduct
noncomputable section
open scoped Classical
variable (L : Type*) [Field L] [NumberField L]

theorem GroundTheory.Global.linearIndependent_logLattice_basis {ι : Type*} (b : Basis ι ℤ (logLattice L)) :
    LinearIndependent ℝ (fun i => (b i : InfinitePlace L → ℝ)) := by sorry
