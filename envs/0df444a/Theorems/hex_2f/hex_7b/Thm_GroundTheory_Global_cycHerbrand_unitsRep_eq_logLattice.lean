-- Prove2me | Theorems.hex_2f.hex_7b.Thm_GroundTheory_Global_cycHerbrand_unitsRep_eq_logLattice
-- name    : GroundTheory.Global.cycHerbrand_unitsRep_eq_logLattice
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-25T04:51:23.637721+00:00
-- url     : https://prove2.me/theorems/2f7b4ea9-5067-4100-83b2-f1dac3deeec0
-- title:
--   Global: cyc Herbrand units Rep eq log Lattice
-- statement:
--   The Global construction uses the cyc Herbrand units Rep eq log Lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/HerbrandQuotients/UnitsHerbrand.lean#L162-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/HerbrandQuotients/UnitsHerbrand.lean#L162-L176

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
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
variable [FiniteDimensional K L]
omit [NumberField K]

theorem GroundTheory.Global.cycHerbrand_unitsRep_eq_logLattice {σ : L ≃ₐ[K] L} (hσ : ∀ g, g ∈ Subgroup.zpowers σ) :
    cycHerbrand (unitsRep K L) σ = cycHerbrand (logLatticeRep K L) σ := by sorry
