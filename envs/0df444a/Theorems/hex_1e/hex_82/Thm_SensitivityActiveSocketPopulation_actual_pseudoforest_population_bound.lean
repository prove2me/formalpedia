-- Prove2me | Theorems.hex_1e.hex_82.Thm_SensitivityActiveSocketPopulation_actual_pseudoforest_population_bound
-- name    : SensitivityActiveSocketPopulation.actual_pseudoforest_population_bound
-- status  : Proved
-- author  : @yousofy
-- created : 2026-11-24T20:33:54.182482+00:00
-- url     : https://prove2.me/theorems/1e823791-a576-419b-a410-a92349916d8f
-- title:
--   Actual guard budgets imply the population-plus-zero bound
-- statement:
--   Consider paired guards on a finite row set, and suppose the internal relation covers distinct pairs. Let $Z\subseteq S$ be finite sets of rows. Each candidate in $S$ has a selected side passing the cutoff and at most one active guard; every vertex of $Z$ has zero active guards. Suppose every conflict-independent subset of $S$ has size at most $\alpha$. Then
--
--   $$|S|+|Z|\le3\alpha.$$
-- source:
--   Formalization for https://prove2.me/campaigns/block-sensitivity-vs-sensitivity; checked task source lean/Solutions/ActiveSocketPopulation.lean lines 122–160; SHA256 6e8333efc3b9b8eb8680beb3bc94111319da777a6d0eb3c7e01c963dc419e611; original campaign checkpoint SHA256 ed463039fb45e15e0e62a99e149dc811ac44ae8f790a5ae03ea5a7501f0639df.

import Definitions.hex_02.hex_28.Def_Sensitivity214439_PairedSemantic_Solutions_ActiveSocketMacroGeometry
import Definitions.hex_17.hex_9d.Def_Sensitivity214439_PairedSemantic_Solutions_TournamentSocketGuards
import Definitions.hex_e5.hex_d8.Def_Sensitivity214439_Phase0_Solutions_RankedBooleanConstruction
import Definitions.hex_85.hex_85.Def_Sensitivity214439_Phase0_Solutions_SocketGateConstruction
import Definitions.hex_6e.hex_12.Def_Sensitivity214439_Phase0_Solutions_TournamentGuardCoverage
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Fin
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

namespace SensitivityActiveSocketGeometry
end SensitivityActiveSocketGeometry
namespace SensitivityActiveSocketPopulation
end SensitivityActiveSocketPopulation
namespace SensitivityGraphPopulation
end SensitivityGraphPopulation
namespace SensitivityHighHeadGuardBridge
end SensitivityHighHeadGuardBridge
namespace SensitivityPseudoforest
end SensitivityPseudoforest
namespace SensitivityRankedConstruction
end SensitivityRankedConstruction


/-! Population inequalities with actual positive-socket and guard-count premises. -/
open SensitivityActiveSocketPopulation
open scoped Classical BigOperators
open SensitivityRankedConstruction SensitivityHighHeadGuardBridge
open SensitivityActiveSocketGeometry SensitivityGraphPopulation SensitivityPseudoforest
set_option autoImplicit false
variable {V M B I Color : Type} {L : ℕ}

theorem SensitivityActiveSocketPopulation.actual_pseudoforest_population_bound [Fintype M] [Fintype B]
    (row : RowFamily I Color L) (macroArc : M → M → Prop)
    (label : M → M → Bool) (internalArc : B → B → Prop)
    (hinternal : CoversPairs internalArc) (active : M × B → Bool)
    (s zeros : Finset (M × B)) (hzeros : zeros ⊆ s) (cutoff alpha : ℕ)
    (x : (((M × B) × Bool) × I) → Bool)
    (hactive : ∀ v ∈ s, passes row cutoff (socketInput x (v, active v)))
    (hbudget : ∀ v ∈ s,
      guardCount row (pairedTournamentGuards macroArc label internalArc) v cutoff x ≤ 1)
    (hzero : ∀ v ∈ zeros,
      guardCount row (pairedTournamentGuards macroArc label internalArc) v cutoff x = 0)
    (hcap : ∀ t ⊆ s, Independent macroArc label active t → t.card ≤ alpha) :
    s.card + zeros.card ≤ 3 * alpha := by sorry
