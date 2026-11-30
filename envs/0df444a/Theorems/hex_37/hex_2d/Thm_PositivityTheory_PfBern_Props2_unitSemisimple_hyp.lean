-- Prove2me | Theorems.hex_37.hex_2d.Thm_PositivityTheory_PfBern_Props2_unitSemisimple_hyp
-- name    : PositivityTheory.PfBern.Props2.unitSemisimple_hyp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:05:04.503502+00:00
-- url     : https://prove2.me/theorems/372d384d-aae1-595c-a637-34819cccb29b
-- title:
--   Props2: unit Semisimple hyp
-- statement:
--   The Props2 construction uses the unit Semisimple hyp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/BernsteinUnitaryProducts/IrreducibleAdmissibleReps/UnitaryAdmissibleComplements/UnitaryAdmissibleComplementHolds.lean#L33-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/BernsteinUnitaryProducts/IrreducibleAdmissibleReps/UnitaryAdmissibleComplements/UnitaryAdmissibleComplementHolds.lean#L33-L40

import Mathlib
import Definitions.hex_d7.hex_f5.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_IrreducibleAdmissibleReps_Assembly
import Definitions.hex_0e.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIrreducibleSubrepFixedOfUnitary
import Definitions.hex_66.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactOpenSubgroupsBasis
import Definitions.hex_95.hex_92.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_IrreducibleAdmissibleReps_UnitaryAdmissibleComplements_UnitaryAdmissibleComplementHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL
open PositivityTheory PositivityTheory.PfBern PositivityTheory.PfBern.Props2
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem PositivityTheory.PfBern.Props2.unitSemisimple_hyp {N : ℕ} {X : Type} [AddCommGroup X] [Module ℂ X]
    {π : Representation ℂ (GL (Fin N) k) X} (hπ : IsAdmissible π) (v : X) :
    ∃ K : Subgroup (GL (Fin N) k), (∀ g ∈ K, π g v = v) ∧ FiniteDimensional ℂ (fixed π K) ∧
      ∀ w, (Set.range fun g : K => π g w).Finite := by sorry
