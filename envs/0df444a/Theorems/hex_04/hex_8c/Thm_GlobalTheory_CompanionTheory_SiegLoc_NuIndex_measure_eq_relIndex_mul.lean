-- Prove2me | Theorems.hex_04.hex_8c.Thm_GlobalTheory_CompanionTheory_SiegLoc_NuIndex_measure_eq_relIndex_mul
-- name    : GlobalTheory.CompanionTheory.SiegLoc.NuIndex.measure_eq_relIndex_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T18:11:57.568717+00:00
-- url     : https://prove2.me/theorems/048cd4de-dc93-5b0a-999c-134261bef302
-- title:
--   Nu Index: measure eq rel Index mul
-- statement:
--   The Nu Index construction uses the measure eq rel Index mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MultiplicityLevelFormula.lean#L16-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MultiplicityLevelFormula.lean#L16-L38

import Mathlib
import Definitions.hex_a3.hex_d6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_CProps
import Definitions.hex_7a.hex_d2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassOrder_SelfDualMeasureSFinite
import Definitions.hex_1f.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicLocalCompactness_T2SpaceTensorProductFiniteExtension
import Definitions.hex_f3.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MultiplicityLevelFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegLoc GlobalTheory.CompanionTheory.SiegLoc.NuIndex
open MeasureTheory
variable {V : Type} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [MeasurableSpace V] [BorelSpace V]

theorem GlobalTheory.CompanionTheory.SiegLoc.NuIndex.measure_eq_relIndex_mul (μ : Measure V) [μ.IsAddLeftInvariant] (K H : AddSubgroup V)
    (hle : H ≤ K) (ho : IsOpen (H : Set V)) (hi : H.relIndex K ≠ 0) :
    μ K = (H.relIndex K : ENNReal) * μ H := by sorry
