-- Prove2me | solution 1 for GlobalTheory.PhiGam.PolarCount.gens
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:20:54.96186+00:00
-- url     : https://prove2.me/submissions/b152f962-9958-463f-8598-5486dc49a496

import Mathlib
import Definitions.hex_5d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesOneAddConstMulXMulInv
import Definitions.hex_45.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GammaConditionShiftAndDivVariableMemStatement
import Definitions.hex_95.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GenEigenMultiplicityLaurentShiftEqSumSenStatement
import Definitions.hex_e2.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NabBijectiveWindow
import Definitions.hex_7d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PolarPartFinrankAddSenWeightsLeRank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PhiGam GlobalTheory.PhiGam.PolarCount
open scoped LaurentSeries PowerSeries
open GlobalTheory.PhiGam Module
variable {k : Type} [Field k] {V : Type} [AddCommGroup V] [Module k⸨X⸩ V] [Module k⟦X⟧ V] [Module k V]
  [IsScalarTower k⟦X⟧ k⸨X⸩ V] [IsScalarTower k k⸨X⸩ V] [IsScalarTower k k⟦X⟧ V]
namespace GlobalTheory.PhiGam.PolarCount
theorem _root_.solution [FiniteDimensional k⸨X⸩ V] (N : Submodule k⟦X⟧ V) (hN : N.FG) :
    ∃ (n : ℕ) (e : Fin n → V), n ≤ finrank k⸨X⸩ V ∧ Submodule.span k⟦X⟧ (Set.range e) = N := by
  have : Module.Finite k⟦X⟧ N := Module.Finite.iff_fg.2 hN
  have : Module.IsTorsionFree k⟦X⟧ V := Module.IsTorsionFree.trans_faithfulSMul k⟦X⟧ k⸨X⸩ V
  have : Module.Free k⟦X⟧ N := inferInstance
  let b := Module.finBasis k⟦X⟧ N
  refine ⟨_, N.subtype ∘ b, ?_, ?_⟩
  · have hli : LinearIndependent k⟦X⟧ (N.subtype ∘ b) := b.linearIndependent.map' _ N.ker_subtype
    have := ((LinearIndependent.iff_fractionRing k⟦X⟧ k⸨X⸩).1 hli).fintype_card_le_finrank
    simpa using this
  · rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]
end GlobalTheory.PhiGam.PolarCount
