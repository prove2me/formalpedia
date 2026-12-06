-- Prove2me | solution 2 for GlobalTheory.LagVac.ind_mem_SB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T18:48:20.326222+00:00
-- url     : https://prove2.me/submissions/b5eaf572-3b5d-4ab8-aa16-19219a533402

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_0d.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchwartzBruhatMatrixTranslationModulationIrreduc
import Definitions.hex_1e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSchroedingerEigenvectorCompactCocycle
import Definitions.hex_9c.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerOperatorHeisenbergPreservesSchwartzBStatement
import Definitions.hex_2e.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsVacuumTransverseLagrangianLocalField
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_ae.hex_b8.Thm_GlobalTheory_SplitWeil_t2Space
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix
open GlobalTheory GlobalTheory.LagVac
open GlobalTheory.WeilM GlobalTheory.VacLoc
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {κ : Type} [Fintype κ]
namespace GlobalTheory.LagVac
theorem _root_.solution : Set.indicator {y : κ → k | ∀ r, y r ∈ 𝒪[k]} (fun _ => (1 : ℂ)) ∈ SB (κ → k) := by
  classical
  haveI : T2Space k := GlobalTheory.SplitWeil.t2Space k
  have e : {y : κ → k | ∀ r, y r ∈ 𝒪[k]} = Set.pi Set.univ fun _ : κ => (𝒪[k] : Set k) := by
    ext y; exact ⟨fun h r _ => h r, fun h r => h r trivial⟩
  have hK : IsCompact {y : κ → k | ∀ r, y r ∈ 𝒪[k]} := by
    rw [e]; exact isCompact_univ_pi fun _ => IsNonarchimedeanLocalField.isCompact_closedBall k 1
  have ho : IsOpen {y : κ → k | ∀ r, y r ∈ 𝒪[k]} := by
    rw [e]; exact isOpen_set_pi Set.finite_univ fun _ _ => Valuation.isOpen_integer
  refine ⟨(IsLocallyConstant.iff_exists_open _).2 fun x => ?_, HasCompactSupport.intro hK fun x hx => ?_⟩
  · by_cases hx : x ∈ {y : κ → k | ∀ r, y r ∈ 𝒪[k]}
    · exact ⟨_, ho, hx, fun y hy => by rw [Set.indicator_of_mem hy, Set.indicator_of_mem hx]⟩
    · exact ⟨_, hK.isClosed.isOpen_compl, hx, fun y hy => by
        rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hx]⟩
  · exact Set.indicator_of_notMem hx _
end GlobalTheory.LagVac
