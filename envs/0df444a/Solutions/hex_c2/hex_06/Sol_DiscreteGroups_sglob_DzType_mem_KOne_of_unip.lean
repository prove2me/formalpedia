-- Prove2me | solution 1 for DiscreteGroups.sglob.DzType.mem_KOne_of_unip
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T03:36:07.132738+00:00
-- url     : https://prove2.me/submissions/c7b717e8-c091-4d2a-a583-dfd1d52668bb

import Mathlib
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_01.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__NotIsGenericDetRepTwo_461173a5118a9903
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_fa.hex_be.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ValuationDetOfMemKO
import Definitions.hex_3e.hex_e7.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGenMat
import Theorems.hex_90.hex_3c.Thm_GlobalTheory_SmGL_mem_unipB
import Theorems.hex_30.hex_b8.Thm_GlobalTheory_StepData_mem_KOne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.Whittaker GlobalTheory.SplitWeil ValuativeRel Matrix
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {m : ℕ}
namespace DiscreteGroups.sglob.DzType
theorem _root_.solution {u : GL (Fin m) k} (hu : u ∈ unipB k (Fin m))
    (h : ∀ i j, i < j → valuation k ((u : Matrix (Fin m) (Fin m) k) i j) < 1) : u ∈ KOne k (Fin m) := by
  refine GlobalTheory.StepData.mem_KOne.2 fun i j => ?_
  rcases lt_trichotomy i j with hij | rfl | hij
  · simpa [Matrix.sub_apply, Matrix.one_apply_ne hij.ne] using h i j hij
  · simp [Matrix.sub_apply, ((mem_unipB _).1 hu).2 i]
  · simp [Matrix.sub_apply, Matrix.one_apply_ne hij.ne', ((mem_unipB _).1 hu).1 i j hij]
end DiscreteGroups.sglob.DzType
