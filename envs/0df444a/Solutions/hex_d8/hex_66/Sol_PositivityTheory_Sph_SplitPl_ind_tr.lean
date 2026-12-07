-- Prove2me | solution 1 for PositivityTheory.Sph.SplitPl.ind_tr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:38:39.075705+00:00
-- url     : https://prove2.me/submissions/4bd89b93-1700-47ba-b446-5a936991607f

import Definitions.hex_d0.hex_0f.Def_Development_WeilBound_ThetaLifts_SphericalLattices_HoweInert
import Definitions.hex_25.hex_ca.Def_Development_WeilBound_ThetaLifts_SphericalLattices_ExistsFixedSum
import Definitions.hex_f6.hex_94.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_PfDict
import Definitions.hex_3b.hex_ac.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfDict
import Definitions.hex_2b.hex_21.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfSurj
import Definitions.hex_67.hex_b1.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_ExistsExtZ
import Definitions.hex_85.hex_24.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_ExistsFull
import Definitions.hex_cb.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EventuallyCompSideMulEq
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_70.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalLatticeIndicatorFourier
import Definitions.hex_b9.hex_a4.Def_Development_WeilBound_ThetaLifts_SphericalLattices_SplitLoc
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Sph PositivityTheory.Sph.SplitPl
open scoped Matrix Topology
open NumberField IsDedekindDomain ValuativeRel GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes PositivityTheory.ThK
  GlobalTheory.SplitFlip PositivityTheory.KCo
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n d : ℕ}
namespace PositivityTheory.Sph.SplitPl
theorem _root_.solution {a b : ℕ} (A : Matrix (Fin a) (Fin b) k) :
    Set.indicator {Z : Matrix (Fin b) (Fin a) k | ∀ i j, Z i j ∈ 𝒪[k]} (fun _ => (1 : ℂ)) Aᵀ =
      Set.indicator {Z : Matrix (Fin a) (Fin b) k | ∀ i j, Z i j ∈ 𝒪[k]} (fun _ => (1 : ℂ)) A := by
  have e : (Aᵀ ∈ {Z : Matrix (Fin b) (Fin a) k | ∀ i j, Z i j ∈ 𝒪[k]}) ↔ (A ∈ {Z : Matrix (Fin a) (Fin b) k | ∀ i j, Z i j ∈ 𝒪[k]}) :=
    ⟨fun h i j => h j i, fun h i j => h j i⟩
  by_cases hA : A ∈ {Z : Matrix (Fin a) (Fin b) k | ∀ i j, Z i j ∈ 𝒪[k]}
  · rw [Set.indicator_of_mem hA, Set.indicator_of_mem (e.2 hA)]
  · rw [Set.indicator_of_notMem hA, Set.indicator_of_notMem (mt e.1 hA)]
end PositivityTheory.Sph.SplitPl
