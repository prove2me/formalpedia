-- Prove2me | solution 1 for GlobalTheory.EmptySecondBlockProd.evOne_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:30:26.394805+00:00
-- url     : https://prove2.me/submissions/34be85b7-9949-4e58-b18f-ff1726754e5d

import Definitions.hex_e3.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsLiftOfMemKO
import Definitions.hex_aa.hex_46.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GoodIdempotentFixesOfOnlySeriesOfLabelActs
import Definitions.hex_9a.hex_61.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroInertia_36e5d1c092e6294f
import Definitions.hex_a2.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ParabolicInductionEmptySecondIsSubquotientFirst
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.SplitRead GlobalTheory.PendOf GlobalTheory.LevelType
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.EmptySecondBlockProd
variable {c : Bool → ℕ} {r : ℕ}
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {W : Type} [AddCommGroup W] [Module ℂ W]
namespace GlobalTheory.EmptySecondBlockProd
theorem _root_.solution (f : (Σ j, Fin (c j)) ≃ Fin r) (hc : c true = 0)
    (ρ : Representation ℂ (Levi F (fun j => Fin (c j))) W) (x : IndSp f ρ) :
    evOne f hc ρ x = x.1.1 1 := rfl
end GlobalTheory.EmptySecondBlockProd
