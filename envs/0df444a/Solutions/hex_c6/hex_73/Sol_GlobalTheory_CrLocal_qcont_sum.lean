-- Prove2me | solution 1 for GlobalTheory.CrLocal.qcont_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T03:08:42.658732+00:00
-- url     : https://prove2.me/submissions/e4474030-fb0c-4b87-8f00-807dc92fa3d7

import Mathlib
import Definitions.hex_b1.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TriDefs
import Definitions.hex_c1.hex_b0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_AdmProd
import Definitions.hex_d3.hex_33.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_AdmSub
import Definitions.hex_f5.hex_0c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_ExistsCrOfFinset

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal Module UpperTheory.V.Loc UpperTheory.V.U3 UpperTheory.V.Alg IsLocalRing Polynomial Topology
open GlobalTheory GlobalTheory.CrLocal
variable {l : ℕ} [Fact l.Prime] {G : Type} [Group G] [TopologicalSpace G]
namespace GlobalTheory.CrLocal
theorem _root_.solution {X V ι : Type} [Fintype ι] [TopologicalSpace X] [AddCommGroup V] [Module ℚ_[l] V] {c : ι → X → V}
    (hc : ∀ i, QCont l (c i)) : QCont l fun x => ∑ i, c i x := by
  letI := moduleTopology ℚ_[l] V
  haveI : IsModuleTopology ℚ_[l] V := ⟨rfl⟩
  haveI : ContinuousAdd V := IsModuleTopology.toContinuousAdd ℚ_[l] V
  exact continuous_finset_sum _ fun i _ => hc i
end GlobalTheory.CrLocal
