-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LineCech.uc_of_charts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T10:40:28.295274+00:00
-- url     : https://prove2.me/submissions/356716fc-7765-4054-ad25-2fc467fbf1dd

import Mathlib
import Definitions.hex_d5.hex_09.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_IsKumCoc
import Definitions.hex_f3.hex_a4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_CubicalStructures_CubeSymmetricSwapFirst
import Definitions.hex_6c.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_TwistingSheafOneChartEqPreimageStandardChart
import Definitions.hex_a1.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsLineDataTwistingSheaf
import Theorems.hex_c6.hex_6c.Thm_GlobalTheory_CompanionTheory_LineCech_res_top
import Theorems.hex_0d.hex_67.Thm_GlobalTheory_ProjSpace_O1_isLB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Semi (LB res)
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (PSpace)
open GlobalTheory.ProjSpace (chart O1 O1_isLB ratioUnit)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LineCech
namespace GlobalTheory.CompanionTheory.LineCech
theorem _root_.solution {X V : Scheme.{0}} {L : LB X} {j k : L.ι} (c : V ⟶ (L.U j).toScheme) (d : V ⟶ (L.U k).toScheme)
    (h : (c ≫ Sigma.ι (fun i => (L.U i).toScheme) j) ≫ fc L = (d ≫ Sigma.ι (fun i => (L.U i).toScheme) k) ≫ fc L)
    (e : ⊤ ≤ (c ≫ (L.U j).ι) ⁻¹ᵁ (L.U j ⊓ L.U k)) :
    uc h = pl (c ≫ (L.U j).ι) e (L.g j k) := by
  have hB : (⊤ : V.Opens) ≤ W2 (c ≫ Sigma.ι (fun i => (L.U i).toScheme) j)
      (d ≫ Sigma.ι (fun i => (L.U i).toScheme) k) (j, k) := fun v _ =>
    ⟨⟨c v, rfl⟩, ⟨d v, rfl⟩⟩
  have e1 := uc_spec h j k hB
  rw [res_top] at e1
  rw [e1, pl_congr (show (c ≫ Sigma.ι (fun i => (L.U i).toScheme) j) ≫ fc L = c ≫ (L.U j).ι by
    rw [Category.assoc, ι_fc])]
end GlobalTheory.CompanionTheory.LineCech
