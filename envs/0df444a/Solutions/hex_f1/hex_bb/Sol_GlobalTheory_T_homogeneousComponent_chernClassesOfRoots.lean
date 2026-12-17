-- Prove2me | solution 1 for GlobalTheory.T.homogeneousComponent_chernClassesOfRoots
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T08:25:23.737266+00:00
-- url     : https://prove2.me/submissions/9abafe2b-c514-48da-b3c9-1ab94f616e0e

import Mathlib
import Definitions.hex_77.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HomogeneousComponentChernClassesOfRoots
import Mathlib
import Definitions.hex_e7.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootToFlag
import Definitions.hex_7c.hex_76.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HomogeneousComponentChernClassesOfRootsStatement
import Theorems.hex_cf.hex_6f.Thm_GlobalTheory_GrassComp_homogeneousComponent_chernRoots
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.GoodMetric GlobalTheory.LieBase GlobalTheory.GrassTop
open Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {ι : Type} (m : ι → ℕ) (Q : MvPolynomial (ι × ℕ) ℝ) (d : ℕ), homogeneousComponent d (chernRoots m Q) = chernRoots m (weightedHomogeneousComponent Prod.snd d Q) := by
  first | exact @GlobalTheory.GrassComp.homogeneousComponent_chernRoots | exact GlobalTheory.GrassComp.homogeneousComponent_chernRoots | (intros; apply GlobalTheory.GrassComp.homogeneousComponent_chernRoots <;> assumption)
end _root_.GlobalTheory.T
