-- Prove2me | solution 1 for GlobalTheory.ZH.gm_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:23:59.029969+00:00
-- url     : https://prove2.me/submissions/16541119-cd6f-4536-9254-1a8239c03821

import Mathlib
import Definitions.hex_23.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PullChartIsLB
import Definitions.hex_9d.hex_0d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_LinCombTrivG
import Definitions.hex_99.hex_e4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocal
import Definitions.hex_28.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LocallyOfFinitePresentationDiagMap
import Definitions.hex_2c.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsSplitExtDatumOfSplitTorusExtension
import Definitions.hex_45.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ShortSquareFormIff
import Theorems.hex_9b.hex_90.Thm_GlobalTheory_ZH_gm_good
import Theorems.hex_8d.hex_ea.Thm_GlobalTheory_ZH_big_one_three_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.ZH
attribute [local instance] SplitExt.free SplitExt.finite
namespace GlobalTheory.ZH
theorem _root_.solution (k : Type) [Field k] :
    ∃ (Φ : FibPre k) (q : QuadraticMap ℤ Φ.E.X ℝ) (J : Type) (_ : Fintype J) (cls : J → Φ.E.X)
      (F : J → (Φ.H 1).Sec) (π : Φ.Pol 81), Φ.Good 81 q cls F ∧ Fintype.card J = 81 ∧
        π.PB.g + Module.finrank ℤ Φ.E.X = 1 ∧ Big 1 81 19683 :=
  ⟨torusFib k ℤ, squareForm, Finset.Icc (-((40 : ℕ) : ℤ)) (40 : ℕ), inferInstance, _, _, torusPol k ℤ 81, gm_good k 40,
    by simp, by
      show 0 + Module.finrank ℤ ℤ = 1
      simp, big_one_three_pow⟩
end GlobalTheory.ZH
