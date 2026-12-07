-- Prove2me | solution 1 for GlobalTheory.T.exists_form_outside_imageIdeal_vanishing_on_boundary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T19:09:25.532919+00:00
-- url     : https://prove2.me/submissions/157f0bd0-66b2-47fb-a210-081ede1f7568

import Mathlib
import Definitions.hex_34.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFormOutsideImageIdealVanishingOnBoundary
import Definitions.hex_d8.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HermSysHypOneLeLambdaZero
import Definitions.hex_47.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AevalEqZeroOfMemConeIdeal
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_4d.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFormOutsideImageIdealVanishingOnBoundaryStatement
import Theorems.hex_b9.hex_7f.Thm_GlobalTheory_BoundaryForm_exists_form_vanishing
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial ReciprocityTheory.MultiplicativeHeights CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.ChowHt GlobalTheory.Adelic GlobalTheory.HSCore GlobalTheory.HSChoice GlobalTheory.HSShort
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (T : Tuple F), T.IsGeometric → T.Birational → ∃ (d : ℕ) (g : MvPolynomial (Fin T.N) F), g.IsHomogeneous d ∧ g ∉ T.imageIdeal ∧ ∀ (K : Type) [Field K] [Algebra F K] (x : T.Pt K), ptOf x.1 ∈ T.bd → aeval (T.coords x.1) g = 0 := by
  first | exact @GlobalTheory.BoundaryForm.exists_form_vanishing | exact GlobalTheory.BoundaryForm.exists_form_vanishing | (intros; apply GlobalTheory.BoundaryForm.exists_form_vanishing <;> assumption)
end _root_.GlobalTheory.T
