-- Prove2me | solution 1 for GlobalTheory.T.torsionPoint_extends_over_normal_domain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T11:24:03.800094+00:00
-- url     : https://prove2.me/submissions/2d39b558-7ca9-4f44-86c7-20def4ed7878

import Mathlib
import Definitions.hex_e6.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPointExtendsOverNormalDomain
import Mathlib
import Definitions.hex_b5.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefTwistPull
import Definitions.hex_b5.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPointExtendsOverNormalDomainStatement
import Theorems.hex_fb.hex_c9.Thm_GlobalTheory_Poinc_Tors_torsion_extend
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.ZH
open GlobalTheory.Poinc.Tors
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Laws → ∀ (R : Type) [CommRing R] [IsDomain R], IsNoetherianRing R → IsIntegrallyClosed R → ∀ (P : PolAV (Spec (CommRingCat.of R))) (N : ℕ), 1 ≤ N → ∀ x : TF (R := R) (FractionRing R) ⟶ P.A, x ^ N = 1 → ∃ b : 𝟙_ (Over (Spec (CommRingCat.of R))) ⟶ P.A, b ^ N = 1 ∧ x = toUnit _ ≫ b := by
  first | exact @GlobalTheory.Poinc.Tors.torsion_extend | exact GlobalTheory.Poinc.Tors.torsion_extend | (intros; apply GlobalTheory.Poinc.Tors.torsion_extend <;> assumption)
end _root_.GlobalTheory.T
