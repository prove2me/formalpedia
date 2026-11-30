-- Prove2me | solution 1 for GlobalTheory.Ex.UnitNorm.mulq_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:54:07.90448+00:00
-- url     : https://prove2.me/submissions/3fcb21fb-0f96-4840-b3ed-3dd622612d76

import Mathlib
import Definitions.hex_fb.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CharZeroOfIsPrimitiveRoot
import Definitions.hex_8b.hex_56.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ArcVarZpowInjective
import Definitions.hex_1b.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NormValFUnit
import Theorems.hex_8e.hex_ea.Thm_GlobalTheory_Ex_UnitNorm_cubN_mem
import Theorems.hex_9a.hex_93.Thm_GlobalTheory_Ex_UnitNorm_dbl_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.UnitNorm
variable {C : Type} [NormedField C]
variable (N : NumD C) (hθ : ∀ x y u, N.θ x y u ∈ oneU C) (hσ : ∀ x, N.σ x ∈ oneU C) (hψ : ∀ χ, N.ψ χ ∈ oneU C)
include hθ
include hσ
namespace GlobalTheory.Ex.UnitNorm
theorem _root_.solution (n : ℕ) (x : N.A) : mulq N.θ N.σ n x ∈ oneU C :=
  prod_mem fun _ _ => div_mem (cubN_mem N hθ _ _ _ _) (pow_mem (dbl_mem N hθ hσ _) _)
end GlobalTheory.Ex.UnitNorm
