-- Prove2me | solution 1 for GlobalTheory.TorusRM.LamAdd.lamUnif_fr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-15T22:40:22.026197+00:00
-- url     : https://prove2.me/submissions/9e220efb-fa94-46ab-9da6-346e72cf1471

import Mathlib
import Definitions.hex_be.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HilbertKodairaSpencer_8676c4eff2219fde
import Definitions.hex_5f.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAHOfIsFactorAH
import Definitions.hex_1d.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaNonvanishingBundleGenerated
import Definitions.hex_85.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductAbelianUniformization
import Definitions.hex_fa.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_DifferentiableOnProdOfForall
import Definitions.hex_96.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LbIsoOfSameFactor
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_c6.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsFactorAHLamDiag
import Definitions.hex_50.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFormsAddOfFactorProduct
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_d8.hex_02.Thm_GlobalTheory_KeyKa_KoszulEx_Resolves_ex


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj TensorProduct NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult GlobalTheory.TorusRM
open scoped nonZeroDivisors
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TorusRM GlobalTheory.TorusRM.LamAdd
open GlobalTheory.ProdUnifSq
variable {A : Over (Sp ℂ)} [GrpObj A] {g : ℕ}
namespace GlobalTheory.TorusRM.LamAdd
theorem _root_.solution [IsCommMonObj A] {L L₁ : LB A.left} (u₁ : HolUnif A L₁ g) (u : HolUnif A L g) (hex : u.ex = u₁.ex)
    (j : (abelian₂ A L).ι) (z : Fin (g + g) → ℂ) :
    (lamUnif u₁ u hex).fr j z = ∏ I, u.fr (j I) (cmap g I z) ^ ε I := rfl
end GlobalTheory.TorusRM.LamAdd
