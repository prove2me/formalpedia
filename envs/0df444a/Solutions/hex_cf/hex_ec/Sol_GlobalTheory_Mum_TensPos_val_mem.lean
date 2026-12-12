-- Prove2me | solution 1 for GlobalTheory.Mum.TensPos.val_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T10:22:10.234106+00:00
-- url     : https://prove2.me/submissions/33d64bcc-3292-42e8-917b-3e464af3c17e

import Mathlib
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_10.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteEvenCubicalValuesNotMemMaximalIdealPowStatement
import Definitions.hex_01.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvenCubicalTensorPosDefFormPositiveStatement
import Definitions.hex_27.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUnitValEqMul
import Definitions.hex_57.hex_04.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PsiInIffScalarMem
import Definitions.hex_56.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PsiScalarsRelationsUpToBaseUnits
import Definitions.hex_b7.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorDataPsiMemMaximalIdealTendstoZero
import Theorems.hex_49.hex_7d.Thm_GlobalTheory_Mum_TensPos_gm_mem
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_f3.hex_f9.Thm_GlobalTheory_ZH_RatModel_IsHom_comp_id


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum GlobalTheory.UU
noncomputable section
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.TensPos
variable {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R]
open GlobalTheory.PsiScalUnit
namespace GlobalTheory.Mum.TensPos
theorem _root_.solution (P : PolAV (Spec (CommRingCat.of R))) (z : (TK R).left) {J : ((TK R).left ⟶ P.A.left) → P.L.ι}
    (hJ : ∀ p : Spec (CommRingCat.of R) ⟶ P.A.left, p ≫ P.A.hom = 𝟙 _ → p (closedPoint R) ∈ P.L.U (J (jK R ≫ p)))
    (c : 𝟙_ (Over (Spec (CommRingCat.of R))) ⟶ P.A) (e : ℤ)
    (t : LB.Gen (LB.LinComb P.L (K := PUnit) (fun _ => c.left) (fun _ => e))) :
    val t (toUnit (TK R)).left z J ∈ unitsS z := by
  have := gm_mem z (𝟙 _) (LB.wchart P.L (fun _ : PUnit => c.left) (fun _ => J (jK R ≫ c.left)))
    (Set.mem_iInter.2 fun _ => hJ c.left (Over.w c)) (t.s (fun _ => J (jK R ≫ c.left)))
  rw [Category.comp_id] at this
  exact this
end GlobalTheory.Mum.TensPos
