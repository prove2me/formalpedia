-- Prove2me | solution 1 for GlobalTheory.AV.AbVar.hom_torsionFree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T07:15:51.899408+00:00
-- url     : https://prove2.me/submissions/4680b295-cadf-45d3-bd54-db28d5b51242

import Mathlib
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_ec.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CancelOfSurjectiveAbelianVarietyHomStatement
import Definitions.hex_70.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyIntCastSmulIsogenyDegreeStatement
import Definitions.hex_cd.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomTorsionFree
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_a5.hex_c6.Thm_GlobalTheory_T_abelianVariety_intCast_smul_isogeny_degree
import Theorems.hex_c1.hex_df.Thm_GlobalTheory_T_cancel_of_surjective_abelianVarietyHom
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HTLat GlobalTheory.Published.AbVarRed GlobalTheory.CechPic GlobalTheory.AV GlobalTheory.AV.AbVar
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AV GlobalTheory.AV.AbVar
namespace GlobalTheory.AV.AbVar
theorem _root_.solution : ∀ (K : Type) [Field K] (A B : AbVar K) (n : ℤ) (f : A ⟶ B), n ≠ 0 → n • f = 0 → f = 0 := by
  intro K _ A B n f hn h
  have hs := (GlobalTheory.T.abelianVariety_intCast_smul_isogeny_degree K A n hn).1.2
  refine GlobalTheory.T.cancel_of_surjective_abelianVarietyHom K A A (n • 𝟙 A) hs B f 0 ?_
  rw [Preadditive.zsmul_comp, Category.id_comp, Limits.comp_zero, h]
end GlobalTheory.AV.AbVar
