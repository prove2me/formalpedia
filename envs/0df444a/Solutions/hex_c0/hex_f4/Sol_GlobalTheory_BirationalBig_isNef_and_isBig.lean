-- Prove2me | solution 1 for GlobalTheory.BirationalBig.isNef_and_isBig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T19:19:15.144562+00:00
-- url     : https://prove2.me/submissions/f3e2f25f-4955-49d4-9e59-9e54382e513f

import Mathlib
import Definitions.hex_d8.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HermSysHypOneLeLambdaZero
import Definitions.hex_6e.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IntegralBound
import Definitions.hex_55.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeImageBirationalLinearSystemEqSelfInt
import Definitions.hex_75.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNefAndIsBig
import Theorems.hex_d5.hex_fd.Thm_GlobalTheory_ImageDegree_degree_image_eq_topSelf
import Theorems.hex_41.hex_c0.Thm_GlobalTheory_ImageDegree_topologicalKrullDim_eq
import Theorems.hex_f0.hex_c9.Thm_GlobalTheory_IsGenerated_isNef_of_isProjOver
import Theorems.hex_17.hex_f3.Thm_GlobalTheory_Published_NefRiemannRoch_isBig_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.HermTools GlobalTheory.Vanishing GlobalTheory.Adelic GlobalTheory.HilbertSamuel GlobalTheory.ChowHt GlobalTheory.TangentOrigin
open GlobalTheory.IndefiniteRowSideFullHecke.RadicalPowers
open GlobalTheory.HSCore GlobalTheory.QCoh
open GlobalTheory
open GlobalTheory.HSShort GlobalTheory.HSChoice MvPolynomial
set_option autoImplicit false
open GlobalTheory GlobalTheory.BirationalBig
namespace GlobalTheory.BirationalBig
theorem _root_.solution : Quoted → ∀ (F : Type) [Field F] [NumberField F] (S : LinSys F), S.IsVariety → S.BasePointFree → S.Birational → IsNef F S.L ∧ IsBig F S.L := by
  intro Q F _ _ S hV hb hB
  have hstr : strHom F S.Y = S.str := strHom_eq fun _ => rfl
  have hproj : IsProjOver (strHom F S.Y) := hstr ▸ hV.proj
  have hnef : IsNef F S.L := IsGenerated.isNef_of_isProjOver ⟨S.N, S.b, hb⟩ hV.proj
  exact ⟨hnef, (Q.nef.2.2.isBig_iff hproj (GlobalTheory.ImageDegree.topologicalKrullDim_eq S hV) hnef).2
    (GlobalTheory.ImageDegree.degree_image_eq_topSelf Q F S hV hb hB).1⟩
end GlobalTheory.BirationalBig
