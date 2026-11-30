-- Prove2me | solution 1 for GlobalTheory.DescendedPrincipal.weilIs_of_ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:37:40.062599+00:00
-- url     : https://prove2.me/submissions/f7e4539b-3345-4840-a503-1c9d1425ecd5

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_15.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PrimitiveCocycle
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_90.hex_42.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsAlternatingSkewNatural
import Definitions.hex_d5.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueDescendOfTorsionInvariant
import Definitions.hex_23.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsIsGenTranslDiffComp
import Definitions.hex_08.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGenMovePow
import Definitions.hex_e7.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaOfTranslDiff
import Theorems.hex_f0.hex_a1.Thm_GlobalTheory_DescendedPrincipal_weilIs_of_lam_iso
import Theorems.hex_e9.hex_d4.Thm_GlobalTheory_DescendedPrincipal_lbIso_pull_id
import Theorems.hex_84.hex_20.Thm_GlobalTheory_WeilIsogeny_weilIs_pull_hom
import Theorems.hex_c0.hex_42.Thm_ReciprocityTheory_ChartRestriction_G_DVR_linComb_isLB
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open TopologicalSpace
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.DescendedPrincipal
open CommutatorPairing
variable {k : Type} [Field k] {P : PolAV (Sp k)} {n : ℕ} {B : Over (Sp k)} [GrpObj B] {ψ : P.A ⟶ B} [IsMonHom ψ]
  {M : LB B.left}
namespace GlobalTheory.DescendedPrincipal
theorem _root_.solution (hG : GlobalFnsSt) (hM : M.IsLB)
    (hw : LBIso (abelian₂ P.A (lbPow P.L n)) (abelian₂ P.A (M.pull ψ.left))) {T : Over (Sp k)} {x c : T ⟶ P.A}
    (hx : WeilIs B M 1 (x ≫ ψ) 1 1) (hc : c ≫ ψ = 1) : WeilIs P.A P.L n x c 1 := by
  have hM' : (M.pull ψ.left).IsLB := DVR.linComb_isLB _ hM _ _
  have hN : (lbPow P.L n).IsLB := DVR.linComb_isLB _ P.isLB _ _
  have h₁ : WeilIs P.A (M.pull ψ.left) 1 x c 1 :=
    WeilIsogeny.weilIs_pull_hom (d := 1) (n := 1) hG P.isAb hM' hM ψ (lbIso_pull_id hM') (hc.symm ▸ hx)
  have h₂ := weilIs_of_lam_iso hG P.isAb hN hM' hw h₁
  have h₃ := WeilIsogeny.weilIs_pull_hom (d := n) (n := 1) (x := x) (y := c) (c := 1) hG P.isAb P.isLB hN (𝟙 P.A)
    (lbIso_pull_id hN).symm (by rwa [Category.comp_id, Category.comp_id])
  rwa [_root_.one_mul] at h₃
end GlobalTheory.DescendedPrincipal
