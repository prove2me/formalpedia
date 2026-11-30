-- Prove2me | solution 1 for GlobalTheory.ZH.TorsionSection.crd_generic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T06:44:18.828377+00:00
-- url     : https://prove2.me/submissions/4331c2e9-79c1-46be-ae86-b0e5a3a7e78e

import Mathlib
import Definitions.hex_9d.hex_0d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_LinCombTrivG
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_f2.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitCharts
import Definitions.hex_a6.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsNeZeroOfLe
import Definitions.hex_0d.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionValuesCoordsOperatorPermuteStatement
import Definitions.hex_65.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFactorClosedImmersionDensePointsStatement
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_b2.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSectionExtendingTorsionPointsSupport
import Theorems.hex_a7.hex_d8.Thm_GlobalTheory_ZH_CrdCalc_crd_exists
import Theorems.hex_1d.hex_62.Thm_GlobalTheory_ZH_CrdCalc_crd_smul
import Theorems.hex_fc.hex_19.Thm_GlobalTheory_ZH_CrdCalc_crd_unique
import Theorems.hex_67.hex_8c.Thm_GlobalTheory_ZH_RatModel_val_mul
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull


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
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.TorsionSection
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω} {ρ : S.Real} {M : RatModel o Ω}
  {U₀ : M.Z.Opens} {EE : M.Lat S.J}
namespace GlobalTheory.ZH.TorsionSection
theorem _root_.solution (Q : Clos ρ M U₀ EE) (a : S.Gam) (l : Q.Λ) {t : Ω} (ht : t ≠ 0)
    (x : Sp Ω ⟶ (Q.P.hom ⁻¹ᵁ Q.W l).toScheme) (hx : x ≫ (Q.P.hom ⁻¹ᵁ Q.W l).ι ≫ Q.P.hom = M.pt)
    (hc : Crd Q.O1 Q.st (x ≫ (Q.P.hom ⁻¹ᵁ Q.W l).ι) (S.ev a)) :
    Crd (Q.O1.pull (Q.P.hom ⁻¹ᵁ Q.W l).ι) (Q.σ l) x (fun k => (Q.B l k ⬝ᵥ S.ev a) / t) := by
  obtain ⟨w, hw⟩ := CrdCalc.crd_exists (LB.isLB_pull Q.isLB (Q.P.hom ⁻¹ᵁ Q.W l).ι) (Q.σ l) x
  have h1 := Q.rel l Ω x w hw
  rw [hx] at h1
  obtain ⟨c, hc⟩ := CrdCalc.crd_unique h1 hc
  have e3 : (Q.c l).map (valR M.pt (Q.W l)) * Q.B l = 1 := Q.c_inv l
  have e4 := mul_eq_one_comm.1 e3
  have e5 : S.ev a = (c : Ω) • ((Q.c l).map (valR M.pt (Q.W l))).mulVec w := funext hc
  have e6 : (Q.B l).mulVec (S.ev a) = (c : Ω) • w := by
    rw [e5, Matrix.mulVec_smul, Matrix.mulVec_mulVec, e4, Matrix.one_mulVec]
  have := CrdCalc.crd_smul ((Units.mk0 t ht)⁻¹ * c) hw
  convert this using 2 with k
  have e7 : Q.B l k ⬝ᵥ S.ev a = c * w k := congrFun e6 k
  rw [e7, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0, div_eq_inv_mul, _root_.mul_assoc]
end GlobalTheory.ZH.TorsionSection
