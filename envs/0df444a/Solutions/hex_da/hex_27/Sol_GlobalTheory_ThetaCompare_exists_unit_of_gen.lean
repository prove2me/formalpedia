-- Prove2me | solution 1 for GlobalTheory.ThetaCompare.exists_unit_of_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T05:33:16.425856+00:00
-- url     : https://prove2.me/submissions/406c4e17-a753-40d2-81a9-28ceb378bf2d

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_17.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_RigGen
import Definitions.hex_bd.hex_97.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfLocalOnBase
import Definitions.hex_b4.hex_32.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueWeilIs
import Definitions.hex_5a.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsIffCommIsOfAndLiftSubsingleton
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SymmetricLiftOddOrderExistsUnique
import Definitions.hex_1d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaPtEqUnitMulTh
import Theorems.hex_56.hex_bf.Thm_GlobalTheory_ThetaCompare_liftFun_mul
import Theorems.hex_27.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_unique
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans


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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ThetaCompare
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] {L : LB A.left} {T : Over S}
namespace GlobalTheory.ThetaCompare
theorem _root_.solution {th th₁ : LB.Sec (LPow A L 1 T)} (h : IsGenSec A L 1 th)
    (h₁ : IsSecBasis _ (fun _ : Fin 1 => th₁)) : ∃ r : Γ(T.left, ⊤)ˣ, ∀ j, th.f j = liftFun A _ r * th₁.f j := by
  obtain ⟨r, hr⟩ := h th₁
  obtain ⟨r', hr', -⟩ := h₁ th
  have e : ∀ j, th.f j = liftFun A _ (r' 0) * th₁.f j := fun j => (hr' j).trans (Fin.sum_univ_one _)
  have q : (fun _ : Fin 1 => r * r' 0) = fun _ => 1 := (h₁ th₁).unique
    (fun j => Eq.trans (by rw [liftFun_mul, _root_.mul_assoc, ← e, ← hr]) (Fin.sum_univ_one
      (fun _ => liftFun A _ (r * r' 0) * th₁.f j)).symm)
    (fun j => by simp)
  exact ⟨Units.mkOfMulEqOne (r' 0) r ((mul_comm _ _).trans (congrFun q 0)), e⟩
end GlobalTheory.ThetaCompare
