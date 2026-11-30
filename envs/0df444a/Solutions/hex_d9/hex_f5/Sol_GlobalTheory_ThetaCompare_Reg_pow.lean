-- Prove2me | solution 1 for GlobalTheory.ThetaCompare.Reg.pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T12:25:00.368716+00:00
-- url     : https://prove2.me/submissions/6ba68595-048c-4c85-8c31-0cf5aa61296b

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_17.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_RigGen
import Definitions.hex_bd.hex_97.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfLocalOnBase
import Definitions.hex_b4.hex_32.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueWeilIs
import Definitions.hex_5a.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsIffCommIsOfAndLiftSubsingleton
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SymmetricLiftOddOrderExistsUnique
import Definitions.hex_1d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaPtEqUnitMulTh
import Theorems.hex_7e.hex_d0.Thm_GlobalTheory_ThetaCompare_Reg_mul
import Theorems.hex_ec.hex_e8.Thm_GlobalTheory_ThetaCompare_Reg_inv
import Theorems.hex_11.hex_ca.Thm_GlobalTheory_ThetaCompare_Reg_congr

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
variable {y : T.left} {J : (T.left ⟶ A.left) → L.ι}
  {w w' : ∀ (U : Type) [CommGroup U], ((T ⊗ A ⟶ A) → U) → U} {F F' : (T ⟶ A) → (T.left.presheaf.stalk y)ˣ}
namespace GlobalTheory.ThetaCompare
namespace Reg
theorem _root_.solution (hJ : Good L y J) (h : Reg L y J w F) (n : ℕ) :
    Reg L y J (fun U _ h => w U h ^ n) (fun z => F z ^ n) := by
  induction n with
  | zero => exact (h.mul hJ h.inv).congr (fun U _ h => by simp) (fun z => by simp)
  | succ n ih => exact (ih.mul hJ h).congr (fun U _ h => (pow_succ _ _).symm) (fun z => (pow_succ _ _).symm)
end Reg
end GlobalTheory.ThetaCompare
