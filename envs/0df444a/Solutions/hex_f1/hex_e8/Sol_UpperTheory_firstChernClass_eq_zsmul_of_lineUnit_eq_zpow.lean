-- Prove2me | solution 1 for UpperTheory.firstChernClass_eq_zsmul_of_lineUnit_eq_zpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T00:31:26.841347+00:00
-- url     : https://prove2.me/submissions/cf6931b6-af1f-4ae7-987a-1bb1c31364c8

import Definitions.hex_93.hex_a6.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_LineUnitBunF
import Definitions.hex_3f.hex_86.Def_Development_AutomorphicArithmetic_WhittakerHecke_FirstChernClassEqZsmulOfLineUnitEqZpow
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6


section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CrystallineSemistableComparison CrystallineSemistableComparison.Onto Simplicial UpperTheory.Gal.KunnethLefschetz UpperTheory.Gal.KunnethLefschetz.G
private theorem lineUnit_triv {E : Spc} (L : E ⟶ ofCat (glCat 1)) {U : Scheme.{0}} (y : Sx E 1 U) :
    lineUnit (L ≫ ofCatMap trivNat) y = 1 := by
  unfold lineUnit
  simp only [ofCatMap]
  have h : glMat ((ConcreteCategory.hom ((nerveMap (trivNat.app Γ(U, ⊤)).toFunctor).app (op ⦋1⦌)))
      ((ConcreteCategory.hom ((L.app (op ⦋1⦌)).app (op U))) y)) = 1 := rfl
  exact (congrArg Matrix.GeneralLinearGroup.det h).trans (map_one _)
end

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CrystallineSemistableComparison CrystallineSemistableComparison.Onto Simplicial UpperTheory.Gal.KunnethLefschetz UpperTheory.Gal.KunnethLefschetz.G
namespace UpperTheory
theorem _root_.solution :
    DivisorAdditivity → ∀ (q : ℕ) [NeZero q] {E : Spc} (L M : E ⟶ ofCat (glCat 1)) (ε : ℤˣ), Inv q E →
        (∀ (U : Scheme.{0}) (y : Sx E 1 U), lineUnit L y = lineUnit M y ^ (ε : ℤ)) → c1 q L = (ε : ℤ) • c1 q M := by
  intro hA q _ E L M ε hE hLM
  have add : ∀ (L M N : E ⟶ ofCat (glCat 1)), GlobalTheory.EtC.Inv q E →
      (∀ (U : Scheme) (x : Sx E 1 U), lineUnit N x = lineUnit L x * lineUnit M x) →
        c1 q N = c1 q L + c1 q M := fun L M N => (hA q).1 L M N
  set T := L ≫ ofCatMap trivNat with hT
  have hT1 : ∀ (U : Scheme.{0}) (y : Sx E 1 U), lineUnit T y = 1 := fun U y => lineUnit_triv L y
  have h0 := add T T T hE (fun U x => by rw [hT1 U x]; simp)
  have hc : c1 q T = 0 := left_eq_add.mp h0
  rcases Int.units_eq_one_or ε with rfl | rfl
  · have h1 := add M T L hE (fun U x => by rw [hLM U x, hT1 U x]; simp)
    rw [h1, hc, add_zero]
    simp
  · have h1 := add L M T hE (fun U x => by rw [hT1 U x, hLM U x]; simp)
    rw [hc] at h1
    simp only [Units.val_neg, Units.val_one, neg_smul, one_smul]
    exact eq_neg_of_add_eq_zero_left h1.symm
end UpperTheory
