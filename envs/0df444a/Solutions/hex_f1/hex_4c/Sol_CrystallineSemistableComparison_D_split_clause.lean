-- Prove2me | solution 1 for CrystallineSemistableComparison.D.split_clause
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T17:55:41.361052+00:00
-- url     : https://prove2.me/submissions/d43252b0-4832-45d0-abb8-ce8a0bbbe3e2

import Mathlib
import Definitions.hex_82.hex_bf.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_PfFrom
import Definitions.hex_9b.hex_32.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_TestOfPre
import Definitions.hex_eb.hex_f4.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_SplitClause
import Theorems.hex_11.hex_9f.Thm_CrystallineSemistableComparison_Auxfb_hom_ext
import Theorems.hex_65.hex_7d.Thm_CrystallineSemistableComparison_D_isRt_rt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory TensorProduct GroundTheory.PAdicHodge CrystallineSemistableComparison.CH
open CrystallineSemistableComparison CrystallineSemistableComparison.D
variable (l : ℕ) [Fact l.Prime]
namespace CrystallineSemistableComparison.D
theorem _root_.solution (A : PfC l (Ob l)) (B : Type) [CommRing B] [Algebra (Ob l) B] [Algebra A.obj B]
    [IsScalarTower (Ob l) A.obj B] (hB : Pf l B) (hS : Splits l (algebraMap (Ob l) A.obj (rt l 0)) (algebraMap A.obj B)) :
    ∀ (t : Test l) (x : A ⟶ (testι l ⋙ toPf l).obj t), ∃ y : pfOb (R := Ob l) B hB ⟶ (testι l ⋙ toPf l).obj t, pfFrom A B hB ≫ y = x := by
  intro t x
  let xa : A.obj →ₐ[Ob l] t.obj.A := x.hom.hom
  have hPf : Pf l t.obj.A := ⟨t.obj.natCast_l, t.obj.perf.bijective_frobenius⟩
  have hV : VAL ((xa : A.obj →+* t.obj.A) (algebraMap (Ob l) A.obj (rt l 0))) := by
    have e : (xa : A.obj →+* t.obj.A) (algebraMap (Ob l) A.obj (rt l 0)) = t.obj.pi := by
      change xa (algebraMap (Ob l) A.obj (rt l 0)) = t.obj.s (pFlat l)
      rw [xa.commutes, ← (isRt_rt l).2]; rfl
    rw [e]; exact t.property.2
  obtain ⟨y, hy⟩ := hS t.obj.A (xa : A.obj →+* t.obj.A) hPf t.property.1 hV
  let ya : B →ₐ[Ob l] t.obj.A :=
    { y with
      commutes' := fun c => by
        change y (algebraMap (Ob l) B c) = algebraMap (Ob l) t.obj.A c
        rw [IsScalarTower.algebraMap_apply (Ob l) A.obj B c, ← RingHom.comp_apply, hy]
        exact xa.commutes c }
  refine ⟨ObjectProperty.homMk (CommAlgCat.ofHom ya), ?_⟩
  apply ObjectProperty.hom_ext
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro a
  change y (algebraMap A.obj B a) = xa a
  exact RingHom.congr_fun hy a
end CrystallineSemistableComparison.D
