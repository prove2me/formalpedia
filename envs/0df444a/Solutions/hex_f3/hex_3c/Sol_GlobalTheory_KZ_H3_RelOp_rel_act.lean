-- Prove2me | solution 1 for GlobalTheory.KZ.H3.RelOp.rel_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T17:34:28.85125+00:00
-- url     : https://prove2.me/submissions/e7363bbc-4f3b-49f6-805c-c651ee1e28f8

import Mathlib
import Definitions.hex_62.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRootOne
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_21.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsKummerPotentialIncrementLinearLawsStatement
import Definitions.hex_cc.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerPotentialRelationLinearHeckeStable
import Theorems.hex_73.hex_f2.Thm_GlobalTheory_KZ_H3_RelOp_kmap_eq_self
import Theorems.hex_d1.hex_c0.Thm_P2M_GlobalTheory_KZ_H3_RelOp_mob_one__1398ac3f07de
import Theorems.hex_39.hex_ec.Thm_GlobalTheory_KZ_Betti_eval_slP
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
import Theorems.hex_40.hex_69.Thm_GlobalTheory_T_r1_smul_and_kmap_of_r1_linear_laws
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.KZ.Betti.mem_potSub
attribute [local simp] GlobalTheory.KZ.Betti.mem_trivSub



set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.KZ.H3 Matrix
open scoped MatrixGroups TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.H3 GlobalTheory.KZ.H3.RelOp
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
variable (X : Tower Ω ε) (l : ℕ) [Fact l.Prime]
namespace GlobalTheory.KZ.H3.RelOp
theorem _root_.solution (m : Matrix (Fin 2) (Fin 2) ℤ) {b : X.Fn l} {F : ℂ → MvPolynomial (Fin 2) ℤ_[l]} (h : Rel X l b F) :
    Rel X l (X.act l m b) (opP ℤ_[l] m F) := by
  intro u
  have e : (fun z => MvPolynomial.eval u (opP ℤ_[l] m F z)) =
      fun z => (fun z => MvPolynomial.eval (mZl l m *ᵥ u) (F z)) (mob (toGQ m) z) := by
    funext z
    simp only [opP, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Betti.eval_slP]; rfl
  show R1 X l (X.kmap l (X.sl (toGQ m)).toRingEquiv (b (mZl l m *ᵥ u))) _
  rw [e]
  by_cases hm : 0 < m.det
  · exact (GlobalTheory.T.r1_smul_and_kmap_of_r1_linear_laws Ω ε X l).2.2.2 m _ _ hm (h _)
  · have h1 : toGQ m = 1 := by unfold toGQ; rw [dif_neg hm]
    rw [h1, kmap_eq_self X l _ (fun f => X.sl_one f)]
    simp only [mob_one']
    exact h _
end GlobalTheory.KZ.H3.RelOp
