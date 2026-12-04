-- Prove2me | solution 1 for UpperTheory.Ru.crystallineComparison.siteAnn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:50:54.417419+00:00
-- url     : https://prove2.me/submissions/406aa728-4150-4b61-a5d3-93dfc5b15a8d

import Definitions.hex_25.hex_24.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_VecZero
import Definitions.hex_0a.hex_f0.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_SumTransportAlt
import Definitions.hex_d7.hex_d7.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_NatCastQb
import Definitions.hex_b1.hex_63.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_PhiIterPull
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a
import Theorems.hex_75.hex_9c.Thm_P2M_UpperTheory_Reformulated_B_Yra6_main__a2338a73d0d9
import Theorems.hex_91.hex_b6.Thm_UpperTheory_Ru_crystallineComparison_frEx
import Theorems.hex_c7.hex_cb.Thm_UpperTheory_Ru_crystallineComparison_sumMH
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6


section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry GroundTheory.PAdicHodge CrystallineSemistableComparison
namespace UpperTheory.Ru.crystallineComparison
variable {l : ℕ} [Fact l.Prime]
private theorem pull_tri {R : Type} [CommRing R] {C C' C'' : Type 1} [Category.{0} C] [Category.{0} C']
    [Category.{0} C''] {F : C ⥤ ModuleCat.{0} R} {F' : C' ⥤ ModuleCat.{0} R} {F'' : C'' ⥤ ModuleCat.{0} R}
    (a : CH.Mor F F' (RingHom.id R)) (b : CH.Mor F' F'' (RingHom.id R)) (c : CH.Mor F F'' (RingHom.id R)) (j : ℕ)
    (h : ∀ z : CH.Cn F j, c.pullC j z = b.pullC j (a.pullC j z)) (x : CH.H F j) :
    c.pull j x = b.pull j (a.pull j x) := by
  obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ x
  exact congrArg (Submodule.Quotient.mk (p := ((CH.cx F'').B j).submoduleOf ((CH.cx F'').Z j))) (Subtype.ext (h z.1))
private theorem pull_self {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {F : C ⥤ ModuleCat.{0} R}
    (c : CH.Mor F F (RingHom.id R)) (j : ℕ) (h : ∀ z : CH.Cn F j, c.pullC j z = z) (x : CH.H F j) :
    c.pull j x = x := by
  obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ x
  exact congrArg (Submodule.Quotient.mk (p := ((CH.cx F).B j).submoduleOf ((CH.cx F).Z j))) (Subtype.ext (h z.1))
private theorem pullH_comp {P P' P'' : PAlg l ⥤ Type} (u : P ⟶ P') (v : P' ⟶ P'') (n j : ℕ) (x : MH P'' n j) :
    pullH (u ≫ v) n j x = pullH u n j (pullH v n j x) :=
  pull_tri (pullMor v n) (pullMor u n) (pullMor (u ≫ v) n) j (fun _ => funext fun _ => rfl) x
private theorem pullH_id (P : PAlg l ⥤ Type) (n j : ℕ) (x : MH P n j) : pullH (𝟙 P) n j x = x :=
  pull_self (pullMor (𝟙 P) n) j (fun _ => funext fun _ => rfl) x
private theorem phi_pull' {P P' : PAlg l ⥤ Type} (u : P ⟶ P') (n j : ℕ) (x : MH P' n j) :
    phiH P n j (pullH u n j x) = pullH u n j (phiH P' n j x) :=
  (frEx l ℤ (Spec (CommRingCat.of ℤ)) (𝟙 _) (Int.castRingHom _) (Int.castRingHom _) 0 0 (fun _ => by simp)).2.2 P P' u n j x
private theorem iter_semi {A B : Type*} (p : B → B) (r : A → A) (h : A → B) (e : ∀ x, p (h x) = h (r x))
    (m : ℕ) (x : A) : p^[m] (h x) = h (r^[m] x) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, e]
private theorem iter_step {A : Type*} (p : A → A) (f k : ℕ) (x : A) : p^[f * (k + 1)] x = p^[f * k] (p^[f] x) := by
  rw [Nat.mul_succ, Function.iterate_add_apply]
private theorem phi_iter_pull {P P' : PAlg l ⥤ Type} (u : P ⟶ P') (n j m : ℕ) (x : MH P' n j) :
    (phiH P n j)^[m] (pullH u n j x) = pullH u n j ((phiH P' n j)^[m] x) :=
  iter_semi _ _ (pullH u n j) (phi_pull' u n j) m x
private theorem itE_succ {P : PAlg l ⥤ Type} (F : P ⟶ P) (k : ℕ) : itE F (k + 1) = F ≫ itE F k := by
  unfold itE
  rw [pow_succ]
  rfl
private theorem phi_iter_itE {P : PAlg l ⥤ Type} (F : P ⟶ P) (f n j : ℕ) (x : MH P n j)
    (hx : (phiH P n j)^[f] x = pullH F n j x) (k : ℕ) :
    (phiH P n j)^[f * k] x = pullH (itE F k) n j x := by
  induction k with
  | zero => exact (pullH_id P n j x).symm
  | succ k ih =>
    refine (iter_step (phiH P n j) f k x).trans ((congrArg _ hx).trans ((phi_iter_pull F n j (f * k) x).trans
      ((congrArg (pullH F n j) ih).trans ?_)))
    exact (pullH_comp F (itE F k) n j x).symm.trans (congrArg (fun w : P ⟶ P => pullH w n j x) (itE_succ F k).symm)
end UpperTheory.Ru.crystallineComparison
end
end

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry GroundTheory.PAdicHodge CrystallineSemistableComparison
open UpperTheory.Ru.crystallineComparison
namespace UpperTheory.Ru.crystallineComparison
theorem _root_.solution :
    UpperTheory.Ru.crystallineComparison.SiteAnn := by
  intro l _ O _ Y q g Q P ρ F f I _ a t k hT n j x hx
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (sumMH l Q (PQ q g) I a (fun i => t i ≫ ρ ≫ itE F (k i)) hT n j x)
  refine congrArg (a i • ·) ?_
  refine (congrArg (pullH (t i) n j) ((phi_iter_pull ρ n j (f * k i) x).trans
    (congrArg (pullH ρ n j) (phi_iter_itE F f n j x hx (k i))))).trans ?_
  exact ((congrArg (pullH (t i) n j) (pullH_comp ρ (itE F (k i)) n j x).symm).trans
    (pullH_comp (t i) (ρ ≫ itE F (k i)) n j x).symm)
end UpperTheory.Ru.crystallineComparison
