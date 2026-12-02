-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConeZcls.eps_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T10:43:38.235667+00:00
-- url     : https://prove2.me/submissions/e2dc62f3-73f3-4ca1-b5fe-c7cda8e0b766

import Mathlib
import Definitions.hex_34.hex_12.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_Precomp
import Definitions.hex_6e.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TruncatedLogMultiplicative
import Definitions.hex_b3.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeLiftRatioMemIdeal
import Definitions.hex_6e.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeCocycleClassIndependent
import Theorems.hex_46.hex_63.Thm_GlobalTheory_CompanionTheory_ConeZcls_ub_mul
import Theorems.hex_4a.hex_ab.Thm_GlobalTheory_CompanionTheory_ConeZcls_ub_isUnit
import Theorems.hex_7b.hex_42.Thm_GlobalTheory_CompanionTheory_ConeZcls_ub_nat
import Theorems.hex_70.hex_ae.Thm_GlobalTheory_CompanionTheory_ConeZcls_pt_map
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



set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeZcls
variable {K : Type} [Field K] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of K)} {C : Type 1} [Category.{0} C]
  {g : C ⥤ Thick (smFun X q)} {D : E.LineData X}
namespace GlobalTheory.CompanionTheory.ConeZcls
theorem _root_.solution (Λ Λ' : CLiftK g D) (v : ∀ c, (g.obj c).Bˣ)
    (hv : ∀ c, Ideal.Quotient.mk (g.obj c).J ((v c : (g.obj c).Bˣ) : (g.obj c).B) =
      ub (Λ.p c) (Λ'.p c) ((Λ.hp c).trans (Λ'.hp c).symm)) {c c' : C} (φ : c ⟶ c') :
    ((eps Λ Λ' v φ : (g.obj c').Bˣ) : (g.obj c').B) - 1 ∈ (g.obj c').J := by
  set qm := Ideal.quotientMap (g.obj c').J (g.map φ).φ (g.map φ).hle with hqm
  have hpt := pt_map (g.map φ)
  have h1 : (Spec.map (CommRingCat.ofHom qm) ≫ Λ.p c) ≫ D.f = Λ.p c' ≫ D.f := by
    rw [Category.assoc, Λ.hp, Λ.hp, hpt]
  have h1' : (Spec.map (CommRingCat.ofHom qm) ≫ Λ'.p c) ≫ D.f = Λ'.p c' ≫ D.f := by
    rw [Category.assoc, Λ'.hp, Λ'.hp, hpt]
  have hw : Ideal.Quotient.mk (g.obj c').J ((Λ.w φ : (g.obj c').Bˣ) : (g.obj c').B) = ub _ _ h1 := Λ.hw φ h1
  have hw' : Ideal.Quotient.mk (g.obj c').J ((Λ'.w φ : (g.obj c').Bˣ) : (g.obj c').B) = ub _ _ h1' := Λ'.hw φ h1'
  have e : eps Λ Λ' v φ * Λ.w φ * v c' = Λ'.w φ * Units.map (g.map φ).φ.toMonoidHom (v c) := by
    unfold eps
    rw [mul_assoc, mul_assoc, mul_assoc, mul_assoc]
    simp
  have e' := congrArg (fun u : (g.obj c').Bˣ => Ideal.Quotient.mk (g.obj c').J (u : (g.obj c').B)) e
  simp only [Units.val_mul, map_mul] at e'
  have hm : Ideal.Quotient.mk (g.obj c').J ((Units.map (g.map φ).φ.toMonoidHom (v c) : (g.obj c').Bˣ) : (g.obj c').B) =
      qm (Ideal.Quotient.mk (g.obj c).J ((v c : (g.obj c).Bˣ) : (g.obj c).B)) := rfl
  rw [hm, hw, hw', hv, hv, ← ub_nat qm _ _ _ (by rw [Category.assoc, Category.assoc, Λ.hp, Λ'.hp])] at e'
  rw [mul_assoc, ub_mul, mul_comm (ub _ _ h1'), ub_mul] at e'
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, sub_eq_zero]
  exact (IsUnit.mul_left_inj (ub_isUnit _ _ _)).1 (e'.trans (one_mul _).symm)
end GlobalTheory.CompanionTheory.ConeZcls
