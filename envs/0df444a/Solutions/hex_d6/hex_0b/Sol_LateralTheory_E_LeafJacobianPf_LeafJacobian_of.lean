-- Prove2me | solution 1 for LateralTheory.E.LeafJacobianPf.LeafJacobian_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:37:40.893123+00:00
-- url     : https://prove2.me/submissions/97828c61-40be-4529-bad4-23e569fb4e3f

import Definitions.hex_26.hex_57.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartRingPf
import Definitions.hex_c9.hex_92.Def_Development_EtaleCohomology_EtaleSheaves_LeafJacobianPf
import Theorems.hex_80.hex_b1.Thm_LateralTheory_E_LeafJacobianPf_mapBaseChange_bij
import Theorems.hex_5a.hex_be.Thm_LateralTheory_E_LeafJacobianPf_formallyEtale_of_bij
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
noncomputable section
open MvPolynomial TensorProduct
open LateralTheory LateralTheory.E LateralTheory.E.LeafJacobianPf
namespace LateralTheory.E.LeafJacobianPf
theorem _root_.solution : LateralTheory.E.LeafChartRingPf.LeafJacobian := by
  intro d e A B _ _ _ n hB g t y hli hsp
  let ψ := (sumAlgEquiv A (Fin d) (Fin e)).toRingEquiv
  let φ : MvPolynomial (Fin d ⊕ Fin e) A →+* Localization.Away g :=
    (LateralTheory.E.LeafChartRingPf.coordMap (A := A) g y t).comp ψ.toRingHom
  have hφX : ∀ i, φ (X i) = Sum.elim (fun j => algebraMap B (Localization.Away g) (t j))
      (fun k => algebraMap B (Localization.Away g) (y k)) i := by
    intro i; cases i <;> simp [φ, ψ, LateralTheory.E.LeafChartRingPf.coordMap]
  have hφ : φ.Etale := by
    letI : Algebra (MvPolynomial (Fin d ⊕ Fin e) A) (Localization.Away g) := φ.toAlgebra
    haveI : IsScalarTower A (MvPolynomial (Fin d ⊕ Fin e) A) (Localization.Away g) :=
      IsScalarTower.of_algebraMap_eq fun a => by
        simp [RingHom.algebraMap_toAlgebra, φ, ψ, LateralTheory.E.LeafChartRingPf.coordMap,
          MvPolynomial.algebraMap_eq]
    haveI := hB.isStandardSmooth
    haveI : Algebra.FormallySmooth A B := inferInstance
    haveI : Algebra.FormallySmooth B (Localization.Away g) :=
      Algebra.FormallySmooth.of_isLocalization (Submonoid.powers g)
    haveI : Algebra.FormallySmooth A (Localization.Away g) := Algebra.FormallySmooth.comp A B _
    have hfam : (fun i => KaehlerDifferential.D A (Localization.Away g)
        (algebraMap (MvPolynomial (Fin d ⊕ Fin e) A) (Localization.Away g) (X i))) =
        (Sum.elim
          (fun k => KaehlerDifferential.D A (Localization.Away g) (algebraMap B _ (y k)))
          (fun j => KaehlerDifferential.D A (Localization.Away g) (algebraMap B _ (t j)))) ∘
          Equiv.sumComm (Fin d) (Fin e) := by
      funext i
      rw [RingHom.algebraMap_toAlgebra, hφX]
      cases i <;> rfl
    have hbij := mapBaseChange_bij A (Fin d ⊕ Fin e) (Localization.Away g)
      (by rw [hfam]; exact hli.comp _ (Equiv.injective _))
      (by rw [hfam, (Equiv.surjective _).range_comp]; exact hsp)
    haveI := formallyEtale_of_bij A (MvPolynomial (Fin d ⊕ Fin e) A) (Localization.Away g) hbij
    haveI : Algebra.FinitePresentation B (Localization.Away g) := IsLocalization.Away.finitePresentation g
    haveI : Algebra.FinitePresentation A (Localization.Away g) := Algebra.FinitePresentation.trans A B _
    haveI : Algebra.FinitePresentation (MvPolynomial (Fin d ⊕ Fin e) A) (Localization.Away g) :=
      Algebra.FinitePresentation.of_restrict_scalars_finitePresentation A _ _
    exact RingHom.etale_algebraMap.mpr ⟨inferInstance, inferInstance⟩
  have hc : LateralTheory.E.LeafChartRingPf.coordMap (A := A) g y t = φ.comp ψ.symm.toRingHom := by
    refine RingHom.ext fun x => ?_
    simp only [φ, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply]
  rw [hc]
  exact RingHom.Etale.stableUnderComposition _ _ (RingHom.Etale.of_bijective ψ.symm.bijective) hφ
end LateralTheory.E.LeafJacobianPf
