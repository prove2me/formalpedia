-- Prove2me | solution 1 for GlobalTheory.FreeCoh.H_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T01:38:12.416603+00:00
-- url     : https://prove2.me/submissions/a948efa1-5c3e-407b-88f0-9d56b8f4973d

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_cc.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteResidueField
import Definitions.hex_24.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodCoefficientRingPadicIntegersFinExt
import Definitions.hex_b4.hex_43.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvrComplete
import Definitions.hex_96.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosurePadicInt
import Definitions.hex_91.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueAlgEquivOfCompatibleQuotient
import Definitions.hex_da.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardH1LocalEulerFormulaStatement
import Definitions.hex_cf.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticePowSmulNhdsZeroBasisStatement
import Definitions.hex_d0.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdicallyCompleteLatticeReductionActionStatement
import Definitions.hex_f3.hex_77.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeTwistExactSequenceCohomologyStatement
import Definitions.hex_49.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowSmulEqZero
import Theorems.hex_78.hex_31.Thm_GlobalTheory_FreeCoh_tmul_one_eq_zero
import Theorems.hex_a4.hex_09.Thm_GlobalTheory_FreeCoh_tensCoc_mem
import Theorems.hex_e5.hex_dd.Thm_GlobalTheory_FreeCoh_exists_div
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_13.hex_03.Thm_GlobalTheory_AdmLoc_Admissible_of_equiv
import Theorems.hex_1b.hex_06.Thm_GlobalTheory_finite_of_isHausdorff_of_finite_quotient


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AdmLoc Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Filter Topology
open scoped TensorProduct
open Formalism.MainNotions.N (twistRep coefRep)
open ReciprocityTheory.Def (Z1 H1 H2 B1 d0)
noncomputable section
open GlobalTheory GlobalTheory.FreeCoh
variable {G LL O V : Type} [Group G] [TopologicalSpace G] [Field LL] [CommRing O] [Algebra O LL]
  [AddCommGroup V] [Module LL V] [Module O V] [IsScalarTower O LL V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousConstSMul LL V] {ρ : Representation LL G V}
  (L : Lattice (O := O) ρ) (χ : G →* Oˣ) (lam : O)
variable {L lam}
namespace GlobalTheory.FreeCoh
theorem _root_.solution [IsAdicComplete (Ideal.span {lam}) O] [IsHausdorff (Ideal.span {lam}) ↥L.T]
    (hB : AdicBasis L lam) (hl : algebraMap O LL lam ≠ 0) [Finite (↥L.T ⊗[O] (O ⧸ Ideal.span {lam}))]
    [Finite (H1 (twCoef (latRep L) χ (O ⧸ Ideal.span {lam})) ⊤)] : Module.Finite O (H1tw L χ) := by
  have hX : ∀ x : O ⧸ Ideal.span {lam}, ∃ a : ℕ, lam ^ a • x = 0 := fun x => ⟨1, by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [pow_one]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))⟩
  set π := twCoef (latRep L) χ (O ⧸ Ideal.span {lam})
  have hBf : Finite (B1 π ⊤) := (Set.toFinite _).image (d0 π) |>.to_subtype
  have hB' : Finite ((B1 π ⊤).submoduleOf (Z1 π ⊤)) :=
    Finite.of_injective (fun x : (B1 π ⊤).submoduleOf (Z1 π ⊤) => (⟨x.1.1, x.2⟩ : B1 π ⊤))
      (fun a b hab => Subtype.ext (Subtype.ext (congrArg (fun x : B1 π ⊤ => x.1) hab)))
  have hZ : Finite (Z1 π ⊤) :=
    @Finite.of_addSubgroup_quotient _ _ ((B1 π ⊤).submoduleOf (Z1 π ⊤)).toAddSubgroup hB' ‹_›
  have : IsHausdorff (Ideal.span {lam}) ↥(latticeCocycles (twLattice L χ⁻¹)) := ⟨fun c hc => by
    refine Subtype.ext (funext fun g => ?_)
    have h : (evT (twLattice L χ⁻¹) g c : ↥L.T) = 0 := IsHausdorff.haus (I := Ideal.span {lam}) inferInstance _
      fun n => by
        have h1 := hc n
        rw [SModEq.zero] at h1 ⊢
        have h2 := Submodule.mem_map_of_mem (f := evT (twLattice L χ⁻¹) g) h1
        rw [Submodule.map_smul''] at h2
        exact Submodule.smul_mono le_rfl le_top h2
    exact congrArg Subtype.val h⟩
  let f : ↥(latticeCocycles (twLattice L χ⁻¹)) →ₗ[O] Z1 π ⊤ :=
    ((tensCoc L χ _).flip 1).codRestrict _ fun c => tensCoc_mem χ hB hX c 1
  have hk : LinearMap.ker f ≤ (Ideal.span {lam} • ⊤ : Submodule O ↥(latticeCocycles (twLattice L χ⁻¹))) := by
    intro c hc
    obtain ⟨c', rfl⟩ := exists_div χ hl c fun g =>
      (tmul_one_eq_zero _).mp (congrFun (congrArg Subtype.val hc) g)
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) Submodule.mem_top
  have : Finite (↥(latticeCocycles (twLattice L χ⁻¹)) ⧸ LinearMap.ker f) :=
    Finite.of_equiv _ (LinearMap.quotKerEquivRange f).symm.toEquiv
  have : Finite (↥(latticeCocycles (twLattice L χ⁻¹)) ⧸ (Ideal.span {lam} • ⊤ : Submodule O ↥(latticeCocycles (twLattice L χ⁻¹)))) :=
    Finite.of_surjective _ (Submodule.factor_surjective hk)
  have := GlobalTheory.finite_of_isHausdorff_of_finite_quotient (Ideal.span {lam}) ↥(latticeCocycles (twLattice L χ⁻¹))
  exact Module.Finite.quotient _ _
end GlobalTheory.FreeCoh
