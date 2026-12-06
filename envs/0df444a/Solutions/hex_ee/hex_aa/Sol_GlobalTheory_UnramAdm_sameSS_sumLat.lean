-- Prove2me | solution 1 for GlobalTheory.UnramAdm.sameSS_sumLat
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:35:19.932471+00:00
-- url     : https://prove2.me/submissions/f06f3c9a-9763-469f-adba-91b06d133847

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_88.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReductionSameSSOfLattices
import Definitions.hex_03.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFrobeniusGenDegreeHomToZl
import Definitions.hex_4b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleClassesPropsOfFlatCoefficient
import Definitions.hex_8c.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleQuotientOfFullRepresentation
import Theorems.hex_8c.hex_7c.Thm_GlobalTheory_UnramAdm_sameSS_of_surj
import Theorems.hex_d2.hex_31.Thm_GlobalTheory_UnramAdm_sumLat_equiv
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries TensorProduct Pointwise
open Formalism.MainNotions.N (twistRep coefRep)
open Formalism.GaloisCohomology (scalRep)
open ReciprocityTheory.Def (Z1 H1 H2)
noncomputable section
open GlobalTheory GlobalTheory.UnramAdm
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR) {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] [IsTopologicalRing LL] {n : ℕ} (emb : ZMod n → (K₀ →ₐ[Qp] LL))
variable [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O LL] (Γ : GalData G Qp LL O)
theorem solution (hl : Irreducible Γ.lam) (hinj : Function.Injective (algebraMap O LL)) (θ : ℕ → G →* Oˣ)
    (hθ : ∀ c, Continuous fun g => algebraMap O LL (θ c g)) (t : ℕ)
    (hc : ∀ c g, Γ.lam ∣ (θ c g : O) - Γ.chi (c + 1) g) (L' : Lattice (O := O) (sumLat hinj Γ.T₀ θ hθ t).ρ) :
    SameSS (modRep (latRep L') Γ.lam) (Γ.refRep t) := by
  obtain ⟨e, he⟩ := sumLat_equiv hinj Γ.T₀ θ hθ t
  let q : (↥Γ.T₀.L.T × (Fin t → O)) →ₗ[O] (QuotSMulTop Γ.lam ↥Γ.T₀.L.T × (Fin t → QuotSMulTop Γ.lam O)) :=
    (Submodule.mkQ _).prodMap ((Submodule.mkQ (Γ.lam • (⊤ : Submodule O O))).compLeft (Fin t))
  have hz : ∀ {M : Type} [AddCommGroup M] [Module O M] (x : M),
      (Submodule.Quotient.mk x : QuotSMulTop Γ.lam M) = 0 ↔ ∃ y, Γ.lam • y = x := by
    intro M _ _ x
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_pointwise_iff_exists]
    simp
  refine sameSS_of_surj hl (sumLat hinj Γ.T₀ θ hθ t).L L' _ (q ∘ₗ e.toLinearMap) ?_ ?_ ?_
  · refine Function.Surjective.comp (g := q) ?_ e.surjective
    rintro ⟨x, a⟩
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    choose b hb using fun c => Submodule.Quotient.mk_surjective _ (a c)
    exact ⟨(x, b), Prod.ext rfl (funext hb)⟩
  · ext x
    rw [Submodule.mem_smul_pointwise_iff_exists, LinearMap.mem_ker]
    constructor
    · intro h
      obtain ⟨y, hy⟩ := (hz _).mp (congrArg Prod.fst h)
      choose b hb using fun c => (hz _).mp (congrFun (congrArg Prod.snd h) c)
      refine ⟨e.symm (y, b), trivial, e.injective ?_⟩
      rw [map_smul, e.apply_symm_apply]
      exact Prod.ext hy (funext hb)
    · rintro ⟨y, -, rfl⟩
      rw [map_smul]
      exact Prod.ext ((hz _).mpr ⟨_, rfl⟩) (funext fun c => (hz _).mpr ⟨_, rfl⟩)
  · intro g x
    change q (e _) = Γ.refRep t g (q (e x))
    rw [he]
    refine Prod.ext rfl (funext fun c => ?_)
    change (Submodule.Quotient.mk ((θ c g : O) * (e x).2 c) : QuotSMulTop Γ.lam O) =
      Submodule.Quotient.mk ((Γ.chi (c + 1) g : O) • (e x).2 c)
    rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, hz]
    obtain ⟨d, hd⟩ := hc c g
    exact ⟨d * (e x).2 c, by rw [smul_eq_mul, smul_eq_mul, ← sub_mul, hd, mul_assoc]⟩
