-- Prove2me | solution 1 for PositivityTheory.HtPt.Rf.hopfalg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:30:22.292426+00:00
-- url     : https://prove2.me/submissions/51fc924a-13e4-44f4-ab50-f8f3910e79c0

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_14.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsCounitEqOneMulEqZeroOfIsNilpotent
import Definitions.hex_c2.hex_ac.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RfHopf
import Theorems.hex_da.hex_f4.Thm_PositivityTheory_HtPt_Rf_evGen_tmul
import Theorems.hex_fa.hex_f6.Thm_PositivityTheory_HtPt_Rf_evGen_bij

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
open scoped TensorProduct
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Rf
namespace PositivityTheory.HtPt.Rf
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (R : Type) [CommRing R] [Algebra R C], v.Integers R → v (p : C) < 1 → ∀ (A : Type) [CommRing A] [HopfAlgebra R A] [Coalgebra.IsCocomm R A] [Module.Finite R A] [Module.Free R A], ∀ (N : Type) [AddCommGroup N] [Fintype N] [DecidableEq N], ∀ pt : N → (A →ₐ[R] R), Function.Bijective pt → (∀ x y a, pt (x + y) a = Algebra.TensorProduct.lift (pt x) (pt y) (fun _ _ => Commute.all _ _) (Coalgebra.comul (R := R) a)) → (∀ a : A, (∀ x, pt x a = 0) → a = 0) ∧ Fintype.card N = Module.finrank R A ∧ ∃ AA : HopfOrder (C := C) R N, ∀ g, g ∈ AA.carrier ↔ ∃ a : A, g = fun x => algebraMap R C (pt x a) := by
  intro p _ C _ _ _ v R _ _ hv hp A _ _ _ _ _ N _ _ _ pt hbij hadd
  classical
  haveI : IsDomain R := hv.hom_inj.isDomain
  haveI : IsFractionRing R C := hv.isFractionRing
  haveI : ValuationRing R := ValuationRing.of_integers v hv
  have hB := evGen_bij (C := C) pt hbij
  have hinjA : Function.Injective (fun a : A => (1 : C) ⊗ₜ[R] a) := by
    have h1 := Module.Flat.rTensor_preserves_injective_linearMap (M := A) (Algebra.linearMap R C) hv.hom_inj
    intro a b hab
    apply (TensorProduct.lid R A).symm.injective
    apply h1
    simpa [TensorProduct.lid_symm_apply] using hab
  have sep : ∀ a : A, (∀ x, pt x a = 0) → a = 0 := by
    intro a ha
    apply hinjA
    apply hB.1
    funext x
    simp only [evGen_tmul, ha x, map_zero, mul_zero, TensorProduct.tmul_zero, Pi.zero_apply]
  have card : Fintype.card N = Module.finrank R A := by
    have h1 := (LinearEquiv.ofBijective (evGen C pt).toLinearMap hB).finrank_eq
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_baseChange] at h1
    exact h1.symm
  have hP : ∀ x y, WithConv.toConv (pt (x + y)) = WithConv.toConv (pt x) * WithConv.toConv (pt y) := by
    intro x y
    apply WithConv.ofConv_injective
    ext a
    rw [hadd, AlgHom.convMul_apply]
  have h0 : WithConv.toConv (pt 0) = (1 : WithConv (A →ₐ[R] R)) := by
    have h := hP 0 0
    rw [add_zero] at h
    exact mul_left_cancel (a := WithConv.toConv (pt 0)) (by rw [mul_one, ← h])
  have hS : ∀ x a, pt (-x) a = pt x (HopfAlgebra.antipode R a) := by
    intro x a
    have hn : WithConv.toConv (pt (-x)) = (WithConv.toConv (pt x))⁻¹ := by
      rw [eq_inv_iff_mul_eq_one, ← hP, neg_add_cancel, h0]
    have h := congrArg (fun f : WithConv (A →ₐ[R] R) => (WithConv.ofConv f) a) hn
    exact h
  let E : A →ₗ[R] (N → C) := LinearMap.pi (fun x => (Algebra.linearMap R C).comp (pt x).toLinearMap)
  have hE : ∀ a x, E a x = algebraMap R C (pt x a) := fun _ _ => rfl
  refine ⟨sep, card, ⟨{ carrier := LinearMap.range E, lat := ?_, le_int := ?_, one_mem := ?_, mul_mem := ?_, comul := ?_, antipode := ?_ }, ?_⟩⟩
  · have hc : Fintype.card N = Fintype.card (Module.Free.ChooseBasisIndex R A) := by
      rw [card, Module.finrank_eq_card_chooseBasisIndex]
    let b : Module.Basis N R A := (Module.Free.chooseBasis R A).reindex (Fintype.equivOfCardEq hc).symm
    let bc : Module.Basis N C (C ⊗[R] A) := Algebra.TensorProduct.basis C b
    let le := LinearEquiv.ofBijective (evGen C pt).toLinearMap hB
    refine ⟨LinearMap.toMatrix bc (Pi.basisFun C N) le, LinearEquiv.isUnit_det le bc (Pi.basisFun C N), ?_⟩
    have hcol : (fun j x => LinearMap.toMatrix bc (Pi.basisFun C N) le x j) = E ∘ b := by
      funext j x
      rw [LinearMap.toMatrix_apply, Pi.basisFun_repr]
      show evGen C pt (bc j) x = _
      rw [Algebra.TensorProduct.basis_apply, evGen_tmul, one_mul]
      rfl
    rw [hcol, Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top]
  · rintro g ⟨a, rfl⟩ x
    exact ⟨pt x a, rfl⟩
  · refine ⟨1, ?_⟩
    funext x
    simp [hE]
  · rintro f g ⟨a, rfl⟩ ⟨b, rfl⟩
    refine ⟨a * b, ?_⟩
    funext x
    simp [hE]
  · rintro f ⟨a, rfl⟩
    have gen : ∀ t : A ⊗[R] A, (fun q : N × N => algebraMap R C (Algebra.TensorProduct.lift (pt q.1) (pt q.2) (fun _ _ => Commute.all _ _) t)) ∈ tensorSpan R (LinearMap.range E) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero =>
        have h : (fun q : N × N => algebraMap R C (Algebra.TensorProduct.lift (pt q.1) (pt q.2) (fun _ _ => Commute.all _ _) (0 : A ⊗[R] A))) = 0 := by
          funext q
          simp
        rw [h]
        exact zero_mem _
      | tmul a b =>
        apply Submodule.subset_span
        refine ⟨E a, ⟨a, rfl⟩, E b, ⟨b, rfl⟩, ?_⟩
        funext q
        simp [hE]
      | add s t hs ht =>
        have h : (fun q : N × N => algebraMap R C (Algebra.TensorProduct.lift (pt q.1) (pt q.2) (fun _ _ => Commute.all _ _) (s + t))) = (fun q : N × N => algebraMap R C (Algebra.TensorProduct.lift (pt q.1) (pt q.2) (fun _ _ => Commute.all _ _) s)) + (fun q : N × N => algebraMap R C (Algebra.TensorProduct.lift (pt q.1) (pt q.2) (fun _ _ => Commute.all _ _) t)) := by
          funext q
          simp
        rw [h]
        exact add_mem hs ht
    have h := gen (Coalgebra.comul a)
    convert h using 1
    funext q
    show E a (q.1 + q.2) = _
    rw [hE, hadd]
  · rintro f ⟨a, rfl⟩
    refine ⟨HopfAlgebra.antipode R a, ?_⟩
    funext x
    rw [hE, hE, hS]
  · intro g
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a, rfl⟩
    · rintro ⟨a, rfl⟩
      exact ⟨a, rfl⟩
end PositivityTheory.HtPt.Rf
