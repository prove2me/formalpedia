-- Prove2me | solution 1 for Polynomial.henselianOrigin_completion_equiv_powerSeries_injective
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T15:29:17.294351+00:00
-- url     : https://prove2.me/submissions/059f76f0-cb65-4db9-9bdf-54780c55503f

import Mathlib
import Definitions.hex_65.hex_77.Def_Polynomial_HenselianPowerSeriesCompletion
import Theorems.hex_c8.hex_63.Thm_Polynomial_henselianOrigin_iInf_variable_powers_eq_bot
import Theorems.hex_46.hex_92.Thm_Polynomial_henselianPowerQuotientEquiv_projection
import Theorems.hex_89.hex_aa.Thm_Polynomial_henselianPowerQuotientEquiv_symm_projection

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `Polynomial.henselianOrigin_completion_equiv_powerSeries_injective`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

open private WeilConjectures.Etale.IndEtalePresentation.etaleMorphismProperty WeilConjectures.Etale.IndEtalePresentation.etalePreIndSpreads from Definitions.hex_3d.hex_39.Def_FiniteFields_Etale_IndEtale

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace WeilConjectures.Etale
open private IndEtalePresentation.etaleMorphismProperty IndEtalePresentation.etalePreIndSpreads from Definitions.hex_3d.hex_39.Def_FiniteFields_Etale_IndEtale

universe u

variable {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]

attribute [instance] IndEtalePresentation.categoryIndex IndEtalePresentation.filteredIndex

namespace IndEtalePresentation
open private etaleMorphismProperty etalePreIndSpreads from Definitions.hex_3d.hex_39.Def_FiniteFields_Etale_IndEtale

private instance instSolutionAux1 : etaleMorphismProperty.IsStableUnderCobaseChange :=
  (RingHom.isStableUnderCobaseChange_toMorphismProperty_iff (P := RingHom.Etale)).mpr
    RingHom.Etale.isStableUnderBaseChange

private instance instSolutionAux2 : MorphismProperty.PreIndSpreads.{u} etaleMorphismProperty.{u} :=
  etalePreIndSpreads

private instance instSolutionAux3 : etaleMorphismProperty.IsStableUnderComposition where
  comp_mem f g hf hg := RingHom.Etale.stableUnderComposition f.hom g.hom hf hg

end IndEtalePresentation

end WeilConjectures.Etale
end

end

section

open private WeilConjectures.Etale.EtaleAlg WeilConjectures.Etale.LargeIndex WeilConjectures.Etale.SmallIndex WeilConjectures.Etale.etaleForget WeilConjectures.Etale.etaleProperty WeilConjectures.Etale.etale_right_of_comp WeilConjectures.Etale.targetUnder from Definitions.hex_23.hex_a2.Def_FiniteFields_Etale_AlgebraicHenselization

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace WeilConjectures.Etale
open private EtaleAlg LargeIndex SmallIndex etaleForget etaleProperty etale_right_of_comp targetUnder from Definitions.hex_23.hex_a2.Def_FiniteFields_Etale_AlgebraicHenselization

universe u

private instance instSolutionAux4 : etaleProperty.IsStableUnderComposition where
  comp_mem f g hf hg := RingHom.Etale.stableUnderComposition f.hom g.hom hf hg

private instance instSolutionAux5 : etaleProperty.IsStableUnderCobaseChange :=
  RingHom.isStableUnderCobaseChange_toMorphismProperty_iff.mpr
    RingHom.Etale.isStableUnderBaseChange

private instance instSolutionAux6 : etaleProperty.ContainsIdentities where
  id_mem X := RingHom.Etale.containsIdentities X

private instance instSolutionAux7 : etaleProperty.RespectsIso :=
  RingHom.toMorphismProperty_respectsIso_iff.mp RingHom.Etale.respectsIso

private instance instSolutionAux8 : etaleProperty.HasOfPrecompProperty etaleProperty where
  of_precomp f g hf hfg := etale_right_of_comp f.hom g.hom hf hfg

private instance etaleAlg_essentiallySmall (A : Type u) [CommRing A] :
    EssentiallySmall.{u} (EtaleAlg A) :=
  essentiallySmall_of_le
    (fun _ _ f hf ↦ RingHom.FiniteType.of_finitePresentation
      ((RingHom.Etale.iff_flat_and_formallyUnramified (f := f.hom)).mp hf).2.2)
    (CommRingCat.of A)

private instance etaleAlg_hasFiniteColimits (A : Type u) [CommRing A] :
    HasFiniteColimits (EtaleAlg A) := by
  infer_instance

private instance etaleForget_preservesFiniteColimits (A : Type u) [CommRing A] :
    PreservesFiniteColimits (etaleForget A) := by
  infer_instance

variable {A C : Type u} [CommRing A] [CommRing C]

private instance largeIndex_essentiallySmall (f : A →+* C) :
    EssentiallySmall.{u} (LargeIndex f) := by
  infer_instance

private instance largeIndex_hasInitial (f : A →+* C) : HasInitial (LargeIndex f) := by
  infer_instance

private instance largeIndex_hasPushouts (f : A →+* C) : HasPushouts (LargeIndex f) := by
  infer_instance

private instance largeIndex_hasFiniteColimits (f : A →+* C) :
    HasFiniteColimits (LargeIndex f) :=
  hasFiniteColimits_of_hasInitial_and_pushouts

private instance largeIndex_filtered (f : A →+* C) : IsFiltered (LargeIndex f) :=
  IsFiltered.of_hasFiniteColimits _

private instance smallIndex_filtered (f : A →+* C) : IsFiltered (SmallIndex f) :=
  IsFiltered.of_equivalence (equivSmallModel (LargeIndex f))

variable {D : Type u} [CommRing D]

variable {B : Type u} [CommRing B]

end WeilConjectures.Etale
end

end

section

open private WeilConjectures.Etale.Henselization.S WeilConjectures.Etale.Henselization.algebra_S WeilConjectures.Etale.Henselization.commRing_S WeilConjectures.Etale.Henselization.idealJ WeilConjectures.Etale.Henselization.submersivePresentationS from Definitions.hex_25.hex_8c.Def_WeilConjectures_Etale_HenselizationPair

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option linter.style.haveILetI false

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace WeilConjectures.Etale
open private Henselization.S Henselization.algebra_S Henselization.commRing_S Henselization.idealJ Henselization.submersivePresentationS from Definitions.hex_25.hex_8c.Def_WeilConjectures_Etale_HenselizationPair


universe u

variable {A C : Type u} [CommRing A] [CommRing C]

end WeilConjectures.Etale

namespace WeilConjectures.Etale.Henselization
open private S algebra_S commRing_S idealJ submersivePresentationS from Definitions.hex_25.hex_8c.Def_WeilConjectures_Etale_HenselizationPair

open WeilConjectures.Etale

universe u

section Criterion

open Polynomial
open MvPolynomial Ideal Quotient Algebra

variable {R : Type u} [CommRing R] (f : R[X])

private instance instSolutionAux9 : IsStandardSmoothOfRelativeDimension 0 R (S f) := by
  unfold S
  constructor
  use (Fin 2), (Fin 2), inferInstance, inferInstance, (submersivePresentationS f)
  simp [Presentation.dimension]

end Criterion

end WeilConjectures.Etale.Henselization
end

end

section

set_option autoImplicit false
noncomputable section
universe u
namespace Polynomial

private lemma henselianCompletionMap_injective
    (R : Type u) [hR : CommRing R] [hHensel : HenselianLocalRing R]
    [hNoeth : IsNoetherianRing R] :
    Function.Injective (algebraMap (henselianOrigin R)
      (AdicCompletion (henselianVariableIdeal R) (henselianOrigin R))) := by
  have hinter : (⨅ n : ℕ, henselianVariableIdeal R ^ n) = ⊥ := by
    simpa only [henselianVariableIdeal] using henselianOrigin_iInf_variable_powers_eq_bot R
  letI hHaus : IsHausdorff (henselianVariableIdeal R) (henselianOrigin R) := by
    constructor
    intro x hx
    have hmem : x ∈ (⨅ n : ℕ, henselianVariableIdeal R ^ n) := by
      rw [Submodule.mem_iInf]
      intro n
      have hn := SModEq.zero.mp (hx n)
      simpa only [Ideal.smul_eq_mul, Ideal.mul_top] using hn
    rw [hinter, Ideal.mem_bot] at hmem
    exact hmem
  exact fun a b hab ↦ AdicCompletion.of_injective (henselianVariableIdeal R) (henselianOrigin R) hab

private theorem poly_mk_trunc (R : Type u) [hR : CommRing R] (n : ℕ) (P : R[X]) :
    Ideal.Quotient.mk (polynomialPowerIdeal R n) (PowerSeries.trunc n (P : PowerSeries R)) =
      Ideal.Quotient.mk (polynomialPowerIdeal R n) P := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff]
  intro d hd
  rw [Polynomial.coeff_sub, PowerSeries.coeff_trunc, if_pos hd, Polynomial.coeff_coe, sub_self]

private def truncQuot (R : Type u) [hR : CommRing R] (n : ℕ) :
    PowerSeries R →+* polynomialPowerQuotient R n where
  toFun s := Ideal.Quotient.mk (polynomialPowerIdeal R n) (PowerSeries.trunc n s)
  map_one' := by
    have h := poly_mk_trunc R n 1
    rw [Polynomial.coe_one] at h
    exact h.trans (map_one _)
  map_mul' s t := by
    change Ideal.Quotient.mk (polynomialPowerIdeal R n) (PowerSeries.trunc n (s * t)) =
      Ideal.Quotient.mk (polynomialPowerIdeal R n) (PowerSeries.trunc n s) *
        Ideal.Quotient.mk (polynomialPowerIdeal R n) (PowerSeries.trunc n t)
    rw [← map_mul, ← poly_mk_trunc R n (PowerSeries.trunc n s * PowerSeries.trunc n t),
      Polynomial.coe_mul, PowerSeries.trunc_trunc_mul_trunc]
  map_zero' := by
    change Ideal.Quotient.mk (polynomialPowerIdeal R n) (PowerSeries.trunc n 0) = 0
    rw [map_zero, map_zero]
  map_add' s t := by
    change Ideal.Quotient.mk (polynomialPowerIdeal R n) (PowerSeries.trunc n (s + t)) =
      Ideal.Quotient.mk (polynomialPowerIdeal R n) (PowerSeries.trunc n s) +
        Ideal.Quotient.mk (polynomialPowerIdeal R n) (PowerSeries.trunc n t)
    rw [map_add, map_add]

private theorem truncQuot_apply (R : Type u) [hR : CommRing R] (n : ℕ) (s : PowerSeries R) :
    truncQuot R n s =
      Ideal.Quotient.mk (polynomialPowerIdeal R n) (PowerSeries.trunc n s) := rfl

private theorem truncQuot_projection (R : Type u) [hR : CommRing R] {m n : ℕ} (h : m ≤ n)
    (s : PowerSeries R) :
    polynomialPowerProjection R h (truncQuot R n s) = truncQuot R m s := by
  rw [truncQuot_apply, truncQuot_apply, polynomialPowerProjection, Ideal.Quotient.factor_mk,
    ← poly_mk_trunc R m (PowerSeries.trunc n s), PowerSeries.trunc_trunc_of_le s h]

private theorem truncQuot_ext (R : Type u) [hR : CommRing R] {s t : PowerSeries R}
    (h : ∀ n, truncQuot R n s = truncQuot R n t) : s = t := by
  ext k
  have hk := h (k + 1)
  rw [truncQuot_apply, truncQuot_apply, Ideal.Quotient.eq, Ideal.mem_span_singleton,
    Polynomial.X_pow_dvd_iff] at hk
  have hc := hk k (Nat.lt_succ_self k)
  rw [Polynomial.coeff_sub, PowerSeries.coeff_trunc, PowerSeries.coeff_trunc,
    if_pos (Nat.lt_succ_self k), if_pos (Nat.lt_succ_self k), sub_eq_zero] at hc
  exact hc

private theorem evalₐ_factor {S : Type u} [hS : CommRing S] (I : Ideal S) {m n : ℕ}
    (h : m ≤ n) (x : AdicCompletion I S) :
    Ideal.Quotient.factor (Ideal.pow_le_pow_right h) (AdicCompletion.evalₐ I n x) =
      AdicCompletion.evalₐ I m x := by
  obtain ⟨a, rfl⟩ := AdicCompletion.mk_surjective I S x
  rw [AdicCompletion.evalₐ_mk, AdicCompletion.evalₐ_mk, Ideal.Quotient.factor_mk,
    Ideal.Quotient.eq]
  have ha := AdicCompletion.AdicCauchySequence.mk_eq_mk h a
  rw [Submodule.Quotient.eq] at ha
  simpa only [smul_eq_mul, Ideal.mul_top] using ha

private def seriesLevel (R : Type u) [hR : CommRing R] [hHensel : HenselianLocalRing R]
    (n : ℕ) : PowerSeries R →+* henselianOrigin R ⧸ henselianVariableIdeal R ^ n :=
  ((Ideal.quotEquivOfEq (henselianVariableIdeal_pow R n)).symm :
      henselianPowerQuotient R n →+* henselianOrigin R ⧸ henselianVariableIdeal R ^ n).comp
    (((henselianPowerQuotientEquiv R n).symm :
      polynomialPowerQuotient R n →+* henselianPowerQuotient R n).comp (truncQuot R n))

private theorem seriesLevel_compatible (R : Type u) [hR : CommRing R]
    [hHensel : HenselianLocalRing R] {m n : ℕ} (hle : m ≤ n) :
    (Ideal.Quotient.factorPow (henselianVariableIdeal R) hle).comp (seriesLevel R n) =
      seriesLevel R m := by
  ext s
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective
    ((henselianPowerQuotientEquiv R n).symm (truncQuot R n s))
  change Ideal.Quotient.factorPow (henselianVariableIdeal R) hle
      ((Ideal.quotEquivOfEq (henselianVariableIdeal_pow R n)).symm
        ((henselianPowerQuotientEquiv R n).symm (truncQuot R n s))) =
    (Ideal.quotEquivOfEq (henselianVariableIdeal_pow R m)).symm
      ((henselianPowerQuotientEquiv R m).symm (truncQuot R m s))
  rw [← truncQuot_projection R hle s, ← henselianPowerQuotientEquiv_symm_projection R hle, ← hy,
    Ideal.quotEquivOfEq_symm, Ideal.quotEquivOfEq_symm, henselianPowerProjection]
  simp only [Ideal.Quotient.factorPow, Ideal.quotEquivOfEq_mk, Ideal.Quotient.factor_mk]

private def seriesToCompletion (R : Type u) [hR : CommRing R]
    [hHensel : HenselianLocalRing R] :
    PowerSeries R →+* AdicCompletion (henselianVariableIdeal R) (henselianOrigin R) :=
  AdicCompletion.liftRingHom (henselianVariableIdeal R) (seriesLevel R)
    (fun hle => seriesLevel_compatible R hle)

private theorem eval_seriesToCompletion (R : Type u) [hR : CommRing R]
    [hHensel : HenselianLocalRing R] (n : ℕ) (s : PowerSeries R) :
    henselianPowerQuotientEquiv R n (henselianCompletionEval R n (seriesToCompletion R s)) =
      truncQuot R n s := by
  change henselianPowerQuotientEquiv R n
      (Ideal.quotEquivOfEq (henselianVariableIdeal_pow R n)
        (AdicCompletion.evalₐ (henselianVariableIdeal R) n (seriesToCompletion R s))) = _
  rw [seriesToCompletion, AdicCompletion.evalₐ_liftRingHom]
  change henselianPowerQuotientEquiv R n
      (Ideal.quotEquivOfEq (henselianVariableIdeal_pow R n)
        ((Ideal.quotEquivOfEq (henselianVariableIdeal_pow R n)).symm
          ((henselianPowerQuotientEquiv R n).symm (truncQuot R n s)))) = _
  rw [RingEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]

private theorem completion_levels_compatible (R : Type u) [hR : CommRing R]
    [hHensel : HenselianLocalRing R] {m n : ℕ} (h : m ≤ n)
    (z : AdicCompletion (henselianVariableIdeal R) (henselianOrigin R)) :
    polynomialPowerProjection R h
        (henselianPowerQuotientEquiv R n (henselianCompletionEval R n z)) =
      henselianPowerQuotientEquiv R m (henselianCompletionEval R m z) := by
  rw [← henselianPowerQuotientEquiv_projection R h]
  congr 1
  change henselianPowerProjection R h (Ideal.quotEquivOfEq (henselianVariableIdeal_pow R n)
      (AdicCompletion.evalₐ (henselianVariableIdeal R) n z)) =
    Ideal.quotEquivOfEq (henselianVariableIdeal_pow R m)
      (AdicCompletion.evalₐ (henselianVariableIdeal R) m z)
  rw [← evalₐ_factor (henselianVariableIdeal R) h z]
  obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective
    (AdicCompletion.evalₐ (henselianVariableIdeal R) n z)
  rw [← hw, Ideal.quotEquivOfEq_mk, henselianPowerProjection, Ideal.Quotient.factor_mk,
    Ideal.Quotient.factor_mk, Ideal.quotEquivOfEq_mk]

private theorem seriesToCompletion_injective (R : Type u) [hR : CommRing R]
    [hHensel : HenselianLocalRing R] :
    Function.Injective (seriesToCompletion R) := by
  intro s t hst
  apply truncQuot_ext R
  intro n
  rw [← eval_seriesToCompletion R n s, ← eval_seriesToCompletion R n t, hst]

private theorem seriesToCompletion_surjective (R : Type u) [hR : CommRing R]
    [hHensel : HenselianLocalRing R] :
    Function.Surjective (seriesToCompletion R) := by
  intro z
  let y : ∀ n, polynomialPowerQuotient R n := fun n =>
    henselianPowerQuotientEquiv R n (henselianCompletionEval R n z)
  let q : ℕ → R[X] := fun n => Classical.choose (Ideal.Quotient.mk_surjective (y n))
  have hq : ∀ n, Ideal.Quotient.mk (polynomialPowerIdeal R n) (q n) = y n := fun n =>
    Classical.choose_spec (Ideal.Quotient.mk_surjective (y n))
  have hcoeff : ∀ {d n : ℕ}, d < n → (q (d + 1)).coeff d = (q n).coeff d := by
    intro d n hdn
    have hc := completion_levels_compatible R (Nat.succ_le_of_lt hdn) z
    change polynomialPowerProjection R _ (y n) = y (d + 1) at hc
    rw [← hq n, ← hq (d + 1), polynomialPowerProjection, Ideal.Quotient.factor_mk,
      Ideal.Quotient.eq, Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff] at hc
    have hd := hc d (Nat.lt_succ_self d)
    rw [Polynomial.coeff_sub, sub_eq_zero] at hd
    exact hd.symm
  let s : PowerSeries R := PowerSeries.mk fun d => (q (d + 1)).coeff d
  have hs : ∀ n, truncQuot R n s = y n := by
    intro n
    rw [← hq n, truncQuot_apply, Ideal.Quotient.eq, Ideal.mem_span_singleton,
      Polynomial.X_pow_dvd_iff]
    intro d hd
    rw [Polynomial.coeff_sub, PowerSeries.coeff_trunc, if_pos hd, PowerSeries.coeff_mk,
      hcoeff hd, sub_self]
  refine ⟨s, AdicCompletion.ext_evalₐ fun n => ?_⟩
  have h1 := eval_seriesToCompletion R n s
  rw [hs n] at h1
  have h2 := (henselianPowerQuotientEquiv R n).injective h1
  exact (Ideal.quotEquivOfEq (henselianVariableIdeal_pow R n)).injective h2

private lemma henselianCompletion_comparison
    (R : Type u) [hR : CommRing R] [hHensel : HenselianLocalRing R] :
    ∃ e : AdicCompletion (henselianVariableIdeal R) (henselianOrigin R) ≃+* PowerSeries R,
      ∀ (n : ℕ) (z : AdicCompletion (henselianVariableIdeal R) (henselianOrigin R)),
        henselianPowerQuotientEquiv R n (henselianCompletionEval R n z) =
          Ideal.Quotient.mk (polynomialPowerIdeal R n) (PowerSeries.trunc n (e z)) := by
  let G := RingEquiv.ofBijective (seriesToCompletion R)
    ⟨seriesToCompletion_injective R, seriesToCompletion_surjective R⟩
  refine ⟨G.symm, fun n z => ?_⟩
  have hz : seriesToCompletion R (G.symm z) = z := G.apply_symm_apply z
  calc henselianPowerQuotientEquiv R n (henselianCompletionEval R n z)
      = henselianPowerQuotientEquiv R n
          (henselianCompletionEval R n (seriesToCompletion R (G.symm z))) := by rw [hz]
    _ = truncQuot R n (G.symm z) := eval_seriesToCompletion R n _
    _ = _ := truncQuot_apply R n _

/-- The $t$-adic completion of $R\langle t\rangle$ is $R[[t]]$ -/
theorem _root_.solution
    (R : Type u) [hR : CommRing R] [hHensel : HenselianLocalRing R]
    [hNoeth : IsNoetherianRing R] :
    ∃ e : AdicCompletion (henselianVariableIdeal R) (henselianOrigin R) ≃+* PowerSeries R,
      (∀ (n : ℕ) (z : AdicCompletion (henselianVariableIdeal R) (henselianOrigin R)),
        henselianPowerQuotientEquiv R n (henselianCompletionEval R n z) =
          Ideal.Quotient.mk (polynomialPowerIdeal R n) (PowerSeries.trunc n (e z))) ∧
      Function.Injective
        (e.toRingHom.comp (algebraMap (henselianOrigin R)
          (AdicCompletion (henselianVariableIdeal R) (henselianOrigin R)))) := by
  obtain ⟨e, he⟩ := henselianCompletion_comparison R
  refine ⟨e, he, ?_⟩
  exact e.injective.comp (henselianCompletionMap_injective R)

end Polynomial
end

end
