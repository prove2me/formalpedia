-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.AcycLocal.kc_data
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T10:04:24.16773+00:00
-- url     : https://prove2.me/submissions/305551cb-d956-470c-9bf6-7960c2224f66

import Mathlib
import Definitions.hex_24.hex_55.Def_WeilConjectures_PoincareDuality_AcycLocalReduce
import Definitions.hex_09.hex_3c.Def_WeilConjectures_Etale_HenselizationPairHeavy
import Definitions.hex_47.hex_0c.Def_WeilConjectures_Etale_OShLiftOutHeavy
import Definitions.hex_71.hex_0c.Def_WeilConjectures_Etale_PairHenselizationLiftOutHeavy
import Theorems.hex_b5.hex_ae.Thm_WeilConjectures_Etale_eq_of_mk_eq
import Theorems.hex_66.hex_a7.Thm_WeilConjectures_Etale_mem_range_of_etale
import Theorems.hex_3e.hex_97.Thm_WeilConjectures_PoincareDuality_AcycLocal_exists_K1
import Theorems.hex_48.hex_e8.Thm_WeilConjectures_PoincareDuality_AcycLocal_g_sub_pow_mem
import Theorems.hex_4c.hex_54.Thm_WeilConjectures_PoincareDuality_AcycLocal_isAlgOver_of_finite
import Theorems.hex_d8.hex_75.Thm_WeilConjectures_PoincareDuality_AcycLocal_ker_resA1
import Theorems.hex_87.hex_d1.Thm_WeilConjectures_Etale_existsIntegralClosureComponentOfQuotientSection
import Theorems.hex_aa.hex_bb.Thm_WeilConjectures_Etale_quotientTensorIncludeRight_ker
import Theorems.hex_18.hex_fe.Thm_HenselianLocalRing_of_moduleFinite_of_isLocalRing

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.AcycLocal.kc_data`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace WeilConjectures.Etale.Henselization

open WeilConjectures.Etale

section EtaleHom

variable {R : Type} [CommRing R] {C : Type} [CommRing C] [Algebra R C] (J : Ideal C)
  [HenselianRing C J]

end EtaleHom

section LiftOut

variable {R : Type} [CommRing R] (I : Ideal R) {C : Type} [CommRing C] [Algebra R C]
  (J : Ideal C) [HenselianRing C J] (hIJ : I.map (algebraMap R C) ≤ J)

lemma liftOut_ι (j : PairNbhd I) (b : (pairAlg I).obj j) :
    liftOut I J hIJ ((colimit.ι (pairAlg I) j).hom b) = stageLift I J hIJ j b := by
  have h := (isColimitPairRingCocone I).fac (liftCocone I J hIJ) j
  exact congrArg (fun q ↦ (CommRingCat.Hom.hom q) b) h

lemma liftOut_algebraMap (r : R) :
    liftOut I J hIJ (algebraMap R (pairHenselization I) r) = algebraMap R C r := by
  obtain ⟨j⟩ : Nonempty (PairNbhd I) := IsFiltered.nonempty
  have h : algebraMap R (pairHenselization I) r =
      (colimit.ι (pairAlg I) j).hom (algebraMap R ((pairAlg I).obj j) r) :=
    ((colimit.ι (pairAlg I) j).hom.commutes r).symm
  rw [h, liftOut_ι, AlgHom.commutes]

end LiftOut

end WeilConjectures.Etale.Henselization
end

end

section

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open scoped TensorProduct

namespace WeilConjectures.Etale

open WeilConjectures.Etale.Henselization

section LiftOutSh

variable {R : Type} [CommRing R] {Ω : Type} [Field Ω] [IsSepClosed Ω]
  (s : Spec (.of Ω) ⟶ Spec (.of R))

variable {C : Type} [CommRing C] [Algebra R C] (J : Ideal C) [HenselianRing C J]
  (ε : C ⧸ J →+* Ω) (hε : Function.Injective ε)
  (hcomp : ∀ r : R, ε (Ideal.Quotient.mk J (algebraMap R C r)) = ptR s r)
  (hrange : ∀ (V : ANbhd s) (b : Γ(V.1.1.left, ⊤)), (evalAt s V.1).hom b ∈ ε.range)

lemma liftOutSh_ι (V : ANbhd s) (b : Γ(V.1.1.left, ⊤)) :
    liftOutSh s J ε hε hcomp hrange ((colimit.ι (shDiagram s) (op V.1)).hom b) =
      stageLiftSh s J ε hε hcomp hrange V b := by
  have h := (isColimitA s).fac (liftCoconeSh s J ε hε hcomp hrange) (op V)
  exact congrArg (fun q ↦ (CommRingCat.Hom.hom q) b) h

lemma liftOutSh_ιR (R' : CommRingCat) (g : Spec R' ⟶ Spec (.of R)) [AlgebraicGeometry.Etale g]
    (ψ : R' ⟶ CommRingCat.of Ω) (h : Spec.map ψ ≫ g = s) (r : R') :
    liftOutSh s J ε hε hcomp hrange (ιR s R' g ψ h r) =
      stageLiftSh s J ε hε hcomp hrange (specANbhd s R' g ψ h) ((Scheme.ΓSpecIso R').inv.hom r) :=
  liftOutSh_ι s J ε hε hcomp hrange (specANbhd s R' g ψ h) _

lemma evalAt_specNbhd (R' : CommRingCat) (g : Spec R' ⟶ Spec (.of R)) [AlgebraicGeometry.Etale g]
    (ψ : R' ⟶ CommRingCat.of Ω) (h : Spec.map ψ ≫ g = s) (r : R') :
    (evalAt s (specNbhd s R' g ψ h)).hom ((Scheme.ΓSpecIso R').inv.hom r) =
      (shToΩ s).hom (ιR s R' g ψ h r) :=
  (congrArg (fun q ↦ (CommRingCat.Hom.hom q) ((Scheme.ΓSpecIso R').inv.hom r))
    (ι_shToΩ s (specNbhd s R' g ψ h))).symm

lemma ε_mk_liftOutSh (x : OSh s) :
    ε (Ideal.Quotient.mk J (liftOutSh s J ε hε hcomp hrange x)) = (shToΩ s).hom x := by
  obtain ⟨R', g, _, ψ, h, r, rfl⟩ := exists_ιR s x
  rw [liftOutSh_ιR, ε_mk_stageLiftSh]
  exact evalAt_specNbhd s R' g ψ h r

end LiftOutSh

section Uniq

variable {R : Type} [CommRing R] {Ω : Type} [Field Ω] [IsSepClosed Ω]
  (s : Spec (.of Ω) ⟶ Spec (.of R)) {C : Type} [CommRing C] [Algebra R C] (J : Ideal C)
  [HenselianRing C J]

end Uniq

end WeilConjectures.Etale
end

end

section

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false

open Polynomial IsLocalRing
open scoped TensorProduct

namespace WeilConjectures.PoincareDuality.AcycLocal

section Residue

variable {A : Type} [CommRing A] [IsLocalRing A] (P : Ideal A[X]) [hPm : P.IsMaximal]
  (hP : P.comap C = maximalIdeal A)

end Residue

section A1

variable {A : Type} [CommRing A] [IsLocalRing A] [IsSepClosed (ResidueField A)]
  (P : Ideal A[X]) [hPm : P.IsMaximal] (hP : P.comap C = maximalIdeal A)

include hP in
lemma kx_isSepClosed : IsSepClosed (Kx P) := by
  letI := kxAlg P hP
  haveI := kx_finite P hP
  haveI : Algebra.IsAlgebraic (ResidueField A) (Kx P) := Algebra.IsAlgebraic.of_finite _ _
  exact Algebra.IsAlgebraic.isSepClosed (F := ResidueField A)

lemma exists_g :
    letI := kxAlg P hP
    ∃ g : A[X], g.Monic ∧ g.map (residue A) = minpoly (ResidueField A) (xbar P) := by
  letI := kxAlg P hP
  haveI := kx_finite P hP
  have hm : (minpoly (ResidueField A) (xbar P)).Monic :=
    minpoly.monic (Algebra.IsIntegral.isIntegral _)
  have hl : minpoly (ResidueField A) (xbar P) ∈ Polynomial.lifts (residue A) :=
    Polynomial.lifts_iff_coeff_lifts _ |>.mpr fun n ↦ Ideal.Quotient.mk_surjective _
  obtain ⟨g, hg, -, hgm⟩ := Polynomial.lifts_and_degree_eq_and_monic hl hm
  exact ⟨g, hgm, hg⟩

variable (g : A[X]) (hg : g.Monic)
  (hgm : letI := kxAlg P hP; g.map (residue A) = minpoly (ResidueField A) (xbar P))

include hg in
lemma A1_free : Module.Free A (A1 g) := Module.Free.of_basis (AdjoinRoot.powerBasis' hg).basis
include hg in
lemma A1_finite : Module.Finite A (A1 g) := Module.Finite.of_basis (AdjoinRoot.powerBasis' hg).basis

lemma resA1_mk (p : A[X]) : resA1 P hP g hgm (AdjoinRoot.mk g p) = Ideal.Quotient.mk P p := by
  rw [resA1, AdjoinRoot.lift_mk]
  have h : (eval₂RingHom (algebraMap A (Kx P)) (xbar P)) = (Ideal.Quotient.mk P) := by
    refine Polynomial.ringHom_ext (fun c ↦ ?_) ?_ <;> simp [xbar]; rfl
  exact RingHom.congr_fun h p

lemma resA1_root : resA1 P hP g hgm (AdjoinRoot.root g) = xbar P := AdjoinRoot.lift_root _

lemma resA1_surjective : Function.Surjective (resA1 P hP g hgm) := by
  intro z
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  exact ⟨AdjoinRoot.mk g p, resA1_mk P hP g hgm p⟩

include hgm in
lemma m1_isMaximal : ((maximalIdeal A).map (algebraMap A (A1 g))).IsMaximal := by
  rw [← ker_resA1 P hP g hgm]
  exact RingHom.ker_isMaximal_of_surjective _ (resA1_surjective P hP g hgm)

include hg hgm in

lemma isLocalRing_A1 : IsLocalRing (A1 g) := by
  haveI := m1_isMaximal P hP g hgm
  haveI : Module.Finite A (A1 g) := A1_finite g hg
  have hjac : (maximalIdeal A).map (algebraMap A (A1 g)) ≤ Ideal.jacobson ⊥ :=
    WeilConjectures.Etale.HenselPair.map_le_jacobson_of_isIntegral
      (by rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top])
  refine IsLocalRing.of_unique_max_ideal ⟨_, m1_isMaximal P hP g hgm, fun M hM ↦ ?_⟩
  exact ((m1_isMaximal P hP g hgm).eq_of_le hM.ne_top
    (hjac.trans (sInf_le ⟨bot_le, hM⟩))).symm

include hgm in
lemma maximalIdeal_A1 [IsLocalRing (A1 g)] :
    maximalIdeal (A1 g) = (maximalIdeal A).map (algebraMap A (A1 g)) :=
  ((IsLocalRing.eq_maximalIdeal (m1_isMaximal P hP g hgm))).symm

end A1

end WeilConjectures.PoincareDuality.AcycLocal
end

end

section

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Polynomial IsLocalRing
open scoped TensorProduct

namespace WeilConjectures.PoincareDuality.AcycLocal

open WeilConjectures.Etale WeilConjectures.Etale.Henselization

section Base

variable {A : Type} [CommRing A] {Ω : Type} [Field Ω] [IsSepClosed Ω]
  (a : Spec (.of Ω) ⟶ Spec (.of A[X]))

lemma ι_stageAlg (V : Nbhd a) (r : A[X]) :
    (colimit.ι (shDiagram a) (op V)).hom (stageAlg a V r) = bX a r := by
  have h := colimit.w (shDiagram a) (toV₀ a V).op
  have := congrArg (fun q ↦ (CommRingCat.Hom.hom q) ((Scheme.ΓSpecIso (.of A[X])).inv.hom r)) h
  refine this.trans ?_
  change (colimit.ι (shDiagram a) (op (V₀ a).1)).hom
    ((Scheme.Hom.appTop (𝟙 (Spec (.of A[X])))).hom ((Scheme.ΓSpecIso (.of A[X])).inv.hom r)) = _
  rw [Scheme.Hom.id_appTop]
  rfl

lemma shToΩ_bX (r : A[X]) : (shToΩ a).hom (bX a r) = ptR a r := by
  have h := congrArg (fun q ↦ (CommRingCat.Hom.hom q) (stageAlg a (V₀ a).1 r))
    (ι_shToΩ a (V₀ a).1)
  exact h.trans (evalAt_stageAlg a (V₀ a).1 r)

end Base

section TensorRight

variable {A : Type} [CommRing A] (B : Type) [CommRing B] [Algebra A B] {K : Type} [Field K]
  (φ : A →+* K) (K₁ : Type) [Field K₁] [Algebra K K₁]

end TensorRight

section Main

variable {A : Type} [CommRing A] [HenselianLocalRing A] [IsSepClosed (ResidueField A)]
  [IsNoetherianRing A] {Ω : Type} [Field Ω] [IsSepClosed Ω] (a : Spec (.of Ω) ⟶ Spec (.of A[X]))

variable [hPm : (Px a).IsMaximal] (hPc : (Px a).comap C = maximalIdeal A)

lemma χx_mk (r : A[X]) : χx a (Ideal.Quotient.mk (Px a) r) = ptR a r := rfl

include hPc in

lemma evalAt_mem_range (V : ANbhd a) (b : Γ(V.1.1.left, ⊤)) :
    (evalAt a V.1).hom b ∈ (χx a).range := by
  letI := (stageAlg a V.1).toAlgebra
  haveI : IsAffine V.1.1.left := V.2
  haveI : Algebra.Etale A[X] Γ(V.1.1.left, ⊤) :=
    RingHom.etale_algebraMap.mp (stageAlg_etale a V.1)
  exact mem_range_of_etale (B := Γ(V.1.1.left, ⊤)) (Px a) (kx_isSepClosed (Px a) hPc) (χx a)
    ((evalAt a V.1).hom : Γ(V.1.1.left, ⊤) →+* Ω)
    (RingHom.ext fun r ↦ evalAt_stageAlg a V.1 r) b

include hPc in

lemma exists_sub_bX_mem (x : OSh a) : ∃ r : A[X], x - bX a r ∈ maximalIdeal (OSh a) := by
  obtain ⟨R', g', _, ψ, h, r', rfl⟩ := exists_ιR a x
  obtain ⟨z, hz⟩ := evalAt_mem_range a hPc (specANbhd a R' g' ψ h) ((Scheme.ΓSpecIso R').inv.hom r')
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
  refine ⟨r, (mem_maximalIdeal_iff a _).mpr ?_⟩
  have e := evalAt_specNbhd a R' g' ψ h r'
  rw [map_sub, shToΩ_bX, sub_eq_zero]
  exact e.symm.trans (hz.symm.trans (χx_mk a r))

include hPc in
lemma shToΩ_mem_range (x : OSh a) : (shToΩ a).hom x ∈ (ptR a).range := by
  obtain ⟨r, hr⟩ := exists_sub_bX_mem a hPc x
  refine ⟨r, ?_⟩
  have := (mem_maximalIdeal_iff a _).mp hr
  rw [map_sub, sub_eq_zero, shToΩ_bX] at this
  exact this.symm

include hPc in
lemma bX_mem_of_mem {r : A[X]} (hr : r ∈ Px a) : bX a r ∈ maximalIdeal (OSh a) := by
  rw [mem_maximalIdeal_iff, shToΩ_bX, ← RingHom.mem_ker, ker_ptR]; exact hr

include hPc in

/-- A finite extension of the base making a point rational -/
theorem _root_.solution {K : Type} [Field K] (φ : A →+* K) (hφ : IsAlgOver φ) :
    ∃ (g : A[X]) (_ : g.Monic) (_ : HenselianLocalRing (A1 g)) (_ : IsNoetherianRing (A1 g))
      (_ : IsSepClosed (ResidueField (A1 g))) (K₁ : Type) (_ : Field K₁) (_ : Algebra K K₁)
      (_ : Module.Finite K K₁) (φ₁ : A1 g →+* K₁)
      (_ : φ₁.comp (algebraMap A (A1 g)) = (algebraMap K K₁).comp φ) (_ : IsAlgOver φ₁),
      letI := (tBase (A1 g) (maximalIdeal (A1 g))).toAlgebra; letI := φ₁.toAlgebra
      letI : Algebra A (OSh a) := (baseOSh a).toAlgebra; letI : Algebra A K := φ.toAlgebra
      letI : Algebra A K₁ := ((algebraMap K K₁).comp φ).toAlgebra
      ∃ (χ : OSh a ⊗[A] K →+* THens (A1 g) (maximalIdeal (A1 g)) ⊗[A1 g] K₁)
        (lam : THens (A1 g) (maximalIdeal (A1 g)) ⊗[A1 g] K₁ →+* OSh a ⊗[A] K₁),
        ∀ x, lam (χ x) = tensorRight (OSh a) φ K₁ x := by
  classical

  obtain ⟨g, hg, hgm⟩ := exists_g (Px a) hPc
  haveI := A1_free g hg
  haveI := A1_finite g hg
  haveI := isLocalRing_A1 (Px a) hPc g hg hgm
  haveI : HenselianLocalRing (A1 g) := HenselianLocalRing.of_moduleFinite_of_isLocalRing (R := A)
  haveI : IsNoetherianRing (A1 g) := IsNoetherianRing.of_finite A (A1 g)
  have hm₁ := maximalIdeal_A1 (Px a) hPc g hgm
  have hres : IsSepClosed (ResidueField (A1 g)) := by
    haveI : IsLocalRing (A1 g) := isLocalRing_A1 (Px a) hPc g hg hgm
    haveI : Module.Finite (ResidueField A) (ResidueField (A1 g)) := inferInstance
    haveI : Algebra.IsAlgebraic (ResidueField A) (ResidueField (A1 g)) :=
      Algebra.IsAlgebraic.of_finite _ _
    exact Algebra.IsAlgebraic.isSepClosed (F := ResidueField A)
  let τ : A1 g := AdjoinRoot.root g
  let ω₁ : A1 g →+* Ω := (χx a).comp (resA1 (Px a) hPc g hgm)
  have hω₁alg : ∀ c : A, ω₁ (algebraMap A (A1 g) c) = ptR a (C c) := fun c ↦ by
    change χx a (resA1 (Px a) hPc g hgm (AdjoinRoot.mk g (C c))) = _
    rw [resA1_mk, χx_mk]
  have hω₁mk : ∀ p : A[X], ω₁ (AdjoinRoot.mk g p) = ptR a p := fun p ↦ by
    change χx a (resA1 (Px a) hPc g hgm (AdjoinRoot.mk g p)) = _
    rw [resA1_mk, χx_mk]
  have hω₁τ : ω₁ τ = ptR a X := by
    change χx a (resA1 (Px a) hPc g hgm (AdjoinRoot.root g)) = _
    rw [resA1_root, χx_mk]
  have hkerω₁ : RingHom.ker ω₁ = maximalIdeal (A1 g) := by
    rw [hm₁, ← ker_resA1 (Px a) hPc g hgm]
    exact RingHom.ker_comp_of_injective _ (χx a).injective

  letI : Algebra A (OSh a) := (baseOSh a).toAlgebra

  let H₁ := THens (A1 g) (maximalIdeal (A1 g))
  let θ : A[X] →+* (A1 g)[X] := eval₂RingHom (C.comp (algebraMap A (A1 g))) (X + C τ)
  let alg₁ : (A1 g)[X] →+* H₁ := algebraMap (A1 g)[X] H₁
  letI : Algebra A[X] H₁ := (alg₁.comp θ).toAlgebra
  let J₁ : Ideal H₁ := (tIdeal (A1 g) (maximalIdeal (A1 g))).map alg₁
  let ω₀ : (A1 g)[X] →+* Ω := ω₁.comp (Polynomial.evalRingHom 0)
  have hω₀ : tIdeal (A1 g) (maximalIdeal (A1 g)) ≤ RingHom.ker ω₀ := by
    unfold tIdeal
    refine sup_le ?_ ?_
    · rw [Ideal.map_le_iff_le_comap]
      intro c hc
      rw [Ideal.mem_comap, RingHom.mem_ker]
      change ω₁ ((C c).eval 0) = 0
      rw [eval_C, ← RingHom.mem_ker, hkerω₁]; exact hc
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      change ω₁ ((X : (A1 g)[X]).eval 0) = 0
      rw [eval_X, map_zero]
  let ε₀ : (A1 g)[X] ⧸ tIdeal (A1 g) (maximalIdeal (A1 g)) →+* Ω :=
    Ideal.Quotient.lift _ ω₀ hω₀
  let ε : H₁ ⧸ J₁ →+* Ω :=
    ε₀.comp (quotientEquiv (tIdeal (A1 g) (maximalIdeal (A1 g)))).toRingHom
  have hε₀ : Function.Injective ε₀ := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [Ideal.Quotient.eq_zero_iff_mem]
    have h0 : ω₁ (p.eval 0) = 0 := hz
    have hp0 : p.eval 0 ∈ maximalIdeal (A1 g) := by rw [← hkerω₁]; exact h0
    have e : p = C (p.coeff 0) + (p - C (p.coeff 0)) := by ring
    rw [e]
    show _ ∈ (maximalIdeal (A1 g)).map C ⊔ Ideal.span {X}
    refine Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mem_map_of_mem C ?_))
      (Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr X_dvd_sub_C))
    rw [coeff_zero_eq_eval_zero]; exact hp0
  have hε : Function.Injective ε := hε₀.comp (quotientEquiv _).injective
  have hθC : ∀ c : A, θ (C c) = C (algebraMap A (A1 g) c) := fun c ↦ eval₂_C _ _
  have hθX : θ X = X + C τ := eval₂_X _ _
  have hθ : ∀ r : A[X], ω₁ ((θ r).eval 0) = ptR a r := by
    intro r
    have : ω₁.comp ((Polynomial.evalRingHom 0).comp θ) = ptR a := by
      refine Polynomial.ringHom_ext (fun c ↦ ?_) ?_
      · change ω₁ ((θ (C c)).eval 0) = _
        rw [hθC, eval_C, hω₁alg]
      · change ω₁ ((θ X).eval 0) = _
        rw [hθX, eval_add, eval_X, eval_C, zero_add, hω₁τ]
    exact RingHom.congr_fun this r
  have hcomp : ∀ r : A[X], ε (Ideal.Quotient.mk J₁ (algebraMap A[X] H₁ r)) = ptR a r := by
    intro r
    change ε₀ ((quotientEquiv (tIdeal (A1 g) (maximalIdeal (A1 g))))
      (Ideal.Quotient.mk ((tIdeal (A1 g) (maximalIdeal (A1 g))).map
        (algebraMap (A1 g)[X] H₁)) (algebraMap (A1 g)[X] H₁ (θ r)))) = _
    rw [quotientEquiv_mk_algebraMap]
    exact hθ r
  have hrange : ∀ (V : ANbhd a) (b : Γ(V.1.1.left, ⊤)), (evalAt a V.1).hom b ∈ ε.range := by
    intro V b
    obtain ⟨z, hz⟩ := evalAt_mem_range a hPc V b
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
    refine ⟨Ideal.Quotient.mk J₁ (algebraMap A[X] H₁ r), ?_⟩
    rw [hcomp, ← hz, χx_mk]

  let Φ₁ : OSh a →+* H₁ := liftOutSh a J₁ ε hε hcomp hrange
  have hΦ₁ι : ∀ (V : ANbhd a) (r : A[X]),
      Φ₁ ((colimit.ι (shDiagram a) (op V.1)).hom (stageAlg a V.1 r)) = alg₁ (θ r) := fun V r ↦
    (liftOutSh_ι a J₁ ε hε hcomp hrange V _).trans
      (RingHom.congr_fun (stageLiftSh_comp a J₁ ε hε hcomp hrange V) r)
  have hΦ₁bX : ∀ r, Φ₁ (bX a r) = alg₁ (θ r) := hΦ₁ι (V₀ a)
  have hΦ₁m : ∀ y ∈ maximalIdeal (OSh a), Φ₁ y ∈ J₁ := by
    intro y hy
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    apply hε
    rw [map_zero]
    exact (ε_mk_liftOutSh a J₁ ε hε hcomp hrange y).trans ((mem_maximalIdeal_iff a y).mp hy)

  let T := OSh a ⊗[A] A1 g
  letI : Algebra A Ω := ((ptR a).comp C).toAlgebra
  let shA : OSh a →ₐ[A] Ω := { (shToΩ a).hom with commutes' := fun c ↦ shToΩ_bX a (C c) }
  let ω₁A : A1 g →ₐ[A] Ω := { ω₁ with commutes' := hω₁alg }
  let ωT : T →+* Ω := (Algebra.TensorProduct.lift shA ω₁A fun _ _ ↦ Commute.all _ _).toRingHom
  have hωT : ∀ (x : OSh a) (y : A1 g), ωT (x ⊗ₜ y) = (shToΩ a).hom x * ω₁ y := fun _ _ ↦ rfl
  have hrangeT : ∀ t : T, ωT t ∈ (ptR a).range := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, by rw [map_zero, map_zero]⟩
    | tmul x y =>
      rw [hωT]
      obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective y
      exact Subring.mul_mem _ (shToΩ_mem_range a hPc x) ⟨p, (hω₁mk p).symm⟩
    | add x y hx hy => rw [map_add]; exact Subring.add_mem _ hx hy
  let N : Ideal T := RingHom.ker ωT
  have hNmax : N.IsMaximal := by
    rw [Ideal.isMaximal_iff]
    refine ⟨fun h ↦ one_ne_zero ((map_one ωT).symm.trans h), fun J x hNJ hx hxJ ↦ ?_⟩
    obtain ⟨r, hr⟩ := hrangeT x
    have hr0 : r ∉ Px a := by
      intro hr'
      apply hx
      rw [RingHom.mem_ker, ← hr, ← RingHom.mem_ker, ker_ptR]
      exact hr'
    obtain ⟨y, i, hi, hyi⟩ := hPm.exists_inv hr0
    have hi0 : ptR a i = 0 := by rw [← RingHom.mem_ker, ker_ptR]; exact hi
    have hs : (bX a y ⊗ₜ[A] (1 : A1 g)) * x - 1 ∈ N := by
      rw [RingHom.mem_ker, map_sub, map_mul, hωT, map_one, mul_one, shToΩ_bX, ← hr, ← map_mul,
        map_one]
      have := congrArg (ptR a) hyi
      rw [map_add, map_one, hi0, add_zero] at this
      rw [this, sub_self]
    have := J.sub_mem (J.mul_mem_left (bX a y ⊗ₜ[A] (1 : A1 g)) hxJ) (hNJ hs)
    rwa [sub_sub_cancel] at this

  let z : T := bX a X ⊗ₜ[A] (1 : A1 g)
  let δ : T := z - (1 : OSh a) ⊗ₜ[A] τ
  have hωTδ : ωT δ = 0 := by
    rw [map_sub, hωT, hωT, map_one, mul_one, shToΩ_bX, map_one, one_mul, hω₁τ, sub_self]
  let mB : Ideal T := (maximalIdeal (OSh a)).map (algebraMap (OSh a) T)
  have halgT : ∀ y : OSh a, algebraMap (OSh a) T y = y ⊗ₜ[A] (1 : A1 g) := fun y ↦ by
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply]
  have hmBN : mB ≤ N := by
    rw [Ideal.map_le_iff_le_comap]
    intro y hy
    rw [Ideal.mem_comap, RingHom.mem_ker, halgT, hωT, map_one, mul_one]
    exact (mem_maximalIdeal_iff a y).mp hy
  have hmBjac : mB ≤ Ideal.jacobson ⊥ :=
    WeilConjectures.Etale.HenselPair.map_le_jacobson_of_isIntegral
      (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge
  have hAT : ∀ c : A, algebraMap A T c = baseOSh a c ⊗ₜ[A] (1 : A1 g) := fun c ↦
    Algebra.TensorProduct.algebraMap_apply c
  have hAT' : ∀ c : A, algebraMap A T c = (1 : OSh a) ⊗ₜ[A] algebraMap A (A1 g) c := fun c ↦
    Algebra.TensorProduct.algebraMap_apply' c
  have hev : ∀ p : A[X], bX a p ⊗ₜ[A] (1 : A1 g) = (p.map (algebraMap A T)).eval z := by
    intro p
    have : Algebra.TensorProduct.includeLeftRingHom.comp (bX a) =
        (Polynomial.evalRingHom z).comp (mapRingHom (algebraMap A T)) := by
      refine Polynomial.ringHom_ext (fun c ↦ ?_) ?_
      · change bX a (C c) ⊗ₜ[A] (1 : A1 g) = ((C c).map (algebraMap A T)).eval z
        rw [Polynomial.map_C, eval_C, hAT]; rfl
      · change bX a X ⊗ₜ[A] (1 : A1 g) = ((X : A[X]).map (algebraMap A T)).eval z
        rw [Polynomial.map_X, eval_X]
    exact RingHom.congr_fun this p
  have hR : ∀ p : A[X], (1 : OSh a) ⊗ₜ[A] AdjoinRoot.mk g p =
      (p.map (algebraMap A T)).eval ((1 : OSh a) ⊗ₜ[A] τ) := by
    intro p
    rw [← AdjoinRoot.aeval_eq, ← Algebra.TensorProduct.includeRight_apply,
      ← Polynomial.aeval_algHom_apply, Algebra.TensorProduct.includeRight_apply, Polynomial.aeval_def,
      Polynomial.eval_map]

  obtain ⟨d, hd⟩ := g_sub_pow_mem (Px a) hPc g hgm
  let ev : (A1 g)[X] →+* T :=
    eval₂RingHom (Algebra.TensorProduct.includeRight : A1 g →ₐ[A] T).toRingHom z
  have hevmap : ∀ p : A[X], ev (p.map (algebraMap A (A1 g))) = bX a p ⊗ₜ[A] (1 : A1 g) := by
    intro p
    rw [hev]
    change Polynomial.eval₂ _ z (p.map (algebraMap A (A1 g))) = _
    rw [Polynomial.eval₂_map, Polynomial.eval_map]
    congr 1
    exact RingHom.ext fun c ↦ ((Algebra.TensorProduct.includeRight : A1 g →ₐ[A] T).commutes c)
  have hδpow : δ ^ d ∈ mB := by
    have h1 : ev (g.map (algebraMap A (A1 g))) ∈ mB := by
      rw [hevmap, ← halgT]
      exact Ideal.mem_map_of_mem _ (bX_mem_of_mem a hPc (g_mem (Px a) hPc g hgm))
    have h2 : ev (g.map (algebraMap A (A1 g)) - (X - C τ) ^ d) ∈ mB := by
      have hle : ((maximalIdeal A).map (algebraMap A (A1 g))).map C ≤ mB.comap ev := by
        rw [Ideal.map_le_iff_le_comap, Ideal.comap_comap, Ideal.map_le_iff_le_comap,
          Ideal.comap_comap]
        intro c hc
        rw [Ideal.mem_comap]
        change ev (C (algebraMap A (A1 g) c)) ∈ mB
        change Polynomial.eval₂ _ z (C (algebraMap A (A1 g) c)) ∈ mB
        rw [eval₂_C]
        change (1 : OSh a) ⊗ₜ[A] algebraMap A (A1 g) c ∈ mB
        rw [← hAT', hAT, ← halgT]
        refine Ideal.mem_map_of_mem _ (bX_mem_of_mem a hPc ?_)
        rw [← Ideal.mem_comap, hPc]; exact hc
      exact hle hd
    have h3 : ev ((X - C τ) ^ d) = δ ^ d := by
      rw [map_pow, map_sub]
      change (Polynomial.eval₂ _ z X - Polynomial.eval₂ _ z (C τ)) ^ d = _
      rw [eval₂_X, eval₂_C]; rfl
    rw [← h3]
    have := mB.sub_mem h1 h2
    rw [map_sub, sub_sub_cancel] at this
    exact this
  have hδM : ∀ M : Ideal T, M.IsMaximal → δ ∈ M := fun M hM ↦
    hM.isPrime.mem_of_pow_mem d (hmBjac.trans (sInf_le ⟨bot_le, hM⟩) hδpow)

  have hdec : ∀ t : T, ∃ r : A[X], t - bX a r ⊗ₜ[A] (1 : A1 g) ∈ mB ⊔ Ideal.span {δ} := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, by rw [map_zero, TensorProduct.zero_tmul, sub_zero]; exact Ideal.zero_mem _⟩
    | tmul x y =>
      obtain ⟨r, hr⟩ := exists_sub_bX_mem a hPc x
      obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective y
      refine ⟨r * p, ?_⟩
      have e : x ⊗ₜ[A] AdjoinRoot.mk g p - bX a (r * p) ⊗ₜ[A] (1 : A1 g) =
          (x - bX a r) ⊗ₜ[A] (1 : A1 g) * ((1 : OSh a) ⊗ₜ[A] AdjoinRoot.mk g p) +
          (bX a r ⊗ₜ[A] (1 : A1 g)) * ((1 : OSh a) ⊗ₜ[A] AdjoinRoot.mk g p -
            bX a p ⊗ₜ[A] (1 : A1 g)) := by
        have e1 : x ⊗ₜ[A] AdjoinRoot.mk g p =
            (x ⊗ₜ[A] (1 : A1 g)) * ((1 : OSh a) ⊗ₜ[A] AdjoinRoot.mk g p) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        have e2 : bX a (r * p) ⊗ₜ[A] (1 : A1 g) =
            (bX a r ⊗ₜ[A] (1 : A1 g)) * (bX a p ⊗ₜ[A] (1 : A1 g)) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, map_mul]
        have e3 : (x - bX a r) ⊗ₜ[A] (1 : A1 g) =
            x ⊗ₜ[A] (1 : A1 g) - bX a r ⊗ₜ[A] (1 : A1 g) := TensorProduct.sub_tmul _ _ _
        rw [e1, e2, e3]
        ring
      rw [e]
      refine Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mul_mem_right _ _ ?_))
        (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ ?_))
      · rw [← halgT]; exact Ideal.mem_map_of_mem _ hr
      · rw [hR, hev, Ideal.mem_span_singleton]
        have h := Polynomial.sub_dvd_eval_sub ((1 : OSh a) ⊗ₜ[A] τ) z (p.map (algebraMap A T))
        have e2 : (1 : OSh a) ⊗ₜ[A] τ - z = -δ := by ring
        rw [e2, neg_dvd] at h
        exact h
    | add x y hx hy =>
      obtain ⟨r₁, h₁⟩ := hx
      obtain ⟨r₂, h₂⟩ := hy
      refine ⟨r₁ + r₂, ?_⟩
      have e : x + y - bX a (r₁ + r₂) ⊗ₜ[A] (1 : A1 g) =
          (x - bX a r₁ ⊗ₜ[A] (1 : A1 g)) + (y - bX a r₂ ⊗ₜ[A] (1 : A1 g)) := by
        rw [map_add, TensorProduct.add_tmul]; ring
      rw [e]; exact Ideal.add_mem _ h₁ h₂
  have hNle : ∀ M : Ideal T, M.IsMaximal → N ≤ M := by
    intro M hM t ht
    obtain ⟨r, hr⟩ := hdec t
    have hle : mB ⊔ Ideal.span {δ} ≤ M :=
      sup_le (hmBjac.trans (sInf_le ⟨bot_le, hM⟩))
        ((Ideal.span_singleton_le_iff_mem _).mpr (hδM M hM))
    have hleN : mB ⊔ Ideal.span {δ} ≤ N :=
      sup_le hmBN ((Ideal.span_singleton_le_iff_mem _).mpr hωTδ)
    have h0 : ωT (bX a r ⊗ₜ[A] (1 : A1 g)) = 0 := by
      have h1 : ωT (t - bX a r ⊗ₜ[A] (1 : A1 g)) = 0 := hleN hr
      rwa [map_sub, (RingHom.mem_ker).mp ht, zero_sub, neg_eq_zero] at h1
    rw [hωT, map_one, mul_one, shToΩ_bX, ← RingHom.mem_ker, ker_ptR] at h0
    have hb : bX a r ⊗ₜ[A] (1 : A1 g) ∈ M := by
      rw [← halgT]
      exact hmBjac.trans (sInf_le ⟨bot_le, hM⟩) (Ideal.mem_map_of_mem _ (bX_mem_of_mem a hPc h0))
    have := M.add_mem (hle hr) hb
    rwa [sub_add_cancel] at this
  haveI hTloc : IsLocalRing T := IsLocalRing.of_unique_max_ideal
    ⟨N, hNmax, fun M hM ↦ (hNmax.eq_of_le hM.ne_top (hNle M hM)).symm⟩
  have hmaxT : maximalIdeal T = N := (IsLocalRing.eq_maximalIdeal hNmax).symm
  haveI : HenselianLocalRing T := HenselianLocalRing.of_moduleFinite_of_isLocalRing (R := OSh a)

  let ρ : (A1 g)[X] →+* T :=
    eval₂RingHom (Algebra.TensorProduct.includeRight : A1 g →ₐ[A] T).toRingHom δ
  have hρC : ∀ c : A1 g, ρ (C c) = (1 : OSh a) ⊗ₜ[A] c := fun c ↦ eval₂_C _ _
  have hρX : ρ X = δ := eval₂_X _ _
  letI : Algebra (A1 g)[X] T := ρ.toAlgebra
  have hIJ₂ : (tIdeal (A1 g) (maximalIdeal (A1 g))).map (algebraMap (A1 g)[X] T) ≤
      maximalIdeal T := by
    rw [hmaxT]
    change (tIdeal (A1 g) (maximalIdeal (A1 g))).map ρ ≤ N
    rw [Ideal.map_le_iff_le_comap]
    unfold tIdeal
    refine sup_le ?_ ?_
    · rw [Ideal.map_le_iff_le_comap, Ideal.comap_comap]
      intro c hc
      rw [Ideal.mem_comap, RingHom.comp_apply, hρC, RingHom.mem_ker, hωT, map_one, one_mul,
        ← RingHom.mem_ker, hkerω₁]
      exact hc
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      change ρ X ∈ N
      rw [hρX]; exact hωTδ
  let Ψ : H₁ →+* T := liftOut (tIdeal (A1 g) (maximalIdeal (A1 g))) (maximalIdeal T) hIJ₂
  have hΨ : ∀ p, Ψ (alg₁ p) = ρ p := fun p ↦ liftOut_algebraMap _ _ hIJ₂ p
  have hΨJ₁ : ∀ h ∈ J₁, Ψ h ∈ maximalIdeal T := by
    intro h hh
    have := Ideal.mem_map_of_mem Ψ hh
    rw [Ideal.map_map, show Ψ.comp alg₁ = ρ from RingHom.ext hΨ] at this
    exact hIJ₂ this
  have hρθ : ∀ r : A[X], ρ (θ r) = bX a r ⊗ₜ[A] (1 : A1 g) := by
    intro r
    have : ρ.comp θ = Algebra.TensorProduct.includeLeftRingHom.comp (bX a) := by
      refine Polynomial.ringHom_ext (fun c ↦ ?_) ?_
      · change ρ (θ (C c)) = bX a (C c) ⊗ₜ[A] (1 : A1 g)
        rw [hθC, hρC, ← hAT', hAT]; rfl
      · change ρ (θ X) = bX a X ⊗ₜ[A] (1 : A1 g)
        rw [hθX, map_add, hρX, hρC]
        change z - _ + _ = z
        rw [sub_add_cancel]
    exact RingHom.congr_fun this r

  have hΨΦ : Ψ.comp Φ₁ = Algebra.TensorProduct.includeLeftRingHom := by
    letI : Algebra A[X] T := (Algebra.TensorProduct.includeLeftRingHom.comp (bX a)).toAlgebra
    refine eq_of_mk_eq a (maximalIdeal T) _ _ (fun V r ↦ ?_) (fun V r ↦ ?_) (fun x ↦ ?_)
    · change Ψ (Φ₁ _) = bX a r ⊗ₜ[A] (1 : A1 g)
      rw [hΦ₁ι, hΨ, hρθ]
    · change ((colimit.ι (shDiagram a) (op V.1)).hom (stageAlg a V.1 r)) ⊗ₜ[A] (1 : A1 g) =
        bX a r ⊗ₜ[A] (1 : A1 g)
      rw [ι_stageAlg]
    · rw [Ideal.Quotient.eq]
      obtain ⟨r, hr⟩ := exists_sub_bX_mem a hPc x
      have e : (Ψ.comp Φ₁) x - Algebra.TensorProduct.includeLeftRingHom x =
          Ψ (Φ₁ (x - bX a r)) - (x - bX a r) ⊗ₜ[A] (1 : A1 g) := by
        simp only [RingHom.comp_apply, map_sub, hΦ₁bX, hΨ, hρθ, TensorProduct.sub_tmul]
        change _ - x ⊗ₜ[A] (1 : A1 g) = _
        ring
      rw [e]
      refine Ideal.sub_mem _ (hΨJ₁ _ (hΦ₁m _ hr)) ?_
      rw [hmaxT, RingHom.mem_ker, hωT, map_one, mul_one]
      exact (mem_maximalIdeal_iff a _).mp hr

  obtain ⟨K₁, _, _, _, φ₁, hφ₁⟩ := exists_K1 (A₁ := A1 g) φ
  have hφ₁c : ∀ c : A, φ₁ (algebraMap A (A1 g) c) = algebraMap K K₁ (φ c) :=
    fun c ↦ RingHom.congr_fun hφ₁ c
  have hφ₁alg : IsAlgOver φ₁ := by
    intro y
    obtain ⟨c, hc, q, hqm, hq⟩ := isAlgOver_of_finite (K₁ := K₁) φ hφ y
    refine ⟨algebraMap A (A1 g) c, by rw [hφ₁c]; exact hc,
      q.map (algebraMap A (A1 g)), hqm.map _, ?_⟩
    rw [Polynomial.eval₂_map, hφ₁, hφ₁c]
    exact hq

  letI : Algebra (A1 g) H₁ := (tBase (A1 g) (maximalIdeal (A1 g))).toAlgebra
  letI : Algebra (A1 g) K₁ := φ₁.toAlgebra
  letI : Algebra A K := φ.toAlgebra
  let W := H₁ ⊗[A1 g] K₁
  letI : Algebra A W := ((algebraMap (A1 g) W).comp (algebraMap A (A1 g))).toAlgebra
  have hΦ₁β : ∀ c : A, Φ₁ (baseOSh a c) = tBase (A1 g) (maximalIdeal (A1 g)) (algebraMap A (A1 g) c) :=
    fun c ↦ by
      change Φ₁ (bX a (C c)) = alg₁ (C (algebraMap A (A1 g) c))
      rw [hΦ₁bX, hθC]
  let f : OSh a →ₐ[A] W :=
    { Algebra.TensorProduct.includeLeftRingHom.comp Φ₁ with
      commutes' := fun c ↦ by
        change Φ₁ (baseOSh a c) ⊗ₜ[A1 g] (1 : K₁) = algebraMap (A1 g) W (algebraMap A (A1 g) c)
        rw [hΦ₁β, Algebra.TensorProduct.algebraMap_apply]; rfl }
  let g' : K →ₐ[A] W :=
    { Algebra.TensorProduct.includeRight.toRingHom.comp (algebraMap K K₁) with
      commutes' := fun c ↦ by
        change (1 : H₁) ⊗ₜ[A1 g] algebraMap K K₁ (φ c) = algebraMap (A1 g) W (algebraMap A (A1 g) c)
        rw [← hφ₁c, Algebra.TensorProduct.algebraMap_apply']; rfl }
  let χ : OSh a ⊗[A] K →ₐ[A] W := Algebra.TensorProduct.lift f g' fun _ _ ↦ Commute.all _ _
  letI : Algebra A K₁ := ((algebraMap K K₁).comp φ).toAlgebra
  let Z := OSh a ⊗[A] K₁
  let ι₁A : K →ₐ[A] K₁ := { algebraMap K K₁ with commutes' := fun _ ↦ rfl }
  let j₁ : OSh a ⊗[A] K →ₐ[A] Z := Algebra.TensorProduct.map (AlgHom.id A _) ι₁A

  letI : Algebra (A1 g) Z :=
    ((Algebra.TensorProduct.includeRight : K₁ →ₐ[A] Z).toRingHom.comp φ₁).toAlgebra
  let φ₁A : A1 g →ₐ[A] K₁ := { φ₁ with commutes' := hφ₁c }
  let mapZ : T →ₐ[A] Z := Algebra.TensorProduct.map (AlgHom.id A (OSh a)) φ₁A
  let f₂ : H₁ →ₐ[A1 g] Z :=
    { mapZ.toRingHom.comp Ψ with
      commutes' := fun c₁ ↦ by
        change mapZ (Ψ (alg₁ (C c₁))) = (1 : OSh a) ⊗ₜ[A] φ₁ c₁
        rw [hΨ, hρC]
        rfl }
  let g₂ : K₁ →ₐ[A1 g] Z :=
    { (Algebra.TensorProduct.includeRight : K₁ →ₐ[A] Z).toRingHom with commutes' := fun _ ↦ rfl }
  let lam : W →ₐ[A1 g] Z := Algebra.TensorProduct.lift f₂ g₂ fun _ _ ↦ Commute.all _ _
  have hlam : ∀ x, lam (χ x) = j₁ x := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, map_zero]
    | tmul b k =>
      change lam (Φ₁ b ⊗ₜ[A1 g] (1 : K₁) * (1 : H₁) ⊗ₜ[A1 g] algebraMap K K₁ k) =
        b ⊗ₜ[A] algebraMap K K₁ k
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, Algebra.TensorProduct.lift_tmul]
      change mapZ ((Ψ.comp Φ₁) b) * ((1 : OSh a) ⊗ₜ[A] algebraMap K K₁ k) = _
      rw [hΨΦ]
      change (b ⊗ₜ[A] φ₁ 1) * ((1 : OSh a) ⊗ₜ[A] algebraMap K K₁ k) = _
      rw [map_one, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
  exact ⟨g, hg, inferInstance, inferInstance, hres, K₁, inferInstance, inferInstance, inferInstance,
    φ₁, hφ₁, hφ₁alg, χ.toRingHom, lam.toRingHom, fun x ↦ hlam x⟩

end Main

end WeilConjectures.PoincareDuality.AcycLocal
end

end
