-- Prove2me | solution 1 for WeilConjectures.Etale.HenselPair.bijective_locallyConstant_comap
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:57:59.6585+00:00
-- url     : https://prove2.me/submissions/b19fefcf-069c-422d-9516-b64f469fc9ae

import Mathlib
import Definitions.hex_ca.hex_a3.Def_WeilConjectures_Etale_HenselianLocConst

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.HenselPair.bijective_locallyConstant_comap`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open PrimeSpectrum

namespace WeilConjectures.Etale.HenselPair

universe u v w

variable {R : Type u} [CommRing R] (J : Ideal R)

/-- Locally constant functions on $\operatorname{Spec}R$ and $\operatorname{Spec}R/J$ when idempotents lift -/
theorem _root_.solution (hJ : J ≤ Ideal.jacobson ⊥)
    (hidem : ∀ ē : R ⧸ J, IsIdempotentElem ē → ∃ e : R, IsIdempotentElem e ∧
      Ideal.Quotient.mk J e = ē)
    (M : Type w) :
    Function.Bijective (fun f : LocallyConstant (PrimeSpectrum R) M ↦ f.comap (specQuotMap J)) := by
  classical
  constructor
  · intro f₁ f₂ h
    have hlc : IsLocallyConstant (fun p ↦ f₁ p ≠ f₂ p) :=
      IsLocallyConstant.comp₂ f₁.isLocallyConstant f₂.isLocallyConstant (fun a b ↦ a ≠ b)
    have hS : IsClosed {p | f₁ p ≠ f₂ p} := by
      have := (hlc.isClopen_fiber True).isClosed
      simpa using this
    have := eq_empty_of_isClosed_of_disjoint J hJ hS (fun q hq ↦
      hq (congrArg (fun g : LocallyConstant _ M ↦ g q) h))
    ext p
    by_contra hp
    exact (Set.eq_empty_iff_forall_notMem.mp this) p hp
  · intro g

    have hlift : ∀ m : Set.range g, ∃ e : R, IsIdempotentElem e ∧
        ∀ q, specQuotMap J q ∈ (basicOpen e : Set (PrimeSpectrum R)) ↔ g q = m := by
      intro m
      obtain ⟨ē, hē, hēU⟩ := exists_idempotent_basicOpen_eq_of_isClopen
        (g.isLocallyConstant.isClopen_fiber m.1)
      obtain ⟨e, he, rfl⟩ := hidem ē hē
      refine ⟨e, he, fun q ↦ ?_⟩
      exact (Set.ext_iff.mp hēU q).symm
    choose e he hU using hlift
    have hfin : Finite (Set.range g) := (g.range_finite).to_subtype

    have hcov : ∀ p : PrimeSpectrum R, ∃ m, p ∈ (basicOpen (e m) : Set (PrimeSpectrum R)) := by
      have hS : IsClosed (⋃ m, (basicOpen (e m) : Set (PrimeSpectrum R)))ᶜ := by
        refine (isOpen_iUnion fun m ↦ (basicOpen (e m)).isOpen).isClosed_compl
      have := eq_empty_of_isClosed_of_disjoint J hJ hS (fun q hq ↦ hq (Set.mem_iUnion.2
        ⟨⟨g q, q, rfl⟩, (hU _ q).2 rfl⟩))
      intro p
      by_contra hp
      push Not at hp
      exact (Set.eq_empty_iff_forall_notMem.mp this) p (by simpa using hp)

    have hdisj : ∀ m m' (p : PrimeSpectrum R), p ∈ (basicOpen (e m) : Set (PrimeSpectrum R)) →
        p ∈ (basicOpen (e m') : Set (PrimeSpectrum R)) → m = m' := by
      intro m m' p hpm hpm'
      by_contra hne
      have hS : IsClosed ((basicOpen (e m) : Set (PrimeSpectrum R)) ∩ basicOpen (e m')) := by
        have hc : ∀ m, IsClopen (basicOpen (e m) : Set (PrimeSpectrum R)) := fun m ↦
          isClopen_basicOpen_of_mul_add (e m) (1 - e m)
            (by rw [mul_sub, mul_one, (he m).eq, sub_self]) (by ring)
        have h1 := (hc m).isClosed
        have h2 := (hc m').isClosed
        exact h1.inter h2
      have := eq_empty_of_isClosed_of_disjoint J hJ hS (fun q ⟨h1, h2⟩ ↦
        hne (Subtype.ext (((hU m q).1 h1).symm.trans ((hU m' q).1 h2))))
      exact (Set.eq_empty_iff_forall_notMem.mp this) p ⟨hpm, hpm'⟩
    let F : PrimeSpectrum R → M := fun p ↦ ((hcov p).choose : Set.range g).1
    have hF : ∀ m p, p ∈ (basicOpen (e m) : Set (PrimeSpectrum R)) → F p = m := fun m p hp ↦
      congrArg Subtype.val (hdisj _ _ p (hcov p).choose_spec hp)
    have hFlc : IsLocallyConstant F := by
      rw [IsLocallyConstant.iff_exists_open]
      intro p
      obtain ⟨m, hm⟩ := hcov p
      exact ⟨basicOpen (e m), (basicOpen (e m)).isOpen, hm, fun p' hp' ↦
        (hF m p' hp').trans (hF m p hm).symm⟩
    refine ⟨⟨F, hFlc⟩, ?_⟩
    ext q
    change F (specQuotMap J q) = g q
    exact hF ⟨g q, q, rfl⟩ _ ((hU _ q).2 rfl)

end WeilConjectures.Etale.HenselPair
end

end
