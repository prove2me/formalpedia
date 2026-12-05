-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.chart_quasiFiniteAt_of_zeroDim_fibre
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T14:51:58.942521+00:00
-- url     : https://prove2.me/submissions/a1589798-90aa-4289-9d39-4879be89dd03

import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.Spectrum.Prime.Jacobson
import Mathlib.RingTheory.ZariskisMainTheorem

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.chart_quasiFiniteAt_of_zeroDim_fibre`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

open Set IsLocalRing

namespace WeilConjectures.PoincareDuality.TraceFK

private theorem isOpen_singleton_of_zeroDim_localization {C : Type*} [CommRing C]
    [IsNoetherianRing C] [IsJacobsonRing C] (q : PrimeSpectrum C)
    (hclosed : IsClosed ({q} : Set (PrimeSpectrum C)))
    (hzero : Ring.KrullDimLE 0 (Localization.AtPrime q.asIdeal)) :
    IsOpen ({q} : Set (PrimeSpectrum C)) := by
  have e := IsLocalization.AtPrime.primeSpectrumOrderIso (Localization.AtPrime q.asIdeal) q.asIdeal
  have : Subsingleton (Set.Iic q) := e.symm.injective.subsingleton
  have hmin : IsMin q := by
    intro r hr
    have h : (⟨r, hr⟩ : Set.Iic q) = ⟨q, Set.mem_Iic.mpr (le_refl q)⟩ := Subsingleton.elim _ _
    exact (congrArg Subtype.val h).ge
  have hstable : StableUnderGeneralization ({q} : Set (PrimeSpectrum C)) := by
    rwa [PrimeSpectrum.stableUnderGeneralization_singleton, ← PrimeSpectrum.isMin_iff]
  exact ((PrimeSpectrum.isOpen_singleton_tfae_of_isNoetherian_of_isJacobsonRing q).out
    2 0 rfl rfl).mp ⟨hclosed, hstable⟩

/-- A finite type algebra is quasi-finite at a closed point isolated in its fibre -/
theorem _root_.solution {A B : Type*}
    [CommRing A] [CommRing B] [Algebra A B] [Algebra.FiniteType A B]
    (x : PrimeSpectrum B) (hx : IsClosed ({x} : Set (PrimeSpectrum B)))
    (hzero : Ring.KrullDimLE 0 (Localization.AtPrime
      ((PrimeSpectrum.preimageHomeomorphFiber A B (x.comap (algebraMap A B))) ⟨x, rfl⟩).asIdeal)) :
    Algebra.QuasiFiniteAt A x.asIdeal := by
  let p := x.comap (algebraMap A B)
  let e := PrimeSpectrum.preimageHomeomorphFiber A B p
  let q := e ⟨x, rfl⟩
  have hc : IsClosed ({⟨x, rfl⟩} : Set (PrimeSpectrum.comap (algebraMap A B) ⁻¹' {p})) := by
    convert hx.preimage continuous_subtype_val using 1
    ext y
    exact Subtype.val_injective.eq_iff.symm
  have hq : IsClosed ({q} : Set (PrimeSpectrum (p.asIdeal.Fiber B))) := by
    rw [show ({q} : Set (PrimeSpectrum (p.asIdeal.Fiber B))) = e '' {⟨x, rfl⟩} by
      rw [Set.image_singleton], e.isClosed_image]
    exact hc
  apply Algebra.QuasiFiniteAt.of_isOpen_singleton_fiber x
  rw [← e.isOpen_image, Set.image_singleton]
  have : IsNoetherianRing (p.asIdeal.Fiber B) :=
    Algebra.FiniteType.isNoetherianRing p.asIdeal.ResidueField _
  have : IsJacobsonRing (p.asIdeal.Fiber B) :=
    isJacobsonRing_of_finiteType (A := p.asIdeal.ResidueField)
  exact isOpen_singleton_of_zeroDim_localization q hq hzero

end WeilConjectures.PoincareDuality.TraceFK

end
