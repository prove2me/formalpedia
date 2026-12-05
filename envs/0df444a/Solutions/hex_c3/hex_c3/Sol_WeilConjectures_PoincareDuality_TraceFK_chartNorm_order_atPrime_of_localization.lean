-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.chartNorm_order_atPrime_of_localization
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:49:28.033376+00:00
-- url     : https://prove2.me/submissions/ebad81f8-cb6d-4283-bc7a-1f64b1a5ce1b

import Mathlib.Data.ENat.BigOperators
import Mathlib.LinearAlgebra.FreeModule.Norm
import Mathlib.NumberTheory.RamificationInertia.Valuation
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.LocalRing.Length
import Mathlib.RingTheory.Localization.AtPrime.Extension
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.Localization.NormTrace
import Mathlib.RingTheory.OrderOfVanishing.Basic
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Theorems.hex_32.hex_d3.Thm_WeilConjectures_PoincareDuality_TraceFK_chartFiniteExtensionOrder_localization
import Theorems.hex_9c.hex_86.Thm_WeilConjectures_PoincareDuality_TraceFK_chartHeightOneMap_inertiaDeg
import Theorems.hex_e8.hex_93.Thm_WeilConjectures_PoincareDuality_TraceFK_finiteExtension_norm_order_eq_sum_residueFinrank_mul_order

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.chartNorm_order_atPrime_of_localization`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open Ideal IsDedekindDomain IsLocalRing
open scoped nonZeroDivisors

namespace WeilConjectures.PoincareDuality.TraceFK

variable {A B K L R T : Type*} [CommRing A] [IsDedekindDomain A]
  [CommRing B] [IsDedekindDomain B] [Algebra A B] [Module.Finite A B]
  [Field K] [Field L] [Algebra K L] [Algebra A K] [IsFractionRing A K]
  [Algebra B L] [IsFractionRing B L]
  (p : HeightOneSpectrum A)
  [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Algebra A R]
  [IsLocalization.AtPrime R p.asIdeal] [Algebra R K] [IsFractionRing R K]
  [IsScalarTower A R K]
  [CommRing T] [IsDedekindDomain T] [Algebra B T]
  [IsLocalization (Algebra.algebraMapSubmonoid B p.asIdeal.primeCompl) T]
  [Algebra A T] [Algebra R T] [IsScalarTower A B T] [IsScalarTower A R T]
  [Module.Finite R T] [Module.Free R T] [Module.IsTorsionFree R T]
  [Algebra T L] [IsFractionRing T L] [IsScalarTower B T L]
  [Algebra R L] [IsScalarTower R K L] [IsScalarTower R T L]
  [IsLocalization (Algebra.algebraMapSubmonoid T R⁰) L]

include R T in

/-- Orders of norms after localization -/
theorem _root_.solution
    (hM : Algebra.algebraMapSubmonoid B p.asIdeal.primeCompl ≤ B⁰) (x : Lˣ) :
    finiteExtensionOrder p (Units.map (Algebra.norm K (S := L)) x) =
      ∑ᶠ q : {q : HeightOneSpectrum B // q.asIdeal.LiesOver p.asIdeal},
        (q.1.asIdeal.inertiaDeg A : ℤ) * finiteExtensionOrder q.1 x := by
  let y := Units.map (Algebra.norm K (S := L)) x
  let pR : HeightOneSpectrum R :=
    ⟨maximalIdeal R, (maximalIdeal.isMaximal R).isPrime,
      IsDiscreteValuationRing.not_a_field R⟩
  have hp : Disjoint (p.asIdeal.primeCompl : Set A) ↑p.asIdeal := disjoint_compl_left
  have hpR : chartHeightOneMap (T := R) p.asIdeal.primeCompl
      p.asIdeal.primeCompl_le_nonZeroDivisors p hp = pR :=
    HeightOneSpectrum.ext (IsLocalization.AtPrime.map_eq_maximalIdeal p.asIdeal R)
  have hbase := chartFiniteExtensionOrder_localization (T := R) p.asIdeal.primeCompl
    p.asIdeal.primeCompl_le_nonZeroDivisors p hp y
  rw [hpR] at hbase
  let e := chartHeightOnePrimesOverEquiv (T := T) p hM
  have hs : (∑ᶠ q : {q : HeightOneSpectrum B // q.asIdeal.LiesOver p.asIdeal},
      (q.1.asIdeal.inertiaDeg A : ℤ) * finiteExtensionOrder q.1 x) =
      ∑ᶠ Q : HeightOneSpectrum T, (Q.asIdeal.inertiaDeg R : ℤ) * finiteExtensionOrder Q x := by
    refine finsum_eq_of_bijective e.symm e.symm.bijective ?_
    intro q
    let hq := (chartPrimeCompl_disjoint_iff p q.1).mpr q.2
    change _ = ((chartHeightOneMap (T := T)
        (Algebra.algebraMapSubmonoid B p.asIdeal.primeCompl) hM q.1 hq).asIdeal.inertiaDeg R : ℤ) *
      finiteExtensionOrder (chartHeightOneMap (T := T)
        (Algebra.algebraMapSubmonoid B p.asIdeal.primeCompl) hM q.1 hq) x
    rw [chartHeightOneMap_inertiaDeg (Aₚ := R) p hM q.1 q.2,
      chartFiniteExtensionOrder_localization]
  have hnorm : finiteExtensionOrder pR y =
      ∑ᶠ Q : HeightOneSpectrum T, (Q.asIdeal.inertiaDeg R : ℤ) * finiteExtensionOrder Q x :=
    finiteExtension_norm_order_eq_sum_residueFinrank_mul_order (A := R) (B := T) (K := K) x
  exact hbase.symm.trans (hnorm.trans hs.symm)

end WeilConjectures.PoincareDuality.TraceFK
end

end
