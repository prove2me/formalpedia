-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.finiteExtension_norm_order_eq_sum_residueFinrank_mul_order
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T19:34:13.131073+00:00
-- url     : https://prove2.me/submissions/db8c39c1-8848-4b84-b45c-49552c8f8117

import Mathlib.Data.ENat.BigOperators
import Mathlib.LinearAlgebra.FreeModule.Norm
import Mathlib.NumberTheory.RamificationInertia.Valuation
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.LocalRing.Length
import Mathlib.RingTheory.Localization.NormTrace
import Mathlib.RingTheory.OrderOfVanishing.Basic
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Definitions.hex_7c.hex_5d.Def_WeilConjectures_PoincareDuality_TraceFKChartNormRationalOrder
import Definitions.hex_da.hex_c9.Def_WeilConjectures_PoincareDuality_TraceFKChartNormRationalOrderHeavy2
import Theorems.hex_2b.hex_81.Thm_WeilConjectures_PoincareDuality_TraceFK_chartNorm_length_quotient
import Theorems.hex_3a.hex_94.Thm_WeilConjectures_PoincareDuality_TraceFK_finiteExtensionOrder_mul
import Theorems.hex_5b.hex_cc.Thm_WeilConjectures_PoincareDuality_TraceFK_length_quotient_span_eq_sum_multiplicity_mul_inertiaDeg

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.finiteExtension_norm_order_eq_sum_residueFinrank_mul_order`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

open private WeilConjectures.PoincareDuality.TraceFK.heightOneEquivPrimesOverDVR from Definitions.hex_7c.hex_5d.Def_WeilConjectures_PoincareDuality_TraceFKChartNormRationalOrder

noncomputable section

open scoped WithZero

namespace WeilConjectures.PoincareDuality.TraceFK
open private heightOneEquivPrimesOverDVR from Definitions.hex_7c.hex_5d.Def_WeilConjectures_PoincareDuality_TraceFKChartNormRationalOrder

open Ideal IsDedekindDomain IsLocalRing Module

/-- Order of a norm over a discrete valuation ring -/
theorem _root_.solution
    {A B K L : Type*}
    [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CommRing B] [IsDedekindDomain B] [Algebra A B]
    [Module.IsTorsionFree A B] [Module.Free A B] [Module.Finite A B]
    [Field K] [Algebra A K] [IsFractionRing A K]
    [Field L] [Algebra B L] [IsFractionRing B L]
    [Algebra K L] [Algebra A L] [IsScalarTower A K L] [IsScalarTower A B L]
    [IsLocalization (Algebra.algebraMapSubmonoid B (nonZeroDivisors A)) L]
    (x : Lˣ) :
    let p : HeightOneSpectrum A :=
      ⟨maximalIdeal A, (IsLocalRing.maximalIdeal.isMaximal A).isPrime,
        IsDiscreteValuationRing.not_a_field A⟩
    finiteExtensionOrder p (Units.map (Algebra.norm K (S := L)) x) =
      ∑ᶠ q : HeightOneSpectrum B, (q.asIdeal.inertiaDeg A : ℤ) *
        finiteExtensionOrder q x := by
  classical
  let p : HeightOneSpectrum A :=
    ⟨maximalIdeal A, (IsLocalRing.maximalIdeal.isMaximal A).isPrime,
      IsDiscreteValuationRing.not_a_field A⟩
  let : Fintype (HeightOneSpectrum B) :=
    Fintype.ofEquiv ((maximalIdeal A).primesOver B)
      (heightOneEquivPrimesOverDVR A B).symm
  dsimp only
  rw [finsum_eq_sum_of_fintype]
  obtain ⟨⟨b, _, a, ha, rfl⟩, hxb⟩ :=
    IsLocalization.surj (Algebra.algebraMapSubmonoid B (nonZeroDivisors A)) (x : L)
  have ha0 : a ≠ 0 := nonZeroDivisors.coe_ne_zero ⟨a, ha⟩
  have hdenB : algebraMap A B a ≠ 0 := by
    simpa using (FaithfulSMul.algebraMap_injective A B).ne ha0
  have hdenL : algebraMap B L (algebraMap A B a) ≠ 0 := by
    simpa using (FaithfulSMul.algebraMap_injective B L).ne hdenB
  have hbL : algebraMap B L b ≠ 0 := by
    rw [← hxb]
    exact mul_ne_zero x.ne_zero hdenL
  have hb : b ≠ 0 := by
    exact (FaithfulSMul.algebraMap_injective B L).ne_iff.mp (by simpa using hbL)
  let ub : Lˣ := Units.mk0 (algebraMap B L b) hbL
  let ud : Lˣ := Units.mk0 (algebraMap B L (algebraMap A B a)) hdenL
  have hmul : x * ud = ub := by
    apply Units.ext
    exact hxb
  have hxrepr : x = ub * ud⁻¹ := by
    rw [← hmul]
    group
  have hbFormula :=
    finiteExtension_integralFieldNorm_order_eq_sum_residueFinrank_mul_order
      (A := A) (B := B) (K := K) (L := L) b hb
  have hdFormula :=
    finiteExtension_integralFieldNorm_order_eq_sum_residueFinrank_mul_order
      (A := A) (B := B) (K := K) (L := L) (algebraMap A B a) hdenB
  dsimp only at hbFormula hdFormula
  rw [finsum_eq_sum_of_fintype] at hbFormula hdFormula
  calc
    finiteExtensionOrder p (Units.map (Algebra.norm K (S := L)) x) =
        finiteExtensionOrder p (Units.map (Algebra.norm K (S := L)) ub) -
          finiteExtensionOrder p (Units.map (Algebra.norm K (S := L)) ud) := by
      rw [hxrepr, map_mul, map_inv, finiteExtensionOrder_mul,
        finiteExtensionOrder_inv]
      ring
    _ = (∑ q : HeightOneSpectrum B,
          (q.asIdeal.inertiaDeg A : ℤ) * finiteExtensionOrder q ub) -
        ∑ q : HeightOneSpectrum B,
          (q.asIdeal.inertiaDeg A : ℤ) * finiteExtensionOrder q ud := by
      exact congrArg₂ (fun m n : ℤ ↦ m - n) hbFormula hdFormula
    _ = ∑ q : HeightOneSpectrum B, (q.asIdeal.inertiaDeg A : ℤ) *
          (finiteExtensionOrder q ub - finiteExtensionOrder q ud) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro q _
      ring
    _ = ∑ q : HeightOneSpectrum B,
        (q.asIdeal.inertiaDeg A : ℤ) * finiteExtensionOrder q x := by
      apply Finset.sum_congr rfl
      intro q _
      rw [hxrepr, finiteExtensionOrder_mul, finiteExtensionOrder_inv]
      ring

end WeilConjectures.PoincareDuality.TraceFK
end

end
