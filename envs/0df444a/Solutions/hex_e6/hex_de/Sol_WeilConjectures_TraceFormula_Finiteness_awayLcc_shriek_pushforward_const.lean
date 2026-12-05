-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.awayLcc_shriek_pushforward_const
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T03:28:16.569251+00:00
-- url     : https://prove2.me/submissions/d7b2f4e8-b377-4ef4-8d07-aee409b89bba

import Mathlib
import Definitions.hex_0f.hex_e7.Def_WeilConjectures_TraceFormula_FinitenessDevissageMidCoeffHeavy
import Theorems.hex_9c.hex_4a.Thm_WeilConjectures_TraceFormula_Finiteness_awayLcc_of_shortExact
import Theorems.hex_7e.hex_77.Thm_WeilConjectures_TraceFormula_Finiteness_cauchySC_shortExact
import Theorems.hex_c8.hex_42.Thm_WeilConjectures_TraceFormula_Finiteness_exists_away_lcc_shriek_pushforward

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.awayLcc_shriek_pushforward_const`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open scoped ZeroObject

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.ProjLine WeilConjectures.P1Proper.JShriek

set_option backward.isDefEq.respectTransparency.types false

section Coeff

variable (hNF : NormalizationFiniteHyp) (hRS : RadicialSmoothHyp)
  (K : Type) [Field K] [PerfectField K] {A : Type} [CommRing A] [IsDomain A] [Algebra K A]
  [Algebra.FiniteType K A] {D0 : Scheme.{0}} (i0 : D0 ⟶ P1 A) [IsClosedImmersion i0]
  [IsFinite (i0 ≫ P1.π A)] [AlgebraicGeometry.Etale (i0 ≫ P1.π A)] {U' : Scheme.{0}}
  (p : U' ⟶ (openCompl i0).toScheme) [IsFinite p] [AlgebraicGeometry.Etale p]
  [AlgebraicGeometry.IsIntegral U'] (n : ℕ) (hn : IsUnit (n : A))

include hNF hRS K hn in

/-- Generic constancy for all finite coefficient groups -/
theorem _root_.solution :
    ∀ (M : Ab.{1}), Finite (ToType M) → (∀ m : ToType M, n • m = 0) →
      AwayLcc ((midFunctor i0 p).obj M) := by
  have key : ∀ k : ℕ, ∀ (M : Ab.{1}), Finite (ToType M) → Nat.card (ToType M) = k →
      (∀ m : ToType M, n • m = 0) → AwayLcc ((midFunctor i0 p).obj M) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
    intro M hMf hk hM
    by_cases h1 : k = 1
    · subst h1
      have : Subsingleton (ToType M) := (Nat.card_eq_one_iff_unique.1 hk).1
      exact awayLcc_of_isZero ((midFunctor i0 p).map_isZero
        ((AddCommGrpCat.isZero_iff_subsingleton).2 this))
    have hk0 : k ≠ 0 := by rw [← hk]; exact Nat.card_pos.ne'
    obtain ⟨ℓ, hℓ, hdvd⟩ := Nat.exists_prime_and_dvd h1
    have : Fact ℓ.Prime := ⟨hℓ⟩
    have : NeZero ℓ := ⟨hℓ.ne_zero⟩
    obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' (G := ToType M) ℓ (hk ▸ hdvd)
    have hS := cauchySC_shortExact M ℓ x hx

    have hℓn : ℓ ∣ n := hx ▸ addOrderOf_dvd_of_nsmul_eq_zero (hM x)
    have hℓA : IsUnit (ℓ : A) := isUnit_of_dvd_unit (Nat.cast_dvd_cast hℓn) hn

    have h₁ : AwayLcc ((midFunctor i0 p).obj (TorsionColim.zmodAb.{0} ℓ)) :=
      exists_away_lcc_shriek_pushforward hNF hRS K A i0 p ℓ hℓA

    have hx' : ℓ • x = 0 := by rw [← hx]; exact addOrderOf_nsmul_eq_zero x
    let f := zmodToAb M ℓ x hx'
    let Q := (cauchySC M ℓ x hx').X₃
    have hinj : Function.Injective f.hom :=
      (AddCommGrpCat.mono_iff_injective _).1 hS.mono_f
    have hQf : Finite (ToType Q) := Quotient.finite _
    have hcard : Nat.card (ToType M) = Nat.card (ToType Q) * Nat.card f.hom.range :=
      AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup _
    have hR : Nat.card f.hom.range = ℓ := by
      rw [Nat.card_congr (Equiv.subtypeEquivRight fun y ↦ AddMonoidHom.mem_range (f := f.hom))]
      change Nat.card (Set.range f.hom) = ℓ
      rw [Nat.card_range_of_injective hinj]
      change Nat.card (ULift (ZMod ℓ)) = ℓ
      rw [Nat.card_ulift, Nat.card_zmod]
    have hQ : Nat.card (ToType Q) < k := by
      rw [← hk, hcard, hR]
      have h2 := hℓ.two_le
      have hpos : 0 < Nat.card (ToType Q) := Nat.card_pos
      nlinarith
    have hQn : ∀ m : ToType Q, n • m = 0 := by
      intro m
      obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective f.hom.range m
      change n • (QuotientAddGroup.mk' f.hom.range y : ToType M ⧸ f.hom.range) = 0
      rw [← (QuotientAddGroup.mk' f.hom.range).map_nsmul, hM y, map_zero]
    exact awayLcc_of_shortExact (shortExact_midFunctor i0 p hS) h₁
      (ih _ hQ Q hQf rfl hQn)
  exact fun M hM hn' ↦ key _ M hM rfl hn'

end Coeff

end WeilConjectures.TraceFormula.Finiteness
end

end
