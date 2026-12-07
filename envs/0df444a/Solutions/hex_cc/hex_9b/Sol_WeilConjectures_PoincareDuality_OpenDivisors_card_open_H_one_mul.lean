-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.OpenDivisors.card_open_H_one_mul
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T17:59:24.156433+00:00
-- url     : https://prove2.me/submissions/ee112e86-dc7e-45dc-bbd3-0401d5e51879

import Mathlib
import Definitions.hex_a7.hex_79.Def_WeilConjectures_PoincareDuality_CurveDualityBoundaryOrders
import Definitions.hex_c6.hex_41.Def_WeilConjectures_PoincareDuality_CurveDualityOpenDivisorsHeavy
import Theorems.hex_cf.hex_c4.Thm_WeilConjectures_PoincareDuality_OpenDivisors_boundaryPoint
import Theorems.hex_29.hex_e0.Thm_WeilConjectures_PoincareDuality_OpenDivisors_curve_kummer_one
import Theorems.hex_5a.hex_ce.Thm_WeilConjectures_PoincareDuality_OpenDivisors_ordersMod_range

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.OpenDivisors.card_open_H_one_mul`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.CurveTrace

namespace WeilConjectures.PoincareDuality

set_option backward.isDefEq.respectTransparency.types false

theorem card_of_exact_surjective {A B C : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (f : A →+ B) (g : B →+ C) (h : f.range = g.ker) (hg : Function.Surjective g) :
    Nat.card B = Nat.card C * Nat.card f.range := by
  rw [h]
  exact (AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup g.ker).trans
    (congrArg (· * Nat.card g.ker)
      (Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective g hg).toEquiv))

variable {K : Type} [Field K] [IsAlgClosed K] {X Z : Scheme.{0}} [IsIntegral X]
  (c : X ⟶ Spec (.of K)) [IsProper c] [SmoothOfRelativeDimension 1 c]
  (i : Z ⟶ X) [IsClosedImmersion i] [IsFinite (i ≫ c)] [Nonempty Z]

end WeilConjectures.PoincareDuality
end

end

section

open private WeilConjectures.PoincareDuality.OpenDivisors.fieldUnitsMod WeilConjectures.PoincareDuality.OpenDivisors.pointSplit WeilConjectures.PoincareDuality.OpenDivisors.splitDiv from Definitions.hex_a7.hex_79.Def_WeilConjectures_PoincareDuality_CurveDualityBoundaryOrders

noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.CurveTrace
open WeilConjectures.PoincareDuality.KummerRows

namespace WeilConjectures.PoincareDuality.OpenDivisors
open private fieldUnitsMod pointSplit splitDiv from Definitions.hex_a7.hex_79.Def_WeilConjectures_PoincareDuality_CurveDualityBoundaryOrders

set_option backward.isDefEq.respectTransparency.types false

private theorem card_kernels_split {A A' D C L : Type*}
    [AddCommGroup A] [AddCommGroup A'] [AddCommGroup D] [AddCommGroup C] [AddCommGroup L]
    (F : A ≃+ A') (O : A →+ D × C) (P : A' →+ D)
    (s : C →+ L) (d : D →+ L)
    (hfirst : ∀ x, (O x).1 = P (F x))
    (hsum : ∀ x, d (O x).1 + s (O x).2 = 0)
    (hlift : ∀ b : s.ker, ∃ x, O x = (0, b.val)) :
    Nat.card P.ker = Nat.card s.ker * Nat.card O.ker := by
  let toBoundary : P.ker →+ s.ker :=
    ((AddMonoidHom.snd _ _).comp (O.comp (F.symm.toAddMonoidHom.comp P.ker.subtype))).codRestrict
      _ fun x => by
        change s (O (F.symm x.val)).2 = 0
        have h := hsum (F.symm x.val)
        have hx : P x.val = 0 := x.property
        rw [hfirst, F.apply_symm_apply, hx, map_zero, zero_add] at h
        exact h
  have hsurj : Function.Surjective toBoundary := by
    intro b
    obtain ⟨x, hx⟩ := hlift b
    refine ⟨⟨F x, ?_⟩, Subtype.ext ?_⟩
    · change P (F x) = 0
      rw [← hfirst]
      exact congrArg Prod.fst hx
    · change (O (F.symm (F x))).2 = b.val
      rw [F.symm_apply_apply, hx]
  let fromProper : O.ker →+ P.ker :=
    (F.toAddMonoidHom.comp O.ker.subtype).codRestrict _ fun x => by
      have hx : O x.val = 0 := x.property
      change P (F x.val) = 0
      rw [← hfirst, hx] <;> rfl
  have he : fromProper.range = toBoundary.ker := by
    ext x
    change x ∈ fromProper.range ↔ toBoundary x = 0
    constructor
    · rintro ⟨y, rfl⟩
      apply Subtype.ext
      change (O (F.symm (F y.val))).2 = 0
      have hy : O y.val = 0 := y.property
      rw [F.symm_apply_apply, hy] <;> rfl
    · intro hx
      have hx₂ : (O (F.symm x.val)).2 = 0 := congrArg Subtype.val hx
      have hx₁ : (O (F.symm x.val)).1 = 0 := by
        have hx' : P x.val = 0 := x.property
        rw [hfirst, F.apply_symm_apply, hx']
      refine ⟨⟨F.symm x.val, ?_⟩, Subtype.ext (F.apply_symm_apply x.val)⟩
      exact Prod.ext hx₁ hx₂
  let e := AddEquiv.ofBijective fromProper.rangeRestrict
    ⟨fun x y h => Subtype.ext (F.injective (congrArg (fun t : fromProper.range => t.val.val) h)),
      fromProper.rangeRestrict_surjective⟩
  exact (card_of_exact_surjective fromProper toBoundary he hsurj).trans
    (congrArg (Nat.card s.ker * ·) (Nat.card_congr e.toEquiv).symm)

variable {K : Type} [Field K] [IsAlgClosed K] {X Z : Scheme.{0}} [IsIntegral X]
  (c : X ⟶ Spec (.of K)) [IsProper c] [SmoothOfRelativeDimension 1 c]
  (i : Z ⟶ X) [IsClosedImmersion i] [IsFinite (i ≫ c)]
  [Nonempty (openCompl i).toScheme] [Nonempty Z]

local notation "B" => BoundaryPoints (i ≫ c)

private theorem pointSplit_inl (x : Points ((jCompl i) ≫ c)) :
    pointSplit c i (.inl x) = point c (jCompl i) x := Subtype.ext rfl

private theorem splitDiv_apply_fst {A : Type*} [AddCommMonoid A]
    (D : Points c →₀ A) (x : Points ((jCompl i) ≫ c)) :
    (splitDiv c i A D).1 x = D (point c (jCompl i) x) := by
  change Finsupp.domCongr (pointSplit c i).symm D (.inl x) = _
  rw [Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply, Equiv.symm_symm, pointSplit_inl]

private theorem sum_splitDiv {A : Type*} [AddCommMonoid A] (D : Points c →₀ A) :
    sumCoeffs _ A D =
      sumCoeffs _ A (splitDiv c i A D).1 + sumCoeffs _ A (splitDiv c i A D).2 := by
  classical
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add D E hD hE => simp only [map_add, Prod.fst_add, Prod.snd_add, hD, hE]; ac_rfl
  | single p a =>
    obtain ⟨x | z, rfl⟩ := (pointSplit c i).surjective p
    · have h : splitDiv c i A (Finsupp.single (pointSplit c i (.inl x)) a) =
          (Finsupp.single x a, 0) := by
        apply Prod.ext
        · ext u
          simp [splitDiv, Finsupp.domCongr_apply, Finsupp.equivMapDomain_single, Finsupp.fst_sumFinsuppEquivProdFinsupp]
        · ext b
          simp [splitDiv, Finsupp.domCongr_apply, Finsupp.equivMapDomain_single, Finsupp.snd_sumFinsuppEquivProdFinsupp,
            Finsupp.single_eq_of_ne]
      rw [h]
      simp
    · have h : splitDiv c i A (Finsupp.single (pointSplit c i (.inr z)) a) =
          (0, Finsupp.single z a) := by
        apply Prod.ext
        · ext u
          simp [splitDiv, Finsupp.domCongr_apply, Finsupp.equivMapDomain_single, Finsupp.fst_sumFinsuppEquivProdFinsupp,
            Finsupp.single_eq_of_ne]
        · ext b
          simp [splitDiv, Finsupp.domCongr_apply, Finsupp.equivMapDomain_single, Finsupp.snd_sumFinsuppEquivProdFinsupp]
      rw [h]
      simp

variable [CompactSpace X] [IsIntegral (openCompl i).toScheme] [CompactSpace (openCompl i).toScheme]
  [SmoothOfRelativeDimension 1 ((jCompl i) ≫ c)]

private theorem first_split_orders (n : ℕ) (u : Mod (Additive X.functionFieldˣ) n) :
    (splitDiv c i (ZMod n) (ordersMod c n u)).1 =
      ordersMod ((jCompl i) ≫ c) n (fieldUnitsMod i n u) := by
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective u
  ext x
  rw [splitDiv_apply_fst]
  change (unitDiv c u.toMul (point c (jCompl i) x) : ZMod n) =
    (unitDiv ((jCompl i) ≫ c) (Units.map (fieldIso (jCompl i)).toMonoidHom u.toMul) x : ZMod n)
  exact congrArg (fun a : ℤ => (a : ZMod n))
    (DFunLike.congr_fun (restrict_unitDiv c (jCompl i) u.toMul) x)

private theorem boundary_nonempty : Nonempty B := by
  obtain ⟨x, hx⟩ := boundaryPoint c i
  obtain ⟨u | z, h⟩ := (pointSplit c i).surjective x
  · exact False.elim (hx u ((pointSplit_inl c i u).symm.trans h))
  · exact ⟨z⟩

include c in
/-- Order of the first cohomology group of an open curve -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : K) ≠ 0) (ν : ℕ) :
    Nat.card (Hfin ℓ (openCompl i).toScheme ν 1) * (ℓ ^ (ν + 1)) =
      Nat.card (Hfin ℓ X ν 1) * (ℓ ^ (ν + 1)) ^ Nat.card B := by
  classical
  let n := ℓ ^ (ν + 1)
  haveI : NeZero n := ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩
  have hn : (n : K) ≠ 0 := by dsimp [n]; rw [Nat.cast_pow]; exact pow_ne_zero _ hℓ
  let s := sumCoeffs B (ZMod n)
  let O := ordersMod c n
  let P := ordersMod ((jCompl i) ≫ c) n
  let E := splitDiv c i (ZMod n)
  let F := fieldUnitsMod i n
  have hO : O.range = (sumCoeffs (Points c) (ZMod n)).ker := ordersMod_range c n hn
  have hsum (x : Mod (Additive X.functionFieldˣ) n) :
      sumCoeffs _ _ (E (O x)).1 + s (E (O x)).2 = 0 := by
    rw [← sum_splitDiv c i]
    exact (AddMonoidHom.mem_ker).mp (hO ▸ (show O x ∈ O.range from ⟨x, rfl⟩))
  have hlift (b : s.ker) : ∃ x, E (O x) = (0, b.val) := by
    have hb : E.symm (0, b.val) ∈ O.range := by
      rw [hO, AddMonoidHom.mem_ker, sum_splitDiv c i, E.apply_symm_apply, map_zero, zero_add]
      exact b.property
    obtain ⟨x, hx⟩ := hb
    exact ⟨x, by rw [hx, E.apply_symm_apply]⟩
  have hcard := card_kernels_split F (E.toAddMonoidHom.comp O) P s
    (sumCoeffs (Points ((jCompl i) ≫ c)) (ZMod n)) (first_split_orders c i n) hsum hlift
  have hproper : Nat.card (E.toAddMonoidHom.comp O).ker = Nat.card (Hfin ℓ X ν 1) := by
    obtain ⟨e⟩ := curve_kummer_one c ℓ hℓ ν
    have hk : (E.toAddMonoidHom.comp O).ker = (mapMod n (unitDivHom c)).ker := by
      ext x
      let e' := (residuesEquiv (Points c) n).trans E
      change e' (mapMod n (unitDivHom c) x) = 0 ↔ mapMod n (unitDivHom c) x = 0
      rw [← map_zero e', e'.injective.eq_iff]
    rw [hk, ← Nat.card_congr e.toEquiv]
  have hopen : Nat.card P.ker = Nat.card (Hfin ℓ (openCompl i).toScheme ν 1) := by
    obtain ⟨e⟩ := curve_kummer_one ((jCompl i) ≫ c) ℓ hℓ ν
    have hk : P.ker = (mapMod n (unitDivHom ((jCompl i) ≫ c))).ker := by
      ext x
      let e' := residuesEquiv (Points ((jCompl i) ≫ c)) n
      change e' (mapMod n (unitDivHom ((jCompl i) ≫ c)) x) = 0 ↔ mapMod n (unitDivHom ((jCompl i) ≫ c)) x = 0
      rw [← map_zero e', e'.injective.eq_iff]
    rw [hk, ← Nat.card_congr e.toEquiv]
  rw [hopen, hproper] at hcard
  haveI : Finite B := fibPt_finite
  haveI : Nonempty B := boundary_nonempty c i
  have hs : Function.Surjective s :=
    fun a => ⟨Finsupp.single (Classical.arbitrary B) a, sumCoeffs_single _ _ _ _⟩
  have hsCard := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup s.ker
  rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective s hs).toEquiv,
    Nat.card_zmod, Nat.card_congr Finsupp.equivFunOnFinite, Nat.card_fun, Nat.card_zmod] at hsCard
  change _ * n = _
  rw [hcard, mul_comm (Nat.card s.ker), mul_assoc, mul_comm (Nat.card s.ker), ← hsCard] <;> rfl

end WeilConjectures.PoincareDuality.OpenDivisors
end

end
