-- Prove2me | solution 1 for SmallBiasPRF.lemma_25
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T23:17:27.653091+00:00
-- url     : https://prove2.me/submissions/4bb67384-8cef-4a71-bd2a-eb412591d74d

import Mathlib
import Definitions.hex_2e.hex_71.Def_SmallBiasPRF_statePoly

open Module SmallBiasPRF

namespace Aux25

variable {n : ℕ} {B : Finset (Fin n → ZMod 2)} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {K : Type*} [Field K] [CharP K 2]

lemma lpsingle (X : Module.Basis ι (ZMod 2) (Module.Dual (ZMod 2) (VB B)))
    (L : Module.Dual (ZMod 2) (VB B)) (i₀ : ι) :
    linPoly X L ({i₀} : Finset ι) = ZMod.castHom (dvd_refl 2) K (X.repr L i₀) := by
  rw [linPoly, Finset.sum_eq_single i₀]
  · rw [if_pos rfl]
  · intro j _ hj; rw [if_neg]; intro h; exact hj (Finset.singleton_injective h).symm
  · intro h; exact absurd (Finset.mem_univ i₀) h

lemma lpnon (X : Module.Basis ι (ZMod 2) (Module.Dual (ZMod 2) (VB B)))
    (L : Module.Dual (ZMod 2) (VB B)) (A : Finset ι) (hA : ∀ i, A ≠ {i}) :
    linPoly X L A = (0 : K) := by
  rw [linPoly]; apply Finset.sum_eq_zero; intro i _; rw [if_neg (hA i)]

lemma inner_sum (Q : MLPoly ι K) (Kset : Finset ι) (i₀ : ι) (hi₀ : i₀ ∈ Kset) :
    (∑ Bb ∈ Kset.powerset, if ({i₀} : Finset ι) ∪ Bb = Kset then Q Bb else 0)
      = Q (Kset \ {i₀}) + Q Kset := by
  classical
  rw [← Finset.sum_filter]
  have hf : Kset.powerset.filter (fun Bb => ({i₀} : Finset ι) ∪ Bb = Kset)
      = {Kset \ {i₀}, Kset} := by
    ext Bb
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hsub, hun⟩
      by_cases hmem : i₀ ∈ Bb
      · right
        have hbb : ({i₀} : Finset ι) ∪ Bb = Bb := by
          rw [Finset.union_eq_right]; exact Finset.singleton_subset_iff.mpr hmem
        rw [hbb] at hun; exact hun
      · left
        apply Finset.Subset.antisymm
        · intro x hx
          rw [Finset.mem_sdiff, Finset.mem_singleton]
          exact ⟨hsub hx, fun he => hmem (he ▸ hx)⟩
        · intro x hx
          rw [Finset.mem_sdiff, Finset.mem_singleton] at hx
          have hxk := hx.1
          rw [← hun, Finset.mem_union, Finset.mem_singleton] at hxk
          rcases hxk with h | h
          · exact absurd h hx.2
          · exact h
    · rintro (rfl | rfl)
      · refine ⟨Finset.sdiff_subset, ?_⟩
        rw [Finset.union_comm]
        exact Finset.sdiff_union_of_subset (Finset.singleton_subset_iff.mpr hi₀)
      · refine ⟨Finset.Subset.refl _, ?_⟩
        rw [Finset.union_eq_right]; exact Finset.singleton_subset_iff.mpr hi₀
  rw [hf]
  have hne : Kset \ {i₀} ∉ ({Kset} : Finset (Finset ι)) := by
    rw [Finset.mem_singleton]
    intro he
    have hmem2 : i₀ ∈ Kset \ {i₀} := by rw [he]; exact hi₀
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hmem2
    exact hmem2.2 rfl
  rw [Finset.sum_insert hne, Finset.sum_singleton]

/-- The coefficient of `linPoly L · Q` at `Kset`, when `Q Kset = 0`. -/
lemma mul_linPoly_coeff (X : Module.Basis ι (ZMod 2) (Module.Dual (ZMod 2) (VB B)))
    (L : Module.Dual (ZMod 2) (VB B)) (Q : MLPoly ι K) (Kset : Finset ι) (hQK : Q Kset = 0) :
    MLPoly.mul (linPoly X L) Q Kset
      = ∑ i ∈ Kset, (ZMod.castHom (dvd_refl 2) K (X.repr L i)) * Q (Kset \ {i}) := by
  classical
  have key : ∀ A ∈ Kset.powerset,
      (∑ Bb ∈ Kset.powerset, if A ∪ Bb = Kset then linPoly X L A * Q Bb else 0)
      = ∑ i ∈ Kset, (if A = {i} then
          ZMod.castHom (dvd_refl 2) K (X.repr L i) * Q (Kset \ {i}) else 0) := by
    intro A hA
    by_cases hsing : ∃ i, A = {i}
    · obtain ⟨i₀, rfl⟩ := hsing
      have hi₀ : i₀ ∈ Kset := Finset.singleton_subset_iff.mp (Finset.mem_powerset.mp hA)
      rw [show (∑ Bb ∈ Kset.powerset, if ({i₀} : Finset ι) ∪ Bb = Kset
            then linPoly X L {i₀} * Q Bb else 0)
          = linPoly X L {i₀} * ∑ Bb ∈ Kset.powerset,
              if ({i₀} : Finset ι) ∪ Bb = Kset then Q Bb else 0 from by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun Bb _ => ?_); split_ifs <;> ring]
      rw [lpsingle X L i₀, inner_sum Q Kset i₀ hi₀, hQK, add_zero]
      rw [Finset.sum_eq_single i₀]
      · rw [if_pos rfl]
      · intro j _ hj; rw [if_neg]; intro h; exact hj (Finset.singleton_injective h).symm
      · intro h; exact absurd hi₀ h
    · push_neg at hsing
      rw [lpnon X L A hsing]
      rw [show (∑ Bb ∈ Kset.powerset, if A ∪ Bb = Kset then (0 : K) * Q Bb else 0) = 0 from by
        apply Finset.sum_eq_zero; intro Bb _; split_ifs <;> simp]
      symm; apply Finset.sum_eq_zero; intro i _; rw [if_neg (hsing i)]
  rw [MLPoly.mul, Finset.sum_congr rfl key, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [Finset.sum_ite_eq' Kset.powerset {i}
    (fun _ => ZMod.castHom (dvd_refl 2) K (X.repr L i) * Q (Kset \ {i}))]
  rw [if_pos (Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hi))]

lemma deg_lt_coeff_zero (P : MLPoly ι K) (Kset : Finset ι) (h : P.deg < Kset.card) :
    P Kset = 0 := by
  classical
  by_contra hne
  have hmem : Kset ∈ Finset.univ.filter (fun I => P I ≠ 0) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hne
  have hle : Kset.card ≤ P.deg := by rw [MLPoly.deg]; exact Finset.le_sup hmem
  omega

lemma phi_coeff (X : Module.Basis ι (ZMod 2) (Module.Dual (ZMod 2) (VB B))) (ω : K)
    (S : (Fin n → ZMod 2) → ZMod 3) (L : Module.Dual (ZMod 2) (VB B)) (Kset : Finset ι)
    (hcard : Kset.card = (statePoly X ω S).deg + 1) :
    Phi X ω S L Kset
      = ∑ i ∈ Kset, (ZMod.castHom (dvd_refl 2) K (X.repr L i)) * (statePoly X ω S) (Kset \ {i}) := by
  rw [Phi, MLPoly.homPart, if_pos hcard]
  rw [mul_linPoly_coeff X L (statePoly X ω S) Kset (deg_lt_coeff_zero _ Kset (by omega))]

lemma onesOf_inj (X : Module.Basis ι (ZMod 2) (Module.Dual (ZMod 2) (VB B))) :
    Function.Injective (onesOf X) := by
  intro v v' h
  have hzo : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have hXeq : ∀ i, X i v = X i v' := by
    intro i
    have hiff : (X i v = 1) ↔ (X i v' = 1) := by
      constructor
      · intro hv
        have hm : i ∈ onesOf X v := by
          simp only [onesOf, Finset.mem_filter, Finset.mem_univ, true_and]; exact hv
        rw [h] at hm
        simpa only [onesOf, Finset.mem_filter, Finset.mem_univ, true_and] using hm
      · intro hv'
        have hm : i ∈ onesOf X v' := by
          simp only [onesOf, Finset.mem_filter, Finset.mem_univ, true_and]; exact hv'
        rw [← h] at hm
        simpa only [onesOf, Finset.mem_filter, Finset.mem_univ, true_and] using hm
    rcases hzo (X i v) with h0 | h1
    · rcases hzo (X i v') with h0' | h1'
      · rw [h0, h0']
      · rw [h1'] at hiff; exact absurd (hiff.mpr rfl) (by rw [h0]; decide)
    · rcases hzo (X i v') with h0' | h1'
      · rw [h1] at hiff; exact absurd (hiff.mp rfl) (by rw [h0']; decide)
      · rw [h1, h1']
  have hforall : ∀ f : Module.Dual (ZMod 2) (VB B), f (v - v') = 0 := by
    intro f
    rw [← X.sum_repr f, LinearMap.sum_apply]
    apply Finset.sum_eq_zero
    intro j _
    rw [LinearMap.smul_apply, map_sub, hXeq j, sub_self, smul_zero]
  have hv0 : v - v' = 0 := (Module.forall_dual_apply_eq_zero_iff (ZMod 2) (v - v')).mp hforall
  rw [sub_eq_zero] at hv0; exact hv0

end Aux25

open Aux25

theorem solution (n : ℕ) [NeZero n] (B : Finset (Fin n → ZMod 2)) (hB : B.Nonempty)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Module.Basis ι (ZMod 2) (Module.Dual (ZMod 2) (VB B)))
    {K : Type*} [Field K] [CharP K 2]
    (ω : K) (hω : ω ^ 2 + ω + 1 = 0) (S : (Fin n → ZMod 2) → ZMod 3)
    (hgap : 1 ≤ gap X ω S) :
    gap X ω S ≤ Module.finrank (ZMod 2) (Module.Dual (ZMod 2) (VB B) ⧸ Nspace X ω S) ∧
      Module.finrank (ZMod 2) (Nspace X ω S) ≤ (statePoly X ω S).deg := by
  classical
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set d := (statePoly X ω S).deg with hd
  have hω_ne : ω ≠ 0 := by intro h; rw [h] at hω; simp at hω
  -- (1) a top-degree monomial J with nonzero coefficient
  have hQne : ∃ J : Finset ι, (statePoly X ω S) J ≠ 0 := by
    obtain ⟨a₀, ha₀mem, ha₀min⟩ := Finset.exists_min_image B.attach
      (fun a => (onesOf X (toVB B a.2)).card) (Finset.attach_nonempty_iff.mpr hB)
    refine ⟨onesOf X (toVB B a₀.2), ?_⟩
    rw [statePoly, Finset.sum_apply]
    simp only [Pi.smul_apply, delta, smul_eq_mul]
    rw [Finset.sum_eq_single a₀]
    · rw [if_pos (Finset.Subset.refl _), mul_one]
      exact pow_ne_zero _ hω_ne
    · intro a _ hne
      rw [if_neg, mul_zero]
      intro hsubset
      have hcardle : (onesOf X (toVB B a₀.2)).card ≤ (onesOf X (toVB B a.2)).card :=
        ha₀min a (Finset.mem_attach _ _)
      have hcardle2 : (onesOf X (toVB B a.2)).card ≤ (onesOf X (toVB B a₀.2)).card :=
        Finset.card_le_card hsubset
      have heq : onesOf X (toVB B a.2) = onesOf X (toVB B a₀.2) :=
        Finset.eq_of_subset_of_card_le hsubset (by omega)
      have hvv : toVB B a.2 = toVB B a₀.2 := onesOf_inj X heq
      have hval : a.1 = a₀.1 := congrArg (fun w : VB B => (w : Fin n → ZMod 2)) hvv
      exact hne (Subtype.ext hval)
    · intro h; exact absurd (Finset.mem_attach B a₀) h
  obtain ⟨J0, hJ0⟩ := hQne
  have hfne : (Finset.univ.filter (fun I => (statePoly X ω S) I ≠ 0)).Nonempty :=
    ⟨J0, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hJ0⟩
  obtain ⟨J, hJmem, hJsup⟩ := Finset.exists_mem_eq_sup _ hfne Finset.card
  have hQJ : (statePoly X ω S) J ≠ 0 := (Finset.mem_filter.mp hJmem).2
  have hJcard : J.card = d := by rw [hd, MLPoly.deg]; exact hJsup.symm
  -- (2) the restriction map on the N-space is injective
  let p : Nspace X ω S →ₗ[ZMod 2] ({i // i ∈ J} → ZMod 2) :=
    { toFun := fun L j => X.repr L.1 j.1
      map_add' := by intro L L'; funext j; simp [map_add]
      map_smul' := by intro c L; funext j; simp [map_smul] }
  have hpinj : Function.Injective p := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro L hpL
    have hJ0rep : ∀ i ∈ J, X.repr L.1 i = 0 := by
      intro i hi
      have hc := congrFun hpL ⟨i, hi⟩
      simpa [p] using hc
    have hphi : Phi X ω S L.1 = 0 := L.2
    have hall : ∀ i, X.repr L.1 i = 0 := by
      intro i₀
      by_cases hiJ : i₀ ∈ J
      · exact hJ0rep i₀ hiJ
      · have hcard : (J ∪ {i₀}).card = d + 1 := by
          rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr hiJ),
            Finset.card_singleton, hJcard]
        have hz : Phi X ω S L.1 (J ∪ {i₀}) = 0 := by rw [hphi]; rfl
        rw [phi_coeff X ω S L.1 (J ∪ {i₀}) hcard] at hz
        rw [Finset.sum_eq_single i₀] at hz
        · rw [show (J ∪ {i₀}) \ {i₀} = J from by
              ext x
              simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton]
              constructor
              · rintro ⟨h | h, hne⟩
                · exact h
                · exact absurd h hne
              · intro hx; exact ⟨Or.inl hx, fun he => hiJ (he ▸ hx)⟩] at hz
          have hcast0 : (ZMod.castHom (dvd_refl 2) K) (X.repr L.1 i₀) = 0 := by
            rcases mul_eq_zero.mp hz with h | h
            · exact h
            · exact absurd h hQJ
          have hcastinj : Function.Injective (ZMod.castHom (dvd_refl 2) K) := RingHom.injective _
          exact hcastinj (by rw [hcast0, map_zero])
        · intro b hb hbne
          have hbJ : b ∈ J := by
            rcases Finset.mem_union.mp hb with h | h
            · exact h
            · exact absurd (Finset.mem_singleton.mp h) hbne
          rw [hJ0rep b hbJ, map_zero, zero_mul]
        · intro h
          exact absurd (Finset.mem_union.mpr (Or.inr (Finset.mem_singleton_self i₀))) h
    have hrepr0 : X.repr L.1 = 0 := by ext i; exact hall i
    have hL10 : L.1 = 0 := X.repr.injective (by rw [hrepr0, map_zero])
    exact Subtype.ext hL10
  -- (3) finrank N ≤ dim (J → ZMod 2) = |J| = d
  have hfinrankle : Module.finrank (ZMod 2) (Nspace X ω S) ≤ d := by
    have h1 := LinearMap.finrank_le_finrank_of_injective hpinj
    have h2 : Module.finrank (ZMod 2) ({i // i ∈ J} → ZMod 2) = d := by
      rw [Module.finrank_pi, Fintype.card_coe, hJcard]
    omega
  refine ⟨?_, hfinrankle⟩
  -- (4) gap ≤ codim via rank-nullity
  have hrn := Submodule.finrank_quotient_add_finrank (Nspace X ω S)
  have hdualD : Module.finrank (ZMod 2) (Module.Dual (ZMod 2) (VB B))
      = Module.finrank (ZMod 2) (VB B) := Subspace.dual_finrank_eq
  rw [hdualD] at hrn
  rw [gap]
  omega
