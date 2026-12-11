-- Prove2me | solution 1 for JezernikReineke2026.card_subspaces
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T03:52:38.212423+00:00
-- url     : https://prove2.me/submissions/0101deb3-b99e-4ac3-bd19-1f287f8e432f

import Definitions.hex_9c.hex_c8.Def_JezernikReineke2026_Defs
import Mathlib

namespace JRAux

open Module

/-- Counting linearly independent `d`-tuples of `F^n` according to the subspace they span:
each `d`-dimensional subspace is spanned by exactly `∏_{i<d} (q^d - q^i)` such tuples. -/
theorem card_li_eq {F : Type*} [Field F] [Fintype F] (n d : ℕ) :
    Nat.card {s : Fin d → (Fin n → F) // LinearIndependent F s} =
      Nat.card {U : Submodule F (Fin n → F) // finrank F U = d} *
        ∏ i : Fin d, (Fintype.card F ^ d - Fintype.card F ^ i.val) := by
  classical
  let S := {U : Submodule F (Fin n → F) // finrank F U = d}
  let g : (Σ U : S, {s : Fin d → U.1 // LinearIndependent F s}) →
      {s : Fin d → (Fin n → F) // LinearIndependent F s} :=
    fun p => ⟨fun i => ((p.2.1 i : p.1.1) : Fin n → F),
      p.2.2.map' p.1.1.subtype (Submodule.ker_subtype _)⟩
  have hspan : ∀ p : (Σ U : S, {s : Fin d → U.1 // LinearIndependent F s}),
      Submodule.span F (Set.range (g p).1) = p.1.1 := by
    rintro ⟨⟨U, hU⟩, ⟨s, hs⟩⟩
    have htop : Submodule.span F (Set.range s) = ⊤ :=
      hs.span_eq_top_of_card_eq_finrank' (by simp [hU])
    have hr : (Set.range (fun i => ((s i : U) : Fin n → F))) = U.subtype '' Set.range s := by
      rw [← Set.range_comp]; rfl
    show Submodule.span F (Set.range (fun i => ((s i : U) : Fin n → F))) = U
    rw [hr, Submodule.span_image, htop, Submodule.map_top, Submodule.range_subtype]
  have hg : Function.Bijective g := by
    constructor
    · intro p p' h
      have h1 : p.1.1 = p'.1.1 := by rw [← hspan p, ← hspan p', h]
      obtain ⟨⟨U, hU⟩, ⟨s, hs⟩⟩ := p
      obtain ⟨⟨U', hU'⟩, ⟨s', hs'⟩⟩ := p'
      simp only at h1
      subst h1
      have h2 : s = s' := by
        funext i
        apply Subtype.ext
        have := congrArg (fun t => t.1 i) h
        exact this
      subst h2
      rfl
    · rintro ⟨s, hs⟩
      refine ⟨⟨⟨Submodule.span F (Set.range s), ?_⟩,
        ⟨fun i => ⟨s i, Submodule.subset_span (Set.mem_range_self i)⟩, ?_⟩⟩, rfl⟩
      · rw [finrank_span_eq_card hs]; simp
      · exact LinearIndependent.of_comp (Submodule.span F (Set.range s)).subtype hs
  rw [← Nat.card_congr (Equiv.ofBijective g hg)]
  haveI : Fintype S := Fintype.ofFinite S
  rw [Nat.card_sigma]
  have hfib : ∀ U : S, Nat.card {s : Fin d → U.1 // LinearIndependent F s} =
      ∏ i : Fin d, (Fintype.card F ^ d - Fintype.card F ^ i.val) := by
    intro U
    have h := card_linearIndependent (K := F) (V := U.1) (k := d) (by rw [U.2])
    rw [h, U.2]
  simp only [hfib]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]

theorem cast_prod (q m d : ℕ) (hq : 0 < q) (hm : d ≤ m) :
    ((∏ i : Fin d, (q ^ m - q ^ i.val) : ℕ) : ℝ) =
      ∏ i ∈ Finset.range d, ((q : ℝ) ^ m - (q : ℝ) ^ i) := by
  rw [Fin.prod_univ_eq_prod_range (fun i => q ^ m - q ^ i) d, Nat.cast_prod]
  apply Finset.prod_congr rfl
  intro i hi
  have hle : q ^ i ≤ q ^ m :=
    Nat.pow_le_pow_right hq (le_trans (le_of_lt (Finset.mem_range.1 hi)) hm)
  rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_pow]

theorem real_calc (q : ℝ) (hq : 1 < q) (n d : ℕ) (hd : d ≤ n) (N : ℝ)
    (h : N * ∏ i ∈ Finset.range d, (q ^ d - q ^ i) = ∏ i ∈ Finset.range d, (q ^ n - q ^ i)) :
    N = ∏ i ∈ Finset.range d, (q ^ (n - i) - 1) / (q ^ (i + 1) - 1) := by
  have hq0 : 0 < q := by linarith
  have e1 : ∀ m : ℕ, d ≤ m → ∏ i ∈ Finset.range d, (q ^ m - q ^ i) =
      (∏ i ∈ Finset.range d, q ^ i) * ∏ i ∈ Finset.range d, (q ^ (m - i) - 1) := by
    intro m hm
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    have hi' : i ≤ m := le_trans (le_of_lt (Finset.mem_range.1 hi)) hm
    have hpow : q ^ m = q ^ i * q ^ (m - i) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow]; ring
  have e2 : ∏ i ∈ Finset.range d, (q ^ (d - i) - 1) =
      ∏ i ∈ Finset.range d, (q ^ (i + 1) - 1) := by
    rw [← Finset.prod_range_reflect (fun j => q ^ (j + 1) - 1) d]
    apply Finset.prod_congr rfl
    intro i hi
    have hidx : d - 1 - i + 1 = d - i := by
      have := Finset.mem_range.1 hi; omega
    rw [hidx]
  rw [e1 d le_rfl, e1 n hd, e2] at h
  have hP : (∏ i ∈ Finset.range d, q ^ i) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 (fun i _ => pow_ne_zero _ hq0.ne')
  have hD : (∏ i ∈ Finset.range d, (q ^ (i + 1) - 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 (fun i _ => by
      have h1 : 1 < q ^ (i + 1) := one_lt_pow₀ hq (by omega)
      linarith)
  rw [Finset.prod_div_distrib, eq_div_iff hD]
  have hc : (∏ i ∈ Finset.range d, q ^ i) * (N * ∏ i ∈ Finset.range d, (q ^ (i + 1) - 1)) =
      (∏ i ∈ Finset.range d, q ^ i) * ∏ i ∈ Finset.range d, (q ^ (n - i) - 1) := by
    linarith
  exact mul_left_cancel₀ hP hc

end JRAux

open JezernikReineke2026
open Module Filter Topology

theorem solution (F : Type*) [Field F] [Fintype F] [DecidableEq F] (n d : ℕ) (hd : d ≤ n) :
    (Nat.card {U : Submodule F (Fin n → F) // finrank F U = d} : ℝ) =
      qBinom (Fintype.card F) n d := by
  unfold qBinom
  have hq1 : 1 < Fintype.card F := Fintype.one_lt_card
  have hq : (1 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast hq1
  apply JRAux.real_calc _ hq n d hd
  have h1 := JRAux.card_li_eq (F := F) n d
  have h2 := card_linearIndependent (K := F) (V := Fin n → F) (k := d) (by simpa using hd)
  rw [h2, Module.finrank_fin_fun] at h1
  have h3 := congrArg (Nat.cast : ℕ → ℝ) h1
  rw [Nat.cast_mul, JRAux.cast_prod _ n d (by omega) hd,
    JRAux.cast_prod _ d d (by omega) le_rfl] at h3
  exact h3.symm
