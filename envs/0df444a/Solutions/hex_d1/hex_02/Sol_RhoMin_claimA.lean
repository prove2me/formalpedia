-- Prove2me | solution 1 for RhoMin.claimA
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-11-28T11:10:02.383157+00:00
-- url     : https://prove2.me/submissions/2d50e26e-6095-4124-907d-a68c8a6f49ac

import Definitions.hex_a7.hex_e6.Def_RhoMin_Defs
import Definitions.hex_c0.hex_57.Def_RhoMin_Dir
import Definitions.hex_94.hex_b5.Def_RhoMin_Piece
import Definitions.hex_e2.hex_48.Def_RhoMin_Orient
import Definitions.hex_32.hex_1e.Def_RhoMin_Gadget
import Definitions.hex_e4.hex_fe.Def_RhoMin_Every
import Definitions.hex_a5.hex_cc.Def_RhoMin_Split
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.FinRange
import Mathlib.Data.Finset.Lattice.Fold

namespace RhoMin

variable {n : ℕ}

section walk

variable (σ : Equiv.Perm (Fin n)) (t : Fin n)

/-- The walk of Claim A, as an induction on the set `A` of unused copies. -/
theorem walk (φ : SV t → SV t) (hadj : ∀ x, (Gt σ t).Adj x (φ x)) (hφφ : ∀ x, φ (φ x) = x)
    (tv : SV t) (htv : tv.1 = (t, true)) :
    ∀ k (A : Finset (SV t)) (y : SV t), A.card ≤ k → y ∈ A → tv ∈ A → y ≠ tv →
      (∀ x ∈ A, φ x ∈ A) →
      (∀ x ∈ A, x ≠ y → x.1.1 ≠ t → x.1.1.val ≠ 0 → ∀ z : SV t, z.1 = (x.1.1, !x.1.2) → z ∈ A) →
      (∀ x ∈ A, x.1.1 = y.1.1 → x = y) →
      (∀ x ∈ A, x.1.1.val = 0 → x = y) →
      ∃ l : List (Fin n), (y.1.1 :: l).Nodup ∧ Alt σ y.1.2 (y.1.1 :: l) ∧
        (y.1.1 :: l).getLast (List.cons_ne_nil _ _) = t ∧ ∀ p ∈ y.1.1 :: l, ∃ x ∈ A, x.1.1 = p := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro A y hcard hy htvA hytv hφA hψA hpos hzero
  have hyt : y.1.1 ≠ t := by
    intro h; apply hytv; apply Subtype.ext
    rcases y with ⟨⟨v, b⟩, hok⟩
    simp only at h; subst h
    rcases hok with hb | ⟨_, hne⟩
    · simp only at hb; subst hb; exact htv.symm
    · exact absurd rfl hne
  set c := φ y with hc
  have hcA : c ∈ A := hφA y hy
  have hyc := hadj y
  rw [← hc] at hyc
  by_cases hct : c = tv
  · -- the matched partner of y is t: the path is y, t
    refine ⟨[t], ?_, ?_, by simp, ?_⟩
    · simp [hyt]
    · rw [hct] at hyc
      change GAdj σ t y.1 tv.1 at hyc
      rw [htv] at hyc
      rcases hyc with ⟨h1, _⟩ | ⟨h1, _, h3⟩ | ⟨h1, h2, _⟩
      · exact absurd h1 hyt
      · simp only [Alt, h1]; exact ⟨h3, trivial⟩
      · rcases h2 with h2 | h2
        · simp only [Alt, h2]; exact ⟨h1, trivial⟩
        · exact absurd h2 hyt
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact ⟨y, hy, rfl⟩
      · exact ⟨tv, htvA, by rw [htv]⟩
  · have hcy : c ≠ y := ((Gt σ t).ne_of_adj hyc).symm
    have hct' : c.1.1 ≠ t := by
      intro h; apply hct; apply Subtype.ext
      rcases c with ⟨⟨v, b⟩, hok⟩
      simp only at h; subst h
      rcases hok with hb | ⟨_, hne⟩
      · simp only at hb; subst hb; exact htv.symm
      · exact absurd rfl hne
    have hc0 : c.1.1.val ≠ 0 := fun h => hcy (hzero c hcA h)
    have hcpos : c.1.1 ≠ y.1.1 := fun h => hcy (hpos c hcA h)
    -- the edge y – c is a line edge of colour y.2, and c has the same flag
    have hcol : c.1.2 = y.1.2 ∧ Adj σ y.1.2 y.1.1 c.1.1 := by
      change GAdj σ t y.1 c.1 at hyc
      rcases hyc with ⟨h1, _⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact absurd h1.symm hcpos
      · rw [h1, h2]; exact ⟨rfl, h3⟩
      · rcases h2 with h2 | h2
        · rcases h3 with h3 | h3
          · rw [h2, h3]; exact ⟨rfl, h1⟩
          · exact absurd h3 hct'
        · exact absurd h2 hyt
    let d : SV t := ⟨(c.1.1, !c.1.2), Or.inr ⟨hc0, hct'⟩⟩
    have hdA : d ∈ A := hψA c hcA hcy hct' hc0 d rfl
    have hdc : d ≠ c := by
      intro h; have := congrArg (fun x : SV t => x.1.2) h; simp [d] at this
    have hdy : d ≠ y := by
      intro h; exact hcpos (by rw [← h])
    set A' := (A.erase y).erase c with hA'
    have hmem : ∀ x, x ∈ A' ↔ x ∈ A ∧ x ≠ y ∧ x ≠ c := by
      intro x; simp only [hA', Finset.mem_erase]; tauto
    have hcard' : A'.card + 2 ≤ A.card := by
      have h1 := Finset.card_erase_of_mem hy
      have h2 : c ∈ A.erase y := Finset.mem_erase.2 ⟨hcy, hcA⟩
      have h3 := Finset.card_erase_of_mem h2
      have h4 : 0 < A.card := Finset.card_pos.2 ⟨y, hy⟩
      have h5 : 0 < (A.erase y).card := Finset.card_pos.2 ⟨c, h2⟩
      rw [hA']; omega
    have hdtv : d ≠ tv := by
      intro h; apply hct'; have := congrArg (fun x : SV t => x.1.1) h; simpa [d, htv] using this
    obtain ⟨l', hnd', halt', hlast', hpos'⟩ := ih (A'.card) (by omega) A' d le_rfl
      ((hmem d).2 ⟨hdA, hdy, hdc⟩)
      ((hmem tv).2 ⟨htvA, Ne.symm hytv, Ne.symm hct⟩) hdtv
      (by
        intro x hx
        obtain ⟨hxA, hxy, hxc⟩ := (hmem x).1 hx
        refine (hmem _).2 ⟨hφA x hxA, ?_, ?_⟩
        · intro h; apply hxc; rw [← hφφ x, h]
        · intro h; apply hxy; rw [← hφφ x, h, hc, hφφ])
      (by
        intro x hx hxd hxt hx0 z hz
        obtain ⟨hxA, hxy, hxc⟩ := (hmem x).1 hx
        refine (hmem _).2 ⟨hψA x hxA hxy hxt hx0 z hz, ?_, ?_⟩
        · intro h; subst h; apply hxy
          exact hpos x hxA (by rw [hz])
        · intro h; subst h; apply hxd; apply Subtype.ext
          show x.1 = ((c.1).1, !(c.1).2)
          rw [hz]; simp)
      (by
        intro x hx hxp
        obtain ⟨_, _, hxc⟩ := (hmem x).1 hx
        apply Subtype.ext
        rcases x with ⟨⟨v, b⟩, hok⟩
        simp only [d] at hxp ⊢
        subst hxp
        cases hb : b <;> cases hcb : c.1.2
        · exact absurd (Subtype.ext (by rw [Prod.ext_iff]; simp [hb, hcb])) hxc
        · simp
        · simp
        · exact absurd (Subtype.ext (by rw [Prod.ext_iff]; simp [hb, hcb])) hxc)
      (by
        intro x hx hx0
        obtain ⟨hxA, hxy, _⟩ := (hmem x).1 hx
        exact absurd (hzero x hxA hx0) hxy)
    refine ⟨d.1.1 :: l', ?_, ?_, ?_, ?_⟩
    · refine List.nodup_cons.2 ⟨?_, hnd'⟩
      intro hm
      obtain ⟨x, hx, hxp⟩ := hpos' _ hm
      obtain ⟨hxA, hxy, _⟩ := (hmem x).1 hx
      exact hxy (hpos x hxA hxp)
    · refine ⟨hcol.2, ?_⟩
      have : d.1.2 = !y.1.2 := by simp [d, hcol.1]
      rw [← this]; exact halt'
    · rw [List.getLast_cons (List.cons_ne_nil _ _)]; exact hlast'
    · intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact ⟨y, hy, rfl⟩
      · obtain ⟨x, hx, hxp⟩ := hpos' p hp
        exact ⟨x, ((hmem x).1 hx).1, hxp⟩

end walk
end RhoMin

open RhoMin
variable {n : ℕ}
variable (σ : Equiv.Perm (Fin n)) (t : Fin n)

theorem solution (o : Fin n) (ho : o.val = 0) (hto : t ≠ o) (M : (Gt σ t).Subgraph)
    (hM : M.IsPerfectMatching) :
    ∃ l : List (Fin n), (o :: l).Nodup ∧ Alt σ true (o :: l) ∧
      (o :: l).getLast (List.cons_ne_nil _ _) = t := by
  classical
  rw [SimpleGraph.Subgraph.isPerfectMatching_iff] at hM
  choose φ hφ using hM
  have hadjM : ∀ x, M.Adj x (φ x) := fun x => (hφ x).1
  have hφφ : ∀ x, φ (φ x) = x := fun x => ((hφ (φ x)).2 x (hadjM x).symm).symm
  let tv : SV t := ⟨(t, true), Or.inl rfl⟩
  let y : SV t := ⟨(o, true), Or.inl rfl⟩
  have hyt : y ≠ tv := by
    intro h; apply hto; have := congrArg (fun x : SV t => x.1.1) h; simpa [y, tv] using this.symm
  have hzero : ∀ x ∈ (Finset.univ : Finset (SV t)), x.1.1.val = 0 → x = y := by
    intro x _ hx0
    apply Subtype.ext
    rcases x with ⟨⟨v, b⟩, hok⟩
    have hv : v = o := Fin.ext (by simp only at hx0; rw [hx0, ho])
    subst hv
    rcases hok with hb | ⟨h0, _⟩
    · simp only at hb; subst hb; rfl
    · exact absurd hx0 h0
  obtain ⟨l, h1, h2, h3, -⟩ := walk σ t φ (fun x => M.adj_sub (hadjM x)) hφφ tv rfl
    _ Finset.univ y le_rfl (Finset.mem_univ _) (Finset.mem_univ _) hyt
    (fun x _ => Finset.mem_univ _) (fun _ _ _ _ _ z _ => Finset.mem_univ z)
    (fun x hx hxp => hzero x hx (by rw [hxp]; simp [y, ho])) hzero
  exact ⟨l, h1, h2, h3⟩
