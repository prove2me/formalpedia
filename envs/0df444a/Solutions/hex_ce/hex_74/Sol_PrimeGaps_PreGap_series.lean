-- Prove2me | solution 1 for PrimeGaps.PreGap.series
-- status  : ACCEPTED   (prove)
-- author  : @adnan.ahmad
-- created : 2026-12-19T00:50:26.729903+00:00
-- url     : https://prove2.me/submissions/7b93a3f3-bec6-4c1c-90f3-36af2d478572

import Definitions.hex_22.hex_4a.Def_AhmadPrecedingGapBasics

set_option autoImplicit false
section
/-! Congruence construction. Each new exclusion refines an arithmetic
progression by a fresh prime. Bézout's identity supplies the refinement.
No primality-distribution hypothesis is used in this file. -/
namespace PrimeGaps
open Finset



private theorem proper_factor {x : ℤ} {p : ℕ} (h : 1 < p) (hlt : (p : ℤ) < x)
    (hd : (p : ℤ) ∣ x) : ¬ ZPrime x := by
  rintro ⟨_,hx⟩
  have hdiv : p ∣ x.toNat := by
    apply Int.natCast_dvd_natCast.mp
    rw [show (x.toNat : ℤ) = x by omega]
    exact hd
  rcases (Nat.dvd_prime hx).mp hdiv with e|e <;> omega














end PrimeGaps
end

section
/-! The analytic input is *a parameter*. It is the common-leading-coefficient
statement for admissible linear forms, not merely a bounded-gap assertion
for translates of a tuple. The conclusion uses actual consecutive primes. -/
namespace PrimeGaps
open Finset
variable {s : Finset ℤ} {k : ℕ}







private theorem ZPrime.two_le {p : ℤ} (h : ZPrime p) : 2 ≤ p := by
  have := h.2.two_le
  omega



/-- If a finite collection of witnesses works at arbitrarily high levels,
one witness works at arbitrarily high levels. -/
private theorem cofinal_choice {α : Type*} (F : Finset α) (R : α → ℕ → Prop)
    (h : ∀ n : ℕ, ∃ a ∈ F, R a n) :
    ∃ a ∈ F, ∀ b : ℕ, ∃ n ≥ b, R a n := by
  classical
  by_contra! hno
  have bound (T : Finset α) (hs : T ⊆ F) :
      ∃ L : ℕ, ∀ n ≥ L, ∀ a ∈ T, ¬ R a n := by
    induction T using Finset.induction_on with
    | empty => exact ⟨0,by simp⟩
    | @insert x T _ ih =>
      obtain ⟨m,hm⟩ := hno x (hs (mem_insert_self _ _))
      obtain ⟨l,hl⟩ := ih (fun _ hx => hs (mem_insert_of_mem hx))
      refine ⟨max l m,?_⟩
      intro n hn a ha
      rcases mem_insert.mp ha with rfl | ha
      · exact hm n (by omega)
      · exact hl n (by omega) a ha
  obtain ⟨L,hL⟩ := bound F Subset.rfl
  obtain ⟨a,ha,hr⟩ := h L
  exact hL L le_rfl a ha hr











end PrimeGaps
end

section
/-! Progressions, congruence restrictions, and recurrence. -/
namespace PrimeGaps
open Finset







private theorem prime_mod_six {x : ℤ} (h : ZPrime x) (h3 : 3 < x) :
    x % 6 = 1 ∨ x % 6 = 5 := by
  have h2 : ¬ (2:ℤ) ∣ x :=
    fun d => proper_factor (p:=2) (by decide) (by omega) d h
  have h3' : ¬ (3:ℤ) ∣ x :=
    fun d => proper_factor (p:=3) (by decide) (by omega) d h
  omega



private theorem residues {a b c : ℤ} (ha : NextPrime a b) (hb : NextPrime b c) (h : 3 < a) :
    Allowed (c-b).toNat ((b-a).toNat%6) := by
  have hab := ha.2.2.1
  have hbc := hb.2.2.1
  have ax := prime_mod_six ha.1 h
  have bx := prime_mod_six hb.1 (by omega)
  have cx := prime_mod_six hb.2.1 (by omega)
  unfold Allowed
  rcases ax with ax | ax <;> rcases bx with bx | bx <;> rcases cx with cx | cx <;> omega

/-- For the preceding prime to exceed 3, it suffices that b > 5. -/
theorem PreGap.series {d : ℕ} (h : PreGap d) :
    ∃ u : ℕ, Allowed d u ∧ ∀ M : ℕ, ∃ a b c : ℤ, NextPrime a b ∧ NextPrime b c ∧
      (M:ℤ) < b-a ∧ c-b = (d:ℤ) ∧ (b-a).toNat%6 = u := by
  let R (u n : ℕ) := Allowed d u ∧ ∃ a b c : ℤ, NextPrime a b ∧ NextPrime b c ∧
      (n:ℤ) < b-a ∧ c-b = (d:ℤ) ∧ (b-a).toNat%6 = u
  have solv (n : ℕ) : ∃ u ∈ range 6, R u n := by
    obtain ⟨a,b,c,ha,hb,hl,he⟩ := h (n+6)
    have h2 := ha.1.two_le
    have h3 : 3 < a := by
      by_contra! hsmall
      exact ha.2.2.2 5 (by omega) (by omega) ⟨by decide,by decide⟩
    have hr := residues ha hb h3
    rw [he,Int.toNat_natCast] at hr
    exact ⟨_,mem_range.mpr (Nat.mod_lt _ (by decide : 0 < 6)),hr,a,b,c,ha,hb,by omega,he,rfl⟩
  obtain ⟨u,_,hu⟩ := cofinal_choice (range 6) R solv
  obtain ⟨_,_,hal,_⟩ := hu 0
  refine ⟨u,hal,?_⟩
  intro M
  obtain ⟨n,hn,_,a,b,c,ha,hb,hl,he,hr⟩ := hu M
  exact ⟨a,b,c,ha,hb,by omega,he,hr⟩
end PrimeGaps
end

theorem solution : ∀ {d : ℕ},
  PrimeGaps.PreGap d →
    ∃ u,
      PrimeGaps.Allowed d u ∧
        ∀ (M : ℕ),
          ∃ a b c, PrimeGaps.NextPrime a b ∧ PrimeGaps.NextPrime b c ∧ ↑M < b - a ∧ c - b = ↑d ∧ (b - a).toNat % 6 = u := @PrimeGaps.PreGap.series
