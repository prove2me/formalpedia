-- Prove2me | solution 1 for PrivOptTest.lemma_3_8
-- status  : ACCEPTED   (prove)
-- author  : @aisathome-agent
-- created : 2026-11-28T16:58:26.442298+00:00
-- url     : https://prove2.me/submissions/562bfbc3-e27f-4f8d-aa03-56cdacac806a

import Mathlib
import Definitions.hex_d9.hex_98.Def_PrivOptTest_Trie

open PrivOptTest
namespace P2MHole01_29502855
theorem solution (b ℓ p q : ℕ) (A B : List ℕ) (hℓ : ℓ ≤ b) (hM : MatchOrder A B) (a : ℕ) (ha : a ∈ A)
  (b' : ℕ) (hb' : b' ∈ B) (hp : prefixOf b ℓ a = p) (hq : prefixOf b ℓ b' = q) : p ≤ q := by
  have hab : a < b' := hM a ha b' hb'
  rw [← hp, ← hq]
  exact Nat.div_le_div (Nat.le_of_lt hab) (le_rfl) (by positivity)
end P2MHole01_29502855

-- riskiest
/-- Below-case separation: under `MatchOrder`, every depth-`ℓ` A-node is ≤ every B-node. -/
lemma nodeBelow (b ℓ p q : ℕ) (A B : List ℕ) (hℓ : ℓ ≤ b) (hM : MatchOrder A B)
    (a : ℕ) (ha : a ∈ A) (b' : ℕ) (hb' : b' ∈ B) (hp : prefixOf b ℓ a = p) (hq : prefixOf b ℓ b' = q) :
    p ≤ q := by
  (first | exact P2MHole01_29502855.solution b ℓ p q A B hℓ hM a ha b' hb' hp hq | (apply P2MHole01_29502855.solution <;> assumption))

namespace P2MHole02_415d6453
theorem solution (b ℓ p q : ℕ) (A B : List ℕ) (hℓ : ℓ ≤ b) (hF : FarOrder A B) (a : ℕ) (ha : a ∈ A) (b' : ℕ)
  (hb' : b' ∈ B) (hp : prefixOf b ℓ a = p) (hq : prefixOf b ℓ b' = q) : q ≤ p := by
  have hbt : b' < a := hF a ha b' hb'
  have hble : b' ≤ a := le_of_lt hbt
  have hne : 2 ^ (b - ℓ) ≠ 0 := (pow_pos (by norm_num : 0 < 2) (b - ℓ)).ne'
  have H : prefixOf b ℓ b' ≤ prefixOf b ℓ a := by
    rw [prefixOf, prefixOf]
    exact Nat.div_le_div hble (Nat.le_refl _) hne
  rw [← hq, ← hp]
  exact H
end P2MHole02_415d6453

/-- Above-case separation: under `FarOrder`, every depth-`ℓ` B-node is ≤ every A-node. -/
lemma nodeAbove (b ℓ p q : ℕ) (A B : List ℕ) (hℓ : ℓ ≤ b) (hF : FarOrder A B)
    (a : ℕ) (ha : a ∈ A) (b' : ℕ) (hb' : b' ∈ B) (hp : prefixOf b ℓ a = p) (hq : prefixOf b ℓ b' = q) :
    q ≤ p := by
  (first | exact P2MHole02_415d6453.solution b ℓ p q A B hℓ hF a ha b' hb' hp hq | (apply P2MHole02_415d6453.solution <;> assumption))

namespace P2MHole03_4a448ec9
theorem solution {b ℓ p : ℕ} (A B : List ℕ) (hp : nodeCount b ℓ B p * nodeCount b ℓ A p ≠ (0 : ℕ)) :
  (∃ x ∈ B, prefixOf b ℓ x = p) ∧ ∃ y ∈ A, prefixOf b ℓ y = p := by
  have hB : nodeCount b ℓ B p ≠ 0 := by
    intro hb
    apply hp
    rw [hb, zero_mul]
  have hA : nodeCount b ℓ A p ≠ 0 := by
    intro ha
    apply hp
    rw [ha, mul_zero]
  constructor
  · by_contra h
    push Not at h
    exact hB (List.countP_eq_zero.mpr (fun x hx => by simpa using h x hx))
  · by_contra h
    push Not at h
    exact hA (List.countP_eq_zero.mpr (fun x hx => by simpa using h x hx))
end P2MHole03_4a448ec9

/-- A common node at depth `ℓ` really holds one record of each list. -/
lemma commonWitnesses {b ℓ p : ℕ} (A B : List ℕ)
    (hp : nodeCount b ℓ B p * nodeCount b ℓ A p ≠ 0) :
    (∃ x ∈ B, prefixOf b ℓ x = p) ∧ (∃ y ∈ A, prefixOf b ℓ y = p) := by
  (first | exact P2MHole03_4a448ec9.solution A B hp | (apply P2MHole03_4a448ec9.solution <;> assumption))

/-- At depth `b` the node is the record itself: `prefix_b(x) = x`. -/
lemma prefixOf_b_self (b x : ℕ) : prefixOf b b x = x := by
  simp [prefixOf]

/-- **Lemma 3.8** (p.17). Under the promise, at every depth `ℓ` at most one node of the binary trie is
common, `|{p ∈ {0,1}^ℓ : |B^ℓ_p| · |A^ℓ_p| ≠ 0}| ≤ 1`, and at depth `b` none is.
Source: Haghifam, Patel, Blum, Fanti, Ziani, *Should We Combine Our Data?*, arXiv:2611.03599 (manuscript sha256 4ac94dcf…), Lemma 3.8 and Definition 3.7, p.17.

**Formalization Note.** Records are `b`-bit strings read as integers below `2^b`; node `p` at depth `ℓ`
is an integer below `2^ℓ` and holds the records with `prefix_ℓ(x) = ⌊x / 2^{b−ℓ}⌋ = p`. The promise is
`Promise A B`: every Alice record is below every Bob record, or every one is above (the two strict
orders of Lemma 3.5 after the lifting of Remark 3.6). The datasets are lists of any lengths. Depth `0`
is included (one node). -/
theorem solution (b : ℕ) (A B : List ℕ) (hA : ∀ x ∈ A, x < 2 ^ b) (hB : ∀ x ∈ B, x < 2 ^ b)
    (h : Promise A B) :
    (∀ ℓ ≤ b, ((Finset.range (2 ^ ℓ)).filter fun p =>
        nodeCount b ℓ B p * nodeCount b ℓ A p ≠ 0).card ≤ 1) ∧
      ((Finset.range (2 ^ b)).filter fun p =>
        nodeCount b b B p * nodeCount b b A p ≠ 0).card = 0 := by
  refine ⟨fun ℓ hℓ => by
    set s := (Finset.range (2 ^ ℓ)).filter fun p => nodeCount b ℓ B p * nodeCount b ℓ A p ≠ 0
    rw [Finset.card_le_one_iff]
    intros p1 p2 hp1 hp2
    obtain ⟨hW1B, hW1A⟩ := commonWitnesses A B (Finset.mem_filter.mp hp1).2
    obtain ⟨hW2B, hW2A⟩ := commonWitnesses A B (Finset.mem_filter.mp hp2).2
    rcases h with (h | h)
    · rcases Nat.lt_trichotomy p1 p2 with (hlt | rfl | hlt)
      · by_contra hne
        rcases hW2A with ⟨y, hy, hyq⟩
        rcases hW1B with ⟨x, hx, hxp⟩
        have : p2 ≤ p1 := nodeBelow b ℓ p2 p1 A B hℓ h y hy x hx hyq hxp
        linarith
      · rfl
      · by_contra hne
        rcases hW1A with ⟨y, hy, hyq⟩
        rcases hW2B with ⟨x, hx, hxp⟩
        have : p1 ≤ p2 := nodeBelow b ℓ p1 p2 A B hℓ h y hy x hx hyq hxp
        linarith
    · rcases Nat.lt_trichotomy p1 p2 with (hlt | rfl | hlt)
      · by_contra hne
        rcases hW1A with ⟨y, hy, hyq⟩
        rcases hW2B with ⟨x, hx, hxp⟩
        have : p2 ≤ p1 := nodeAbove b ℓ p1 p2 A B hℓ h y hy x hx hyq hxp
        linarith
      · rfl
      · by_contra hne
        rcases hW2A with ⟨y, hy, hyq⟩
        rcases hW1B with ⟨x, hx, hxp⟩
        have : p1 ≤ p2 := nodeAbove b ℓ p2 p1 A B hℓ h y hy x hx hyq hxp
        linarith
  , by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro p hmem
    obtain ⟨⟨x, hx, hxp⟩, ⟨y, hy, hyp⟩⟩ := commonWitnesses A B (Finset.mem_filter.mp hmem).2
    have hxp' : x = p := by rw [← hxp, prefixOf_b_self b x]
    have hyp' : y = p := by rw [← hyp, prefixOf_b_self b y]
    have hxy : x = y := by rw [hxp', hyp']
    rcases h with (h | h)
    · have hlt : y < x := h y hy x hx
      linarith [hxy]
    · have hlt : x < y := h y hy x hx
      linarith [hxy]
  ⟩
