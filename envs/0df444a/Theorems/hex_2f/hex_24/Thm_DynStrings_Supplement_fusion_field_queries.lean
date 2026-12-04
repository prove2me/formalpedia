-- Prove2me | Theorems.hex_2f.hex_24.Thm_DynStrings_Supplement_fusion_field_queries
-- name    : DynStrings.Supplement.fusion_field_queries
-- status  : Proved
-- author  : @ajhconway
-- created : 2026-12-03T23:25:23.382338+00:00
-- url     : https://prove2.me/theorems/2f248c64-78e3-5342-a6e9-f199bdf94f94
-- title:
--   Word-RAM rank and matching in packed fusion fields
-- statement:
--   A sorted array of equal-width fields, with the top bit reserved in each, admits strict rank in at most 13 instructions in the given Word-RAM. The rank counts every field strictly less than the query, including repetitions. With an array of branch fields and an array of care masks, matching takes at most 15 instructions. It returns one plus the index of the highest row whose cared-for bits agree with the query, and zero if no row matches. The guarantees include empty arrays and preserve the heap and coin cursor.
-- source:
--   Pătraşcu and Thorup, Dynamic Integer Sets with Optimal Rank, Select, and Predecessor Search, Section 2, Lemma 1, and Section 3.1. https://arxiv.org/abs/1408.3045. Dictionary toolkit of Optimal Dynamic Strings in Compressed Space, Appendix A.2.

import Definitions.hex_c1.hex_11.Def_DynStrings_Supplement_FusionFields

open DynStrings.Supplement DynStrings.Supplement.FusionFields

theorem DynStrings.Supplement.fusion_field_queries :
    (∀ {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (width query : ℕ) (xs : List ℕ)
    (hw : 0 < width) (hword : width ≤ w) (hfit : width * xs.length ≤ w)
    (hq : query < 2 ^ (width - 1)) (hx : ∀ x ∈ xs, x < 2 ^ (width - 1))
    (hs : xs.Pairwise (· ≤ ·)),
    let start := ((((m.setReg 0 (.word (BitVec.ofNat w query))).setReg 1
      (.word (BitVec.ofNat w (pack width xs)))).setReg 2
      (.word (BitVec.ofNat w (ones width xs.length)))).setReg 3
      (.word (BitVec.ofNat w (guards width xs.length)))).setReg 4
      (.word (BitVec.ofNat w width))
    let f := run junk rankRows ω ⟨0, start, .running⟩ 13
    f.status = .halted ∧ f.mem.regs 0 = .word (BitVec.ofNat w (xs.filter fun key =>
      decide (key < query)).length) ∧ f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin) ∧
    (∀ {w : ℕ} (junk : ℕ → ℕ → BitVec w) (ω : Coins) (m : Mem w)
    (width query : ℕ) (branches cares : List ℕ)
    (hw : 0 < width) (hword : width ≤ w) (hfit : width * branches.length ≤ w)
    (hl : branches.length = cares.length) (hq : query < 2 ^ (width - 1))
    (hb : ∀ b ∈ branches, b < 2 ^ (width - 1)) (hc : ∀ c ∈ cares, c < 2 ^ (width - 1)),
    let start := (((((m.setReg 0 (.word (BitVec.ofNat w query))).setReg 1
      (.word (BitVec.ofNat w (pack width branches)))).setReg 2
      (.word (BitVec.ofNat w (pack width cares)))).setReg 3
      (.word (BitVec.ofNat w (ones width branches.length)))).setReg 4
      (.word (BitVec.ofNat w (guards width branches.length)))).setReg 5
      (.word (BitVec.ofNat w width))
    let f := run junk matchRows ω ⟨0, start, .running⟩ 15
    f.status = .halted ∧ f.mem.heap = m.heap ∧ f.mem.next = m.next ∧ f.mem.coin = m.coin ∧
      ∃ k ≤ branches.length, f.mem.regs 0 = .word (BitVec.ofNat w k) ∧
        (∀ i, rowMatchesAt query branches cares i → i < k) ∧
        (0 < k → rowMatchesAt query branches cares (k - 1))) := by sorry
