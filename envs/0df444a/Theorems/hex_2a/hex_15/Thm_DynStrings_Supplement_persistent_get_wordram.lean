-- Prove2me | Theorems.hex_2a.hex_15.Thm_DynStrings_Supplement_persistent_get_wordram
-- name    : DynStrings.Supplement.persistent_get_wordram
-- status  : Proved
-- author  : @ajhconway
-- created : 2026-12-03T22:13:09.538538+00:00
-- url     : https://prove2.me/theorems/2a15f6c0-7483-5805-a39c-eba6a8ddbfd6
-- title:
--   Theorem 6.1 auxiliary — formal Get operation contract
-- statement:
--   Take the formal persistent-string operation interface and install the verified grammar retrieval program as Get. Suppose the handle is the distinguished empty handle for an empty string or points to a certified grammar for the corresponding string with height at most $d$. Suppose the word width is at least two, the string length fits in a word, and the allocation frontier is clean. Then every execution of Get returns the correct character array. The interface charges at most $96(1+|X|)$ instructions and at most $4d$ transient words, for every coin sequence and every choice of uninitialized memory contents.
-- source:
--   Duyster, Kociumaka, and Komlós, Optimal Dynamic Strings in Compressed Space, Theorem 6.1 and Lemma 10.1. https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1243.pdf

import Definitions.hex_9e.hex_f7.Def_DynStrings_Supplement_TreeRead
import Definitions.hex_83.hex_91.Def_DynStrings_Supplement_DynOps

open DynStrings DynStrings.Supplement

theorem DynStrings.Supplement.persistent_get_wordram {w : ℕ} (hw : 2 ≤ w) (D : DataStructure)
    (hD : D.get = treeRead D.emptyHandle) (junk : ℕ → ℕ → BitVec w) (ω : Coins)
    (st : HState w) (σ : List Op) (x : HRef) (depth : ℕ)
    (layout :
      (str σ x = [] ∧ handleVal D st x = .word (BitVec.ofNat w D.emptyHandle)) ∨
      ∃ (root node : ℕ) (R : Block w) (nodes height : ℕ),
        handleVal D st x = .ptr root ∧ st.mem.heap root = some R ∧ 0 < R.size ∧
        R.data 0 = .ptr node ∧
        ReadableTree st.mem node ((str σ x).map (BitVec.ofNat w)) nodes height ∧ height ≤ depth)
    (hfront : ∀ b, st.mem.next ≤ b → st.mem.heap b = none)
    (hfit : (str σ x).length < 2 ^ w) :
    ∃ st' r, doOp D junk ω st (.get x) = some (st', r) ∧
      AnswerOK D σ r (.get x) ∧ r.time ≤ 96 * (1 + (str σ x).length) ∧ r.transient ≤ 4 * depth := by sorry
