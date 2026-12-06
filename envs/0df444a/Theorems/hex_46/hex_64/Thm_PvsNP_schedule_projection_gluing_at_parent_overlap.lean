-- Prove2me | Theorems.hex_46.hex_64.Thm_PvsNP_schedule_projection_gluing_at_parent_overlap
-- name    : PvsNP.schedule_projection_gluing_at_parent_overlap
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T17:41:57.69153+00:00
-- url     : https://prove2.me/theorems/4664e0d1-18c6-59bb-aa15-412d158d442d
-- title:
--   The parent overlap suffices to glue a schedule projection
-- statement:
--   An existing schedule realizes a family of ordered projections. To add a new projection, suppose every previously seen label in its alphabet lies in a designated parent alphabet. If the new word and the parent word agree on their overlap, some global word realizes all the older projections and the new one and uses only labels from their union.
-- source:
--   Word projection gluing under a running-intersection condition. For the relational analogue, see Beeri, Fagin, Maier, and Yannakakis, On the Desirability of Acyclic Database Schemes, https://cse.unl.edu/~choueiry/Documents/jacm83a.pdf

import Mathlib

theorem PvsNP.schedule_projection_gluing_at_parent_overlap {A Index : Type} (oldUnion newView : A → Bool) (view : Index → A → Bool)
    (record : Index → List A) (current newWord : List A) (parent : Index)
    (viewSubset : ∀ i a, view i a = true → oldUnion a = true)
    (currentSupported : ∀ a ∈ current, oldUnion a = true)
    (newSupported : ∀ a ∈ newWord, newView a = true)
    (realizes : ∀ i, current.filter (view i) = record i)
    (separator : ∀ a, newView a = true → oldUnion a = view parent a)
    (compatible : (record parent).filter newView = newWord.filter (view parent)) :
    ∃ word : List A, (∀ i, word.filter (view i) = record i) ∧
      word.filter newView = newWord ∧
      ∀ a ∈ word, oldUnion a = true ∨ newView a = true := by sorry
