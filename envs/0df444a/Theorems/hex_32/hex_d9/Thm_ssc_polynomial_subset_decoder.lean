-- Prove2me | Theorems.hex_32.hex_d9.Thm_ssc_polynomial_subset_decoder
-- name    : ssc_polynomial_subset_decoder
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:27:45.327983+00:00
-- url     : https://prove2.me/theorems/32d93650-034a-5507-a2b7-5a1a5b9f13bf
-- title:
--   Polynomial decoding at binomial width
-- statement:
--   Every k-subset of n positions is represented by a word of length ceil log base two of binomial n k and decoded by a single polynomial word routine.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Section 4.2, Lemma 4.5

import Definitions.hex_cf.hex_01.Def_SscUnrankWord
open Ssc Ssc.D1 Ssc.WordCode Ssc.WordCode.WordFunction Ssc.TapeTask

theorem ssc_polynomial_subset_decoder :
    Nonempty (Routine UnrankWord.decoded) ∧ ∀(n k : ℕ) (S : Finset ℕ),S⊆Finset.range n → S.card=k →
      ∃x : List Bool,x.length=Nat.clog 2 (n.choose k) ∧
        UnrankWord.decoded (threeWords (natWord n) (natWord k) x)=UnrankCursor.bitmap n S := by sorry
