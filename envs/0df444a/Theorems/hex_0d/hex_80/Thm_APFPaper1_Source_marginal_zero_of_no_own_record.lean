-- Prove2me | Theorems.hex_0d.hex_80.Thm_APFPaper1_Source_marginal_zero_of_no_own_record
-- name    : APFPaper1.Source.marginal_zero_of_no_own_record
-- status  : Proved
-- author  : @FiniteUniverse
-- created : 2026-11-15T22:29:03.641202+00:00
-- url     : https://prove2.me/theorems/0d80834e-ec4c-4885-bf68-fa484778f366
-- title:
--   Contained supports give zero marginal cost under exact service
-- statement:
--   Under the billing/support hypotheses and exact service of S and insert(d,S), if d's required support is contained in S's required-record union, adjoining d leaves family cost unchanged.
--
--   Publication scope: Expose hbill, hkept, hneed, family-specific havail/havail-prime, hpos/private hypotheses, and hsuff only where used. Universal positive private records are not established and would exclude shared coarse records. Exact availability is stronger than infimal cost and is not generally granted by the paper.
-- source:
--   ['C:/Users/brook/My Drive/__APF Library/Artifacts_2026-11-15_session/astra/sib_v66_publication/source/Theorems/Thm_APFPaper1_supportNovel_of_private_record.lean:206 (source SHA256 19ca518a3d05b0ad6bcff3c90a4bb4600a9aa864fdf505fdb566014e47efa87a; APFPaper1.Source.marginal_zero_of_no_own_record)', 'C:/Users/brook/My Drive/__APF Library/Artifacts_2026-11-15_session/astra/sib_v66_publication/reviews/rv2_v66_v22_review.json (SHA256 365ce42aeeada41fa76b7443fe2b5af6017c7fdeb2bb28169266b6dbba622948; modules[Theorems.Thm_APFPaper1_supportNovel_of_private_record].declarations[APFPaper1.Source.marginal_zero_of_no_own_record])']

import Theorems.hex_51.hex_62.Thm_APFPaper1_Source_needed_subset_kept
import Theorems.hex_3c.hex_1b.Thm_APFPaper1_Source_card_needed_le_bill
import Theorems.hex_96.hex_be.Thm_APFPaper1_Source_card_needed_le_familyCost
import Theorems.hex_65.hex_34.Thm_APFPaper1_Source_familyCost_eq_card_of_available
import Theorems.hex_ba.hex_7b.Thm_APFPaper1_Source_join_of_available
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace APFPaper1.Source
end APFPaper1.Source
open APFPaper1.Source
variable {D P R Record : Type*} [DecidableEq Record]
  (wholeResource : P → R) (calibration : R → NNReal)
  (maintained : P → Set Record)
  (sufficient : P → Set Record → D → Prop)
  (usesToRealize : P → D → Set Record → Prop)
  (kept : P → Finset Record) (fam : D → Finset Record) (cost : Record → NNReal)

theorem APFPaper1.Source.marginal_zero_of_no_own_record [DecidableEq D]
    (hbill : ∀ p : P, (calibration (wholeResource p) : ℝ) = ∑ r ∈ kept p, (cost r : ℝ))
    (hkept : ∀ p : P, maintained p = (↑(kept p) : Set Record))
    (hneed : ∀ (p : P) (sigma : Set Record) (d : D),
      sufficient p sigma d → (↑(fam d) : Set Record) ⊆ sigma)
    (S : Finset D) (d : D)
    (havail : ∃ p : P, kept p = S.biUnion fam ∧ ∀ e ∈ S, ∃ sigma : Set Record,
      sigma ⊆ maintained p ∧ sufficient p sigma e ∧ usesToRealize p e sigma)
    (havail' : ∃ p : P, kept p = (insert d S).biUnion fam ∧ ∀ e ∈ insert d S, ∃ sigma : Set Record,
      sigma ⊆ maintained p ∧ sufficient p sigma e ∧ usesToRealize p e sigma)
    (hsub : fam d ⊆ S.biUnion fam) :
    familyCost wholeResource calibration maintained sufficient usesToRealize (insert d S) =
      familyCost wholeResource calibration maintained sufficient usesToRealize S := by sorry
