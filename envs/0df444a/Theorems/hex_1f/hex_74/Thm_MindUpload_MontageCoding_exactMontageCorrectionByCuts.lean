-- Prove2me | Theorems.hex_1f.hex_74.Thm_MindUpload_MontageCoding_exactMontageCorrectionByCuts
-- name    : MindUpload.MontageCoding.exactMontageCorrectionByCuts
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-15T00:53:21.499026+00:00
-- url     : https://prove2.me/theorems/1f748812-aefa-5b5e-a443-a8f8c4672808
-- title:
--   Exact correction of faulty bipolar EEG channels by montage cut counts
-- statement:
--   The Biological & Neuroscience Resources project distinguishes physical electrodes from recorded channels and asks that reference information be preserved. Consider a simplified design check for a bipolar montage at one time point. Each channel is an oriented pair of electrodes and reports the integer voltage difference between its endpoints, except that up to k channels may report arbitrary integers. Channel identities and endpoints are known; the set of faulty channels is unknown. Distinct channels with the same endpoints count separately.
--
--   Prove the following equivalence. Every pairwise electrode voltage difference is uniquely determined whenever the observations are compatible with this error budget if and only if every partition of the electrodes into two nonempty sides has strictly more than 2k recorded channels crossing between the sides. Unique determination here means that any two voltage assignments consistent with the same observations agree on all their pairwise differences; absolute voltages need not be identified.
--
--   For example, with k=1, a four-electrode ring fails the test, while recording all six pairs of four electrodes passes it. This is an exact combinatorial criterion, not a model of continuous jitter, correlated channel faults or EEG source localization.
-- source:
--   https://mind-upload.com/projects/resources/

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Int.Basic

theorem MindUpload.MontageCoding.exactMontageCorrectionByCuts
    {V E : Type} [Fintype E] [DecidableEq E] (s t : E → V) (k : ℕ) :
    let reading : (V → ℤ) → E → ℤ := fun x i => x (s i) - x (t i)
    let errors : (E → ℤ) → (E → ℤ) → Finset E :=
      fun f g => Finset.univ.filter (fun i => f i ≠ g i)
    let crossing : (V → Bool) → Finset E :=
      fun side => Finset.univ.filter (fun i => side (s i) ≠ side (t i))
    (∀ (r : E → ℤ) (x y : V → ℤ),
      (errors (reading x) r).card ≤ k →
      (errors (reading y) r).card ≤ k →
      ∀ a b : V, x a - x b = y a - y b) ↔
    (∀ side : V → Bool, (∃ a b : V, side a ≠ side b) →
      2*k < (crossing side).card) := by sorry
