-- Prove2me | Theorems.hex_0e.hex_00.Thm_MindUpload_BurstRobust_robustBinaryIdentificationAfterBurst
-- name    : MindUpload.BurstRobust.robustBinaryIdentificationAfterBurst
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-08T04:41:50.270256+00:00
-- url     : https://prove2.me/theorems/0e0090f0-0f75-5ad8-a14b-3e908c189abb
-- title:
--   An exact separability threshold for two binary traces after a contiguous dropout and bit errors
-- statement:
--   An archive includes time-aligned, thresholded versions of two candidate physiological traces, $x,y\in\{0,1\}^N$. In a simplified acquisition test, the observed trace loses one consecutive block of up to $L$ samples. The missing positions are visible in the metadata. The remaining values may disagree with $x$ at up to $e$ observed sites or with $y$ at up to $f$ observed sites, where the error budgets may differ. Treat the errors deterministically, with no distributional assumptions.
--
--   For each possible start $0\le s\le N$, let $R_s$ consist of indices $0\le i<N$ outside the interval $[s,s+L)$, clipped at the recording boundary. Prove that for every admissible dropout, no observed sequence is consistent with both candidates if and only if
--   $$
--   \min_{0\le s\le N} \#\{i\in R_s:x_i\ne y_i\}>e+f.
--   $$
--   More explicitly, ambiguity occurs whenever an admissible dropout leaves at most $e+f$ disagreements. Checking only blocks of length $L$, clipped at the boundary, suffices for the at-most-$L$ model, because extending a shorter gap cannot increase the number of observable disagreements. The theorem uses the equivalent per-start inequality rather than a minimum; it represents an observed sequence by a total sequence with erased sites ignored. This is a toy audit for known sample positions and exact binary templates; it does not address unknown timing shifts, smooth-valued noise or the validity of thresholding real EEG.
-- source:
--   https://mind-upload.com/projects/resources/

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Union

namespace MindUpload.BurstRobust

open Finset

def diff {I : Type*} (s : Finset I) (x y : I → Bool) : Finset I :=
  s.filter (fun i => x i ≠ y i)

theorem robustBinaryIdentificationAfterBurst
    {N : ℕ} (x y : Fin N → Bool) (L e f : ℕ) :
    (∀ start : ℕ, start ≤ N → ¬ ∃ w : Fin N → Bool,
      (diff (univ.filter fun i : Fin N => i.val < start ∨ start + L ≤ i.val) x w).card ≤ e ∧
      (diff (univ.filter fun i : Fin N => i.val < start ∨ start + L ≤ i.val) y w).card ≤ f) ↔
    (∀ start : ℕ, start ≤ N →
      e + f < (diff (univ.filter fun i : Fin N => i.val < start ∨ start + L ≤ i.val) x y).card) := by sorry

end MindUpload.BurstRobust
