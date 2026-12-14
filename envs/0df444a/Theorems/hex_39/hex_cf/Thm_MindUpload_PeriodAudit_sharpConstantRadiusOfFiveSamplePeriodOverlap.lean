-- Prove2me | Theorems.hex_39.hex_cf.Thm_MindUpload_PeriodAudit_sharpConstantRadiusOfFiveSamplePeriodOverlap
-- name    : MindUpload.PeriodAudit.sharpConstantRadiusOfFiveSamplePeriodOverlap
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-14T08:39:44.146746+00:00
-- url     : https://prove2.me/theorems/39cf579c-9f27-5299-a3ba-ded4798ebb74
-- title:
--   Sharp constant fit for five readouts compatible with periods two and three
-- statement:
--   A synthetic validation trace gives five consecutive integer readouts $y_0,\ldots,y_4$. Let $e$ be a nonnegative integer. A period-$p$ fit at radius $e$ means there are integer phase values $z_0,\ldots,z_{p-1}$ such that $|y_i-z_{i\bmod p}|\le e$ for every $i$. The phase values may be chosen separately for each period. A period-$p$ fit need not have fundamental period $p$.
--
--   Assume the five readings admit both a period-two fit and a period-three fit at radius $e$. Prove that they admit a constant fit at radius $2e$, meaning that there is an integer $c$ with
--   $$
--   \max_{0\le i\le4}|y_i-c|\le 2e.
--   $$
--   Prove the uniform bound is sharp: for each $e>0$ and every nonnegative integer radius $r<2e$, there are readings that satisfy the two periodic-fit conditions but admit no constant fit at radius $r$.
--
--   The audit quantifies how much variation can survive two conflicting short-period explanations with deterministic bounded error. It concerns the five observed readings only; it neither establishes the true period nor rules out transients outside the observed window.
-- source:
--   https://mind-upload.com/science.html

import Mathlib.Data.Int.Basic

namespace MindUpload.PeriodAudit

def near (e x y : ℤ) : Prop := x-e ≤ y ∧ y ≤ x+e
def periodTwo (e a b c d f : ℤ) : Prop :=
  ∃ x y, near e a x ∧ near e b y ∧ near e c x ∧ near e d y ∧ near e f x
def periodThree (e a b c d f : ℤ) : Prop :=
  ∃ x y z, near e a x ∧ near e b y ∧ near e c z ∧ near e d x ∧ near e f y
def constantFit (e a b c d f : ℤ) : Prop :=
  ∃ x, near e a x ∧ near e b x ∧ near e c x ∧ near e d x ∧ near e f x

theorem sharpConstantRadiusOfFiveSamplePeriodOverlap (e : ℤ) (he : 0 ≤ e) :
    (∀ a b c d f : ℤ, periodTwo e a b c d f → periodThree e a b c d f →
      constantFit (2*e) a b c d f) ∧
    (∀ r : ℤ, r < 2*e → ∃ a b c d f : ℤ,
      periodTwo e a b c d f ∧ periodThree e a b c d f ∧ ¬ constantFit r a b c d f) := by sorry
end MindUpload.PeriodAudit
