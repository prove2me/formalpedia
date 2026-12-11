-- Prove2me | Theorems.hex_04.hex_b7.Thm_MindUpload_DriftProbe_exactAlternatingProbeDriftRange
-- name    : MindUpload.DriftProbe.exactAlternatingProbeDriftRange
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-11T12:33:05.888904+00:00
-- url     : https://prove2.me/theorems/04b753a2-4a23-580a-8407-13cf5c5433fd
-- title:
--   Exact coefficient range from alternating quadratic probes under a total drift cap
-- statement:
--   The public Theoretical Research exercise distinguishes two coefficients by observing a fixed quadratic response at opposite inputs. In a synthetic extension the coefficients may drift between readings. At time $i$ the response to $x$ is $a_i x+b_i x^2$, with integer coefficients and no bounds on the coefficients apart from a shared total drift cap $R$. The three successive inputs are $+1,-1,+1$ and the exact readings are $u,m,v$. The drift cost is the sum of the absolute changes of both coefficients across both adjacent pairs of times.
--
--   Prove that a proposed middle linear coefficient $a$ is feasible if and only if $|u-v|\le R$ and
--   $$\left\lceil\frac{u+v-R-2m}{4}\right\rceil\le a\le\left\lfloor\frac{u+v+R-2m}{4}\right\rfloor.$$
--   Here feasibility means there is a full integer coefficient trajectory with $a_2=a$ matching all three readings and costing at most $R$. An empty integer interval detects incompatibility; a singleton identifies the middle coefficient in this model. The measurements are assumed exact and the drift budget is supplied independently. The result is a property of this synthetic observation model, not a claim about how biological coefficients drift.
-- source:
--   https://mind-upload.com/projects/theory/

import Mathlib.Tactic.Ring

namespace MindUpload.DriftProbe

theorem exactAlternatingProbeDriftRange (u m v R a : ℤ) :
    (∃ a₁ b₁ a₂ b₂ a₃ b₃ : ℤ, a₂ = a ∧
      a₁+b₁ = u ∧ b₂-a₂ = m ∧ a₃+b₃ = v ∧
      |a₂-a₁|+|b₂-b₁|+|a₃-a₂|+|b₃-b₂| ≤ R) ↔
    |u-v| ≤ R ∧ (u+v-R-2*m+3)/4 ≤ a ∧ a ≤ (u+v+R-2*m)/4 := by sorry

end MindUpload.DriftProbe
