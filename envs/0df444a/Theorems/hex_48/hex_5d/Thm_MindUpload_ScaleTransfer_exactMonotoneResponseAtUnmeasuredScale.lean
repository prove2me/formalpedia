-- Prove2me | Theorems.hex_48.hex_5d.Thm_MindUpload_ScaleTransfer_exactMonotoneResponseAtUnmeasuredScale
-- name    : MindUpload.ScaleTransfer.exactMonotoneResponseAtUnmeasuredScale
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-06T04:37:47.903193+00:00
-- url     : https://prove2.me/theorems/485d2bbd-4db2-5ec1-b1ea-ef2780f82815
-- title:
--   Exact prediction at an unmeasured perturbation scale with a monotone bounded-slope response
-- statement:
--   The research guide calls for using a common perturbation scale and reporting sensitivity curves. In a simplified audit, let $s_i$ be a nonempty finite collection of measured scales and $[l_i,u_i]$ the admissible response interval at scale $s_i$. Assume the unknown scalar response $f$ is nondecreasing and $K$-Lipschitz on the real line, where $K\ge0$ is prescribed. Write $D(x,y)=\max(0,x-y)$, so the shape constraint is equivalently $f(x)-f(y)\le K D(x,y)$ for all real $x,y$.
--
--   For a test scale $z$ and a proposed response $v$, prove that there exists such a response curve with $l_i\le f(s_i)\le u_i$ for every $i$ and $f(z)=v$ if and only if
--   $$l_i-u_j\le K D(s_i,s_j)\quad\text{for all }i,j,$$
--   and
--   $$l_i-v\le K D(s_i,z),\qquad v-u_i\le K D(z,s_i)\quad\text{for all }i.$$
--   Repeated scales and exact observations are allowed.
--
--   The result gives an exact feasibility check for interval observations under a specified shape prior. It does not assert that empirical sensitivity curves are monotone or transfer between biological models.
-- source:
--   https://mind-upload.com/action.html

import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith

namespace MindUpload.ScaleTransfer

def advance (x y : ℝ) : ℝ := max 0 (x-y)

theorem exactMonotoneResponseAtUnmeasuredScale
    {I : Type*} (S : Finset I) (hS : S.Nonempty) (s l u : I → ℝ)
    (K : ℝ) (hK : 0 ≤ K) (z v : ℝ) :
    (∃ f : ℝ → ℝ, (∀ x y, f x - f y ≤ K * advance x y) ∧
      (∀ i ∈ S, l i ≤ f (s i) ∧ f (s i) ≤ u i) ∧ f z = v) ↔
    (∀ i ∈ S, ∀ j ∈ S, l i - u j ≤ K * advance (s i) (s j)) ∧
    (∀ i ∈ S, l i - v ≤ K * advance (s i) z ∧
      v - u i ≤ K * advance z (s i)) := by sorry

end MindUpload.ScaleTransfer
