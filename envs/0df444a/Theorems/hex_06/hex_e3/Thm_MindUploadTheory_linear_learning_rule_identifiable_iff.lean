-- Prove2me | Theorems.hex_06.hex_e3.Thm_MindUploadTheory_linear_learning_rule_identifiable_iff
-- name    : MindUploadTheory.linear_learning_rule_identifiable_iff
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T14:24:54.102272+00:00
-- url     : https://prove2.me/theorems/06e3cfe3-8fcc-5e49-9bbc-df3c6c2803d4
-- title:
--   A linear-in-parameters learning rule is identifiable iff its regressors are independent
-- statement:
--   Suppose a learning rule predicts the $t$-th observed weight update as
--
--   $$\Delta w_t = \sum_{k=1}^{p} \Phi_{t,k}\,\theta_k \qquad (t = 1,\dots,N),$$
--
--   where $\theta \in \mathbb{R}^p$ are the unknown parameters of the rule and $\Phi \in \mathbb{R}^{N\times p}$ is the regressor matrix built from pre- and postsynaptic activity. The observed updates determine $\theta$, that is, the map $\theta \mapsto \Phi\theta$ is injective, if and only if the columns $\Phi_{\cdot,1},\dots,\Phi_{\cdot,p}$ of $\Phi$ are linearly independent.
--
--   In the learning-rule pillar of the mind-upload.com program this states when experiments suffice to identify a learning rule that is linear in its parameters.
--
--   **Formalization Note** The regressor matrix is a function `Fin N → Fin p → ℝ` and linear independence is `LinearIndependent ℝ` of its columns.
-- source:
--   mind-upload.com, Theoretical Research project page, section 'A formal program for theoretical mind uploading', item T9, https://mind-upload.com/projects/theory/#formal-t9 .

import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped BigOperators

namespace MindUploadTheory
theorem linear_learning_rule_identifiable_iff (N p : Nat) (Φ : Fin N → Fin p → ℝ) :
    Function.Injective (fun θ : Fin p → ℝ => fun t : Fin N => ∑ k, Φ t k * θ k) ↔
      LinearIndependent ℝ (fun k : Fin p => fun t : Fin N => Φ t k) := by sorry
end MindUploadTheory
