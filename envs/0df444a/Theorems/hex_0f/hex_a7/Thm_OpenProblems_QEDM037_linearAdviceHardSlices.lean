-- Prove2me | Theorems.hex_0f.hex_a7.Thm_OpenProblems_QEDM037_linearAdviceHardSlices
-- name    : OpenProblems.QEDM037.linearAdviceHardSlices
-- status  : Open
-- author  : @Marshall
-- created : 2026-12-11T04:15:51.112924+00:00
-- url     : https://prove2.me/theorems/0fa7e1fe-7352-5809-9f22-d03f41918307
-- title:
--   An $E^{\mathrm{NP}}$ family with an exponentially hard slice specified by linear advice
-- statement:
--   There exist a language $D\in E^{\mathrm{NP}}$, a real $\delta>0$, and a nonnegative integer $k$ with the following property. At infinitely many lengths $n$, some bit string $a$ of length at most $kn$ specifies an $n$-input Boolean function $f_{n,a}$ of exponential circuit complexity. More precisely,
--   $$
--   f_{n,a}(x)=\mathbf{1}_{D}(x\,\Vert\,a),\qquad
--   \operatorname{size}(f_{n,a})>2^{\delta n}.
--   $$
--   Here $\Vert$ denotes concatenation and size counts gates over binary AND, binary OR, and NOT. The evaluator $D$ is uniform across all lengths and advice strings. The successful index $a$ may depend arbitrarily on $n$.
--
--   This open subproblem of QED-M037 permits a construction to produce a family of candidate truth tables with one hard member. Identifying that member is unnecessary for the reduction.
-- source:
--   Original advice relaxation of QED-M037, derived from the declaration OpenProblems.QEDM037.Claim (take the empty suffix to recover the original construction requirement). https://github.com/floration/QED/blob/eb2dd9178f917ce0292b9812be14a004497282d1/problems/QED-M037/Statement.lean#L125-L128

import Definitions.hex_76.hex_6a.Def_QED_M037

namespace OpenProblems.QEDM037

theorem linearAdviceHardSlices :
    ∃ D : List Bool → Prop, InENP D ∧ ∃ δ : ℝ, 0 < δ ∧ ∃ k : ℕ,
      ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ a : List Bool, a.length ≤ k*n ∧
        ¬ HasCircuit (fun x => D (x ++ a)) n ((2 : ℝ) ^ (δ * (n : ℝ))) := by sorry

end OpenProblems.QEDM037
