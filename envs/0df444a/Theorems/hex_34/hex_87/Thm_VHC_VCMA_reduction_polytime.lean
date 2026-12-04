-- Prove2me | Theorems.hex_34.hex_87.Thm_VHC_VCMA_reduction_polytime
-- name    : VHC.VCMA.reduction_polytime
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-30T20:27:40.039455+00:00
-- url     : https://prove2.me/theorems/3487fb60-fb3f-55ec-a6cc-de33e084cec2
-- title:
--   The Vertex-Cover-Member-Add construction is polynomial-time on codes
-- statement:
--   There is a function $f$ from strings over the QSAT$_2$ alphabet to strings over the alphabet `VHC.Sym` that is polynomial-time computable in Cook's Turing machine model (`CookPvsNP.PolyTimeComputable`) such that $f(\mathrm{enc}(\varphi)) = \mathrm{code}(\texttt{inst}(\varphi))$ for every DNF formula $\varphi$, and $f(s)$ is the empty string whenever $s$ codes no formula. Every vertex of $\texttt{inst}(\varphi)$ is a nested `Nat.pair` of numbers at most the input length, so its unary code has polynomial length.
-- source:
--   Fitzsimmons, Hemaspaandra, Hoover, Narváez, Very Hard Electoral Control Problems, AAAI 2019, https://arxiv.org/abs/1811.05438, Section 3, Theorem 3 (Vertex-Cover-Member-Add is Σ2p-complete) and its proof

import Definitions.hex_52.hex_31.Def_VHC_VCMA

namespace VHC.VCMA
open BudgetCoreExchange

/-- The construction is computable in polynomial time on codes: some polynomial-time `f` maps
the code of every DNF formula `ϕ` to the code of `inst ϕ`, and every string that codes no
formula to the empty string. -/
theorem reduction_polytime :
    ∃ f : List QSym → List Sym, CookPvsNP.PolyTimeComputable f ∧
      (∀ ϕ : DNF, f ϕ.encode = Code.code (inst ϕ)) ∧
      ∀ s : List QSym, (∀ ϕ : DNF, s ≠ ϕ.encode) → f s = [] := by sorry

end VHC.VCMA
