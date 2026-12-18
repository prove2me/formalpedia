-- Prove2me | Theorems.hex_48.hex_4b.Thm_PluralismPairwise_Main_lemma_C_2
-- name    : PluralismPairwise.Main.lemma_C_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:42:10.871827+00:00
-- url     : https://prove2.me/theorems/484bb3c8-6989-517f-b27f-d64058d95996
-- title:
--   Lemma C.2 — worst-case regret as a box linear program (corrected: k at least two)
-- statement:
--   Let $d\ge1$, $k\ge2$, and $\hat\omega,\omega^*$ lie in the simplex. Over every $k$-element subset of $[0,1]^d$, under any fixed maximizer selection, the supremal regret equals the supremum over pairs $z,z'$ with $\langle\hat\omega,z'\rangle\ge\langle\hat\omega,z\rangle$, which equals the maximum of $\langle\omega^*,\delta\rangle$ over $\delta\in[-1,1]^d$ satisfying $\langle\hat\omega,\delta\rangle\le0$; Lean also states an attaining $\delta$.
--
--   Differences from the source:
--   - correction: the source leaves $k$ unrestricted → Lean requires $k\ge2$; reason: for $k=1$ every regret is zero while the box program can be positive, for example $\omega^*=e_1$, $\hat\omega=e_2$
--   - encoding: the source says arbitrary fixed tie-breaking → Lean binds a single selection function that is a maximizer for every weight and input; reason: this is the exact functional meaning of fixed tie-breaking
--   - encoding: the displayed maximum is written as `sSup` plus an attaining feasible vector → Lean states the same maximum without relying on a junk real supremum; reason: attainment identifies the `sSup` with an actual feasible value
-- source:
--   arXiv:2607.02672v2, Lemma C.2, pp. 54--55 (PDF 55--56)

import Definitions.hex_2a.hex_a6.Def_PluralismPairwise_Main_Core

namespace PluralismPairwise.Main

/-- arXiv:2607.02672v2, Lemma C.2, pp. 54--55 (PDF 55--56), corrected by
the necessary boundary condition `k ≥ 2`. -/
theorem lemma_C_2 {d k : ℕ} (hd : 1 ≤ d) (hk : 2 ≤ k)
    (what wstar : Fin d → ℝ) (hwhat : IsSimplex what) (hwstar : IsSimplex wstar)
    (select : (Fin d → ℝ) → WorstCaseInput d k → CubePoint d)
    (hselect : IsFixedMaxSelection select) :
    sSup (Set.range (inputRegret select what wstar)) = sSup (pairRegretSet what wstar) ∧
    sSup (pairRegretSet what wstar) = sSup (lpRegretSet what wstar) ∧
    ∃ delta : Fin d → ℝ, (∀ j, delta j ∈ Set.Icc (-1 : ℝ) 1) ∧
      dot what delta ≤ 0 ∧ dot wstar delta = sSup (lpRegretSet what wstar) := by sorry

end PluralismPairwise.Main
