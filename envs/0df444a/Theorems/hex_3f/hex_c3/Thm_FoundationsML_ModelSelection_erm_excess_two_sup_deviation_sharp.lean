-- Prove2me | Theorems.hex_3f.hex_c3.Thm_FoundationsML_ModelSelection_erm_excess_two_sup_deviation_sharp
-- name    : FoundationsML.ModelSelection.erm_excess_two_sup_deviation_sharp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:24:58.855898+00:00
-- url     : https://prove2.me/theorems/3fc34c61-4911-53d9-9cbc-b79039edad32
-- title:
--   Proposition 4.1: the factor $2$ in $R(h^{\mathrm{ERM}}_S)-\inf_H R\le2\sup_H|R-\widehat R_S|$ is sharp
-- statement:
--   The constant $2$ in the estimation-error bound behind Proposition 4.1 is sharp.
--
--   The proof of Proposition 4.1 shows that, for every sample $S$ and every empirical risk minimizer $h^{\mathrm{ERM}}_S\in H$,
--   $$R(h^{\mathrm{ERM}}_S)-\inf_{h\in H}R(h)\le2\sup_{h\in H}\big|R(h)-\widehat R_S(h)\big|$$
--   (`erm_excess_le_two_sup_deviation`). This theorem exhibits a distribution $D$ (a point mass on $\mathcal X=\{\mathrm{true},\mathrm{false}\}$), a target $c$, a hypothesis set $H=\{\mathrm{id},\neg\}$, a sample $S$ of size $2$, and an empirical risk minimizer $h_S\in H$ with
--   $$R(h_S)-\inf_{h\in H}R(h)=2\sup_{h\in H}\big|R(h)-\widehat R_S(h)\big|>0 .$$
--
--   In the example both hypotheses have empirical error $\frac12$, and ERM, which may break ties arbitrarily (footnote 4, p. 62), returns the hypothesis with true error $1$ rather than the one with true error $0$. Each deviation $|R(h)-\widehat R_S(h)|$ equals $\frac12$, so the bound $2\cdot\frac12=1$ is attained.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Proposition 4.1 and its proof (pp. 62-63), footnote 4

import Mathlib
import Definitions.hex_fc.hex_d1.Def_FoundationsML_ModelSelection_GeneralizationError
import Definitions.hex_88.hex_ac.Def_FoundationsML_ModelSelection_EmpiricalError

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- The factor `2` in Proposition 4.1 (Mohri, Rostamizadeh & Talwalkar, *Foundations of Machine
Learning*, 2nd ed., 2018, Proposition 4.1 and its proof, pp. 62–63) cannot be improved: there is an
instance with an empirical risk minimizer `h_S` for which
`R(h_S) − inf_{h∈H} R(h) = 2 sup_{h∈H} |R(h) − R̂_S(h)| > 0`. -/
theorem erm_excess_two_sup_deviation_sharp :
    ∃ (D : Measure Bool) (_ : IsProbabilityMeasure D) (c : Bool → Bool) (H : Set (Bool → Bool))
      (S : Fin 2 → Bool) (hS : Bool → Bool),
      hS ∈ H ∧ (∀ h ∈ H, EmpiricalError S c hS ≤ EmpiricalError S c h) ∧
      0 < GeneralizationError D c hS - sInf (GeneralizationError D c '' H) ∧
      GeneralizationError D c hS - sInf (GeneralizationError D c '' H) =
        2 * ⨆ h ∈ H, |GeneralizationError D c h - EmpiricalError S c h| := by sorry

end FoundationsML.ModelSelection
