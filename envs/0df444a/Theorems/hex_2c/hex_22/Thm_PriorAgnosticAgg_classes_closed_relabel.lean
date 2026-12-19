-- Prove2me | Theorems.hex_2c.hex_22.Thm_PriorAgnosticAgg_classes_closed_relabel
-- name    : PriorAgnosticAgg.classes_closed_relabel
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T15:01:48.237514+00:00
-- url     : https://prove2.me/theorems/2c2289d4-4465-5b2f-9e21-0117f8e31920
-- title:
--   CI and Blackwell-ordered classes are closed under relabelling experts and states
-- statement:
--   The classes of information structures studied in the paper are closed under both relabellings:
--   1. if $\pi$ is conditionally independent, so are the expert-exchanged instance $\pi^{\rightleftarrows}$ and the state-mirrored instance $\pi^{*}$;
--   2. if $\pi$ is Blackwell-ordered (one expert's signal is sufficient for both signals), so are $\pi^{\rightleftarrows}$ and $\pi^{*}$.
--
--   The class of all information structures is trivially closed, so every class considered in the paper admits the two symmetries.
-- source:
--   arXiv:2604.24517v2, Section 2 (pp. 6-7: instances, reports x_i = E[theta|s_i], f^Bayes, regret L(f|Theta,pi), Reg_Pi[f]); Definition 3.1 (p. 8, symmetric log-odds aggregator f_alpha)

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Definitions.hex_43.hex_2d.Def_PriorAgnosticAgg_SymInst

universe u
open MeasureTheory Set

namespace PriorAgnosticAgg
theorem classes_closed_relabel :
    (∀ I : Instance.{u}, I.IsCI → (swapInst I).IsCI ∧ (flipInst I).IsCI) ∧
    (∀ I : Instance.{u}, I.IsBlackwellOrdered →
      (swapInst I).IsBlackwellOrdered ∧ (flipInst I).IsBlackwellOrdered) := by sorry
end PriorAgnosticAgg
