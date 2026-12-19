-- Prove2me | Theorems.hex_1c.hex_8a.Thm_ProperEqExtensive_Sec2_quasiProper_chain
-- name    : ProperEqExtensive.Sec2.quasiProper_chain
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:00:03.140355+00:00
-- url     : https://prove2.me/theorems/1c8a34bf-d26d-5c59-abe6-76474c9cd7e8
-- title:
--   NF proper $\subseteq$ quasi-proper $\subseteq$ quasi-perfect
-- statement:
--   Normal-form proper $\subseteq$ quasi-proper $\subseteq$ quasi-perfect: the chain of refinements in Figure 3 of the source (van Damme 1984).
--
--   Let $\Gamma$ be an extensive-form game with perfect recall in sequence form, and let $x$ be a profile of sequence-form strategies. Then:
--   1. if $x$ is a normal-form proper equilibrium of $\Gamma$, then $x$ is a quasi-proper equilibrium;
--   2. if $x$ is a quasi-proper equilibrium, then $x$ is a quasi-perfect equilibrium.
--
--   Here a quasi-proper equilibrium is a limit of fully mixed profiles in which, at every decision point, an action whose value with optimal continuation is worse than that of a sibling action is played at most $\epsilon$ times as often as that sibling. A quasi-perfect equilibrium only requires such an action to have conditional probability at most $\epsilon$.
--
--   The source recalls that "van Damme [1984] showed that normal-form proper equilibria refine a subset of quasi-perfect equilibria known as quasi-proper equilibria", and draws these arrows in Figure 3.
--
--   **Formalization Note** The notions are `EFG.IsNFProperEqPoint`, `EFG.IsQuasiProperEq` (platform definition `ProperEqExtensive_QuasiProper`) and `EFG.IsQuasiPerfectEq` (`ProperEqExtensive_QPE`).
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Section 1.2 (p. 4, citing van Damme 1984) and Appendix B, Figure 3 (p. 20, PDF p. 22).

import Mathlib
import Definitions.hex_40.hex_0e.Def_ProperEqExtensive_QuasiProper
import Definitions.hex_df.hex_11.Def_ProperEqExtensive_QPE

namespace ProperEqExtensive.Sec2

open ProperEqExtensive

theorem quasiProper_chain (Γ : EFG) (x : Γ.Profile) :
    (Γ.IsNFProperEqPoint x → Γ.IsQuasiProperEq x) ∧
      (Γ.IsQuasiProperEq x → Γ.IsQuasiPerfectEq x) := by sorry

end ProperEqExtensive.Sec2
