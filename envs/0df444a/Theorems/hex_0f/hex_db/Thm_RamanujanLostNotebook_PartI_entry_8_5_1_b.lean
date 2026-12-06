-- Prove2me | Theorems.hex_0f.hex_db.Thm_RamanujanLostNotebook_PartI_entry_8_5_1_b
-- name    : RamanujanLostNotebook.PartI.entry_8_5_1_b
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T03:07:15.830665+00:00
-- url     : https://prove2.me/theorems/0fdb6b19-2e96-4e6d-9cb2-6d1e27ee26a0
-- title:
--   Three-term asymptotics for a difference-equation solution family
-- statement:
--   Choose any sequence phi of real constants once, independently of real lambda. There exists a common real solution family U(lambda,x) such that, whenever 1-lambda*phi_0 and 1-(lambda-1)*phi_0 are nonzero, it eventually satisfies U(lambda,x)+1/U(lambda-1,x)=1+exp(lambda*x) with U(lambda-1,x) nonzero. For every real lambda with 1-lambda*phi_0 nonzero, U(lambda,x) equals the full printed constant, linear and quadratic prefix of (8.5.3), with error o(x^2) as x tends to zero from both sides. No higher coefficient formula is asserted. Explicitly, with l=lambda,p=phi_0,f=phi_1,g=phi_2 and E=1-l*p, the prefix is c0+c1*x+c2*x^2, where c0=1-p/E; c1=(l+1)/2+[f+(l^2-1)*(1/2-2*l*p/3+l^2*p^2/4)]/E^2; c2=l*(l+1)*(l+2)/12-[g+l*(l^2-1)*(l^2-4)*(1/45-l*p/36+(l^2+1/3)*p^2/112)]/E^2-l*[f+(l^2-1)*(1-l*p/2)/6]^2/E^3. Source-proof remarks: the unnumbered polynomial on p.217 omits the final lambda^4 factor, and the printed e5 on p.221 differs from the coefficient of the stated c2*(1-lambda*phi0)^3. The statement uses the unchanged final prefix (8.5.3), whose three rational coefficient residuals are zero; it does not use these defective intermediate displays. Differs from the printed source: following the editors on pp.199,214--215, U denotes an existential difference-equation solution family, not a usual value of the divergent continued fraction (8.5.1). We make the ordinary-division locus explicit and express the three displayed terms by a two-sided o(x^2) remainder; the ellipsis is not an all-orders theorem. The solution-family and remainder quantifiers are our precise reading of the editorial interpretation, whose coefficient calculation alone is not a remainder proof. The independent pre-compile audit confirms all three displayed coefficients by extraction from actual recurrence solutions, with maximum absolute residuals 7.52e-58, 6.16e-56 and 5.05e-54 (at least 56.9 scaled digits). It also confirms the p.217 missing lambda^4 (sample residual 0.269841) and p.221 e5 defect (residual 0.185555... at phi0=.2 and 0.05 at phi0=0). These are numerical and algebraic checks, not a proof of universal family existence or the two-sided remainder.
--
--   **Discrepancy from the printed source.** Differs from the printed source: following the editors on pp.199,214--215, U denotes an existential difference-equation solution family, not a usual value of the divergent continued fraction (8.5.1). We make the ordinary-division locus explicit and express the three displayed terms by a two-sided o(x^2) remainder; the ellipsis is not an all-orders theorem. The solution-family and remainder quantifiers are our precise reading of the editorial interpretation, whose coefficient calculation alone is not a remainder proof. The independent pre-compile audit confirms all three displayed coefficients by extraction from actual recurrence solutions, with maximum absolute residuals 7.52e-58, 6.16e-56 and 5.05e-54 (at least 56.9 scaled digits). It also confirms the p.217 missing lambda^4 (sample residual 0.269841) and p.221 e5 defect (residual 0.185555... at phi0=.2 and 0.05 at phi0=0). These are numerical and algebraic checks, not a proof of universal family existence or the two-sided remainder.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 8, Entry 8.5.1, p. 214, eq. (8.5.2); (8.5.3).

import Mathlib
import Definitions.hex_95.hex_fc.Def_RamanujanLostNotebook_PartI_ch08_ch08C0
import Definitions.hex_90.hex_8e.Def_RamanujanLostNotebook_PartI_ch08_ch08C1
import Definitions.hex_d7.hex_15.Def_RamanujanLostNotebook_PartI_ch08_ch08C2
import Definitions.hex_2d.hex_86.Def_RamanujanLostNotebook_PartI_ch08_ch08Prefix

namespace RamanujanLostNotebook.PartI
theorem entry_8_5_1_b (phi : ℕ → ℝ) :
    ∃ U : ℝ → ℝ → ℝ,
      (∀ lambda : ℝ, 1 - lambda * phi 0 ≠ 0 →
        1 - (lambda - 1) * phi 0 ≠ 0 →
        ∀ᶠ x : ℝ in nhds 0,
          U (lambda - 1) x ≠ 0 ∧
          U lambda x + 1 / U (lambda - 1) x = 1 + Real.exp (lambda * x)) ∧
      (∀ lambda : ℝ, 1 - lambda * phi 0 ≠ 0 →
        Asymptotics.IsLittleO (nhds 0)
          (fun x : ℝ => U lambda x - ch08Prefix lambda phi x) (fun x : ℝ => x ^ 2)) := by sorry
end RamanujanLostNotebook.PartI
