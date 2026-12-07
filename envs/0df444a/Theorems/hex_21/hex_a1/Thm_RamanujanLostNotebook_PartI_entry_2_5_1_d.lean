-- Prove2me | Theorems.hex_21.hex_a1.Thm_RamanujanLostNotebook_PartI_entry_2_5_1_d
-- name    : RamanujanLostNotebook.PartI.entry_2_5_1_d
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T09:37:28.923398+00:00
-- url     : https://prove2.me/theorems/21a10399-36cb-412b-99db-3878f353eda9
-- title:
--   Real quadratic branch for the theta ratio
-- statement:
--   Define (a;q)_j=prod_{0<=k<j}(1-a*q^k); (a;q)_infinity=prod_{k>=0}(1-a*q^k); phi(q)=sum_{j in Z}q^(j^2); F(q)=(q;q)_infinity, representing the book f(-q); chi(q)=(-q;q^2)_infinity; t1(z)=exp(z/6)*chi(-exp(z))/chi(-exp(5*z)); s1(z)=phi(-exp(z))/phi(-exp(5*z)); Branch 1(q)=+1 for q<=exp(-pi*sqrt(2/5)) and -1 otherwise. All sums and products are on the indicated convergent domains. Real quadratic branch for the theta ratio. Entry 2.5.1, component d, printed p.76 / one-based PDF p.86.
--   Domain/quantifiers: (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1).
--   Assertion (with the definitions above): let t : ℝ := (ch02T1 (((Real.log q : ℝ) : ℂ))).re; let s : ℝ := (ch02S1 (((Real.log q : ℝ) : ℂ))).re; (thetaPhi ((-Complex.exp ((5 * ((Real.log q : ℝ) : ℂ)))))) ≠ 0 ∧ (thetaChi ((-Complex.exp ((5 * ((Real.log q : ℝ) : ℂ)))))) ≠ 0 ∧ 0 ≤ ((((1 + (t ^ 6)) ^ 2) - (20 * (t ^ 6)))) ∧ (s ^ 2) = (((1 + (t ^ 6)) + (ch02Branch1 (q) * Real.sqrt ((((1 + (t ^ 6)) ^ 2) - (20 * (t ^ 6)))))) / 2) . Differs from the printed source: the positive radical branch is multiplied by +1 for q<=exp(-pi*sqrt(2/5)) and by -1 above it, throughout 0<q<1. The fixed printed sign fails at q=0.5 (s1^2=0.0166923537836764443 versus 0.986601386092347360). This branch correction is ours, supported by numerical evidence, not a proof; complex radical continuation is not asserted. Differs from the printed source: the book uses component (iv) in place of the manuscript alternative displayed as (2.5.2), reporting a slight misprint on p.76 without specifying the original erroneous glyph. We represent their common quadratic assertion once; that editorial change of form is separate from our branch correction. Differs from the printed source: this is the corrected real corollary of the separately recorded complex algebraic statement entry_2_5_1_d_complex, with the real root or branch selection stated here. The companion records a complex algebraic consequence on Re(z)<0; it does not restore the printed root selection; the real branch selection separately requires proof. At q=0.5 the audit confirms s1^2=0.0166923537836764443 against the fixed printed branch 0.986601386092347360. Audit and author checks are numerical evidence, not a proof. The independent pre-compile audit confirms the six fixed-sign failures and the proposed real repairs on R9; for this formula its worst printed scaled residual is 1.000 and its corrected residual is 7.84e-81 (80 agreeing digits). Third-reviewer adjudication refuted the general printed root formula with fresh 50-digit counterexamples and confirmed our interpretation. A fixed nonnegative or principal-root counterexample does not refute a formal germ or a coherently continued root.
--
--   **Discrepancy from the printed source.** Differs from the printed source: the positive radical branch is multiplied by +1 for q<=exp(-pi*sqrt(2/5)) and by -1 above it, throughout 0<q<1. The fixed printed sign fails at q=0.5 (s1^2=0.0166923537836764443 versus 0.986601386092347360). This branch correction is ours, supported by numerical evidence, not a proof; complex radical continuation is not asserted. Differs from the printed source: the book uses component (iv) in place of the manuscript alternative displayed as (2.5.2), reporting a slight misprint on p.76 without specifying the original erroneous glyph. We represent their common quadratic assertion once; that editorial change of form is separate from our branch correction. Differs from the printed source: this is the corrected real corollary of the separately recorded complex algebraic statement entry_2_5_1_d_complex, with the real root or branch selection stated here. The companion records a complex algebraic consequence on Re(z)<0; it does not restore the printed root selection; the real branch selection separately requires proof. At q=0.5 the audit confirms s1^2=0.0166923537836764443 against the fixed printed branch 0.986601386092347360. Audit and author checks are numerical evidence, not a proof. The independent pre-compile audit confirms the six fixed-sign failures and the proposed real repairs on R9; for this formula its worst printed scaled residual is 1.000 and its corrected residual is 7.84e-81 (80 agreeing digits). Third-reviewer adjudication refuted the general printed root formula with fresh 50-digit counterexamples and confirmed our interpretation. A fixed nonnegative or principal-root counterexample does not refute a formal germ or a coherently continued root.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 2, Entry 2.5.1, p. 76.

import Mathlib
import Definitions.hex_38.hex_df.Def_RamanujanLostNotebook_PartI_ch02_ch02Branch1
import Definitions.hex_a2.hex_e0.Def_RamanujanLostNotebook_PartI_ch02_ch02S1
import Definitions.hex_44.hex_7f.Def_RamanujanLostNotebook_PartI_ch02_ch02T1
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_19.hex_3a.Def_RamanujanLostNotebook_PartI_shared_thetaChi
import Definitions.hex_cb.hex_ee.Def_RamanujanLostNotebook_PartI_shared_thetaPhi

namespace RamanujanLostNotebook.PartI
theorem entry_2_5_1_d (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    let t : ℝ := (ch02T1 (((Real.log q : ℝ) : ℂ))).re;
    let s : ℝ := (ch02S1 (((Real.log q : ℝ) : ℂ))).re;
    (thetaPhi ((-Complex.exp ((5 * ((Real.log q : ℝ) : ℂ)))))) ≠ 0 ∧
    (thetaChi ((-Complex.exp ((5 * ((Real.log q : ℝ) : ℂ)))))) ≠ 0 ∧
    0 ≤ ((((1 + (t ^ 6)) ^ 2) - (20 * (t ^ 6)))) ∧
    (s ^ 2) =
      (((1 + (t ^ 6)) + (ch02Branch1 (q) * Real.sqrt ((((1 + (t ^ 6)) ^ 2) - (20 * (t ^ 6)))))) / 2) := by sorry
end RamanujanLostNotebook.PartI
