-- Prove2me | Theorems.hex_10.hex_a5.Thm_RamanujanLostNotebook_PartI_entry_4_4_2_i
-- name    : RamanujanLostNotebook.PartI.entry_4_4_2_i
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T12:02:27.145992+00:00
-- url     : https://prove2.me/theorems/10a5acab-178d-46cb-b226-674e4c99dee1
-- title:
--   Product-weighted G(q) as a Lambert series
-- statement:
--   Let G(q)=∑_{n≥0}q^{n²}/∏_{k=1}^n(1−q^k) and H(q)=∑_{n≥0}q^{n²+n}/∏_{k=1}^n(1−q^k), with empty products equal to 1. Write L_{m,i,j}(q)=∑_{n∈ℤ}q^{in}/(1−q^{mn+j}), and K_j(q,n)=q^{5n²+2jn}(1+q^{5n+j})/(1−q^{5n+j}). For complex 0<|q|<1, L_{10,4,1}(q)=(q⁵;q⁵)_∞²G(q). The displayed series converges absolutely; G and H are nonzero. Differs from the printed source: The printed chapter disk includes q=0; we require q≠0 for the negative integer powers in the bilateral Lambert series. This domain restriction is ours; no value obtained by totalized division at zero is asserted. The proof on p.120 uses j=1/2 or3/2 in Lemma 4.4.2, beyond that lemma’s printed integer quantifier. These two identities are retained; their stated series are checked directly and their product formulas follow by specializing1ψ1 at baseq^10. This revision independently recomputed the stated expression at 60 digits, including complex q=.3+.4i and q=.55,.65, with maximum residual 3.11150763893e-61; finite numerical evidence, not a proof.
--
--   **Discrepancy from the printed source.** The printed chapter disk includes q=0; we require q≠0 for the negative integer powers in the bilateral Lambert series. This domain restriction is ours; no value obtained by totalized division at zero is asserted. The proof on p.120 uses j=1/2 or3/2 in Lemma 4.4.2, beyond that lemma’s printed integer quantifier. These two identities are retained; their stated series are checked directly and their product formulas follow by specializing1ψ1 at baseq^10. This revision independently recomputed the stated expression at 60 digits, including complex q=.3+.4i and q=.55,.65, with maximum residual 3.11150763893e-61; finite numerical evidence, not a proof.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 4, Entry 4.4.2, p. 119, eq. (4.4.15).

import Mathlib
import Definitions.hex_b4.hex_d2.Def_RamanujanLostNotebook_PartI_ch04_ch04LambertTerm
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_4d.hex_d2.Def_RamanujanLostNotebook_PartI_shared_rrG
import Definitions.hex_3e.hex_0d.Def_RamanujanLostNotebook_PartI_shared_rrH

namespace RamanujanLostNotebook.PartI
theorem entry_4_4_2_i (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    rrG q ≠ 0 ∧ rrH q ≠ 0 ∧
    HasSum (ch04LambertTerm 10 4 1 q) (eulerF (q ^ 5) ^ 2 * (rrG q)) := by sorry
end RamanujanLostNotebook.PartI
