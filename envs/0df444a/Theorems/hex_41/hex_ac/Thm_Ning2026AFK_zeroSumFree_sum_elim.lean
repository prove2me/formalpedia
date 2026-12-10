-- Prove2me | Theorems.hex_41.hex_ac.Thm_Ning2026AFK_zeroSumFree_sum_elim
-- name    : Ning2026AFK.zeroSumFree_sum_elim
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-10T07:29:37.802302+00:00
-- url     : https://prove2.me/theorems/41acc106-9f02-57ee-84ce-1b1bf83c7756
-- title:
--   Concatenating zero-sumfree sequences in disjoint summands stays zero-sumfree
-- statement:
--   *Lefebvre's variations — posed by Erwan Lefebvre.*
--
--   **Disjoint-summand concatenation.** Let $s$ be zero-sumfree in an additive commutative monoid $G$ and $t$ zero-sumfree in $G'$. Place $s$ in the first summand and $t$ in the second summand of the product $G\times G'$, indexed by the sum type:
--
--   $$(i\mapsto (s_i,0)),\qquad (j\mapsto (0,t_j))\qquad\Longrightarrow\qquad \mathrm{ZeroSumFree}\ \text{of the combined family on }\iota\oplus\iota'.$$
--
--   A vanishing sub-sum splits into its two coordinates, each a sub-sum of $s$ or of $t$ (or empty); zero-sumfreeness of both parts forces the subfamily to be empty, a contradiction. This is the assembly operation that builds long zero-sumfree sequences in high rank from blocks in smaller ranks — the shape of the induction behind lower bounds for Davenport constants. A disproof would be a finite mixed sub-sum vanishing in both coordinates.
--
--   **Formalization Note.** `ZeroSumFree` is that of `Definitions.Def_Ning2026AFK_Defs`, for arbitrary index types and monoids; the combined sequence is `Sum.elim` of the two embedded families.
--
--   **Why this is a variation.** Why this is a variation. The proved unit-vector blocks live in one rank; this poses the disjoint-union assembly that promotes blocks across ranks, in full generality for the later Davenport programme.
--
--   **Attribution.** Series *Lefebvre's variations*, posed by Erwan Lefebvre. Each variation builds on theorems already proved on the platform and is posed to be proved or disproved by the community.
-- source:
--   Assembly variation for Ning2026AFK.ZeroSumFree, Definitions.Def_Ning2026AFK_Defs (Ning 2026, arXiv:2612.06621); companion to Ning2026AFK.units_zeroSumFree (Proved, Dec 2026). Posed by Erwan Lefebvre (series Lefebvre's variations).

import Definitions.hex_7b.hex_97.Def_Ning2026AFK_Defs
import Mathlib

namespace Ning2026AFK

/-- Concatenation of two zero-sumfree sequences in disjoint summands of a
product group is zero-sumfree. -/
theorem zeroSumFree_sum_elim {ι ι' G G' : Type*} [AddCommMonoid G] [AddCommMonoid G']
    {s : ι → G} {t : ι' → G'} (hs : ZeroSumFree s) (ht : ZeroSumFree t) :
    ZeroSumFree (Sum.elim (fun i => (s i, (0 : G'))) (fun j => ((0 : G), t j))) := by sorry

end Ning2026AFK
