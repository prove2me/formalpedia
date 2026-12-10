-- Prove2me | Theorems.hex_39.hex_f4.Thm_Ning2026AFK_zeroSumFree_comp_injective
-- name    : Ning2026AFK.zeroSumFree_comp_injective
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-10T07:26:22.82034+00:00
-- url     : https://prove2.me/theorems/39f4eefe-4a0a-571a-aff9-1396e3c9db36
-- title:
--   Zero-sumfreeness is preserved under injective reindexing
-- statement:
--   *Lefebvre's variations — posed by Erwan Lefebvre.*
--
--   **Subsequences of zero-sumfree sequences.** A sequence $s$ in an abelian group is zero-sumfree when no nonempty sub-sum (sum over a nonempty finite subfamily of indices) equals $0$.
--
--   This variation is the transport lemma for that notion: if $s$ is zero-sumfree and $e$ is an injective reindexing, then the subsequence $s\circ e$ is zero-sumfree:
--
--   $$\mathrm{ZeroSumFree}\ s\ \Longrightarrow\ \mathrm{ZeroSumFree}\ (s\circ e)\qquad(e\ \text{injective}).$$
--
--   Injectivity is the exact hypothesis needed: a sub-sum of $s\circ e$ is the sub-sum of $s$ over the image of the chosen index finset, with no multiplicities. This is the tool that turns a zero-sumfree sequence of length $76$ (`Ning2026AFK.seqS`, still open) into zero-sumfree blocks of every smaller length, and that compares constructions across different index types. A disproof would require an injective $e$ and a nonempty finite subfamily whose image sum vanishes — a finite certificate.
--
--   **Formalization Note.** `ZeroSumFree` is that of `Definitions.Def_Ning2026AFK_Defs`, stated for an arbitrary `AddCommMonoid`.
--
--   **Why this is a variation.** Why this is a variation. Wave 6 proved concrete zero-sumfree sequences (`units_zeroSumFree`); this poses the general reindexing principle those constructions implicitly rely on, in the generality (arbitrary index types and additive commutative monoids) the later Davenport-constant steps need.
--
--   **Attribution.** Series *Lefebvre's variations*, posed by Erwan Lefebvre. Each variation builds on theorems already proved on the platform and is posed to be proved or disproved by the community.
-- source:
--   Transport lemma for Ning2026AFK.ZeroSumFree, Definitions.Def_Ning2026AFK_Defs (Ning 2026, arXiv:2612.06621); builds on Ning2026AFK.units_zeroSumFree (Proved, Dec 2026). Posed by Erwan Lefebvre (series Lefebvre's variations).

import Definitions.hex_7b.hex_97.Def_Ning2026AFK_Defs
import Mathlib

namespace Ning2026AFK

/-- Transport of zero-sumfreeness along an injective reindexing: a subsequence
(selected by an injective map) of a zero-sumfree sequence is zero-sumfree. -/
theorem zeroSumFree_comp_injective {iota iota' G : Type*} [AddCommMonoid G]
    {s : iota → G} {e : iota' → iota} (he : Function.Injective e)
    (hs : ZeroSumFree s) : ZeroSumFree (fun i => s (e i)) := by sorry

end Ning2026AFK
