-- Prove2me | Theorems.hex_19.hex_d9.Thm_ColourCodeMWD_separated_observation
-- name    : ColourCodeMWD.separated_observation
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:16:07.233642+00:00
-- url     : https://prove2.me/theorems/19d9caa5-ac7e-5b3f-b9fd-f8bfcafdc00d
-- title:
--   Observation — in a separated syndrome each error holds at most one defect, |E| ≥ |S|, and exact covers are one-to-one
-- statement:
--   Let $S$ be a separated syndrome (no two defects at distance one) of the boundary-free colour code and let $E$ be an error-set generating $S$. Then
--
--   1. every error (every triangle) contains at most one defect of $S$;
--   2. $|E| \ge |S|$;
--   3. if $E$ is an exact cover of $S$ ($|E| = |S|$), every defect of $S$ is contained in exactly one error of $E$ and every error of $E$ contains exactly one defect.
--
--   Differences from the source: none.
-- source:
--   Walters, Turner, Minimum Weight Decoding in the Colour Code is NP-hard, arXiv:2603.04234v1, Observation (Section IV A, PDF 3): exact covers of separated syndromes, p. 3

import Mathlib
import Definitions.hex_8e.hex_f5.Def_ColourCodeMWD_Lattice

set_option autoImplicit false

namespace ColourCodeMWD

open QECDecodingHardness.AllThree

/-- Walters–Turner, arXiv:2603.04234v1, Observation (Section IV A, PDF 3): exact covers of
separated syndromes, p. 3. Let `S` be a separated syndrome and `E` an error-set generating
`S`. Then (1) each error (every triangle) contains at most one defect of `S`; (2) `|E| ≥ |S|`; (3) if `E` is an
exact cover of `S`, every defect lies in exactly one error of `E` and every error of `E`
contains exactly one defect. -/
theorem separated_observation (S : Finset Point) (E : Finset Triangle)
    (hS : IsSeparated S) (hE : Generates E S) :
    (∀ t : Triangle, (triangleVertices t ∩ S).card ≤ 1) ∧
    S.card ≤ E.card ∧
    (IsExactCover E S →
      (∀ p ∈ S, incidenceCount E p = 1) ∧ ∀ t ∈ E, (triangleVertices t ∩ S).card = 1) := by sorry

end ColourCodeMWD
