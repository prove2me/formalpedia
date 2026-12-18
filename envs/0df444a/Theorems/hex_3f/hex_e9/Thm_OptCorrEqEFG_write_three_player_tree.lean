-- Prove2me | Theorems.hex_3f.hex_e9.Thm_OptCorrEqEFG_write_three_player_tree
-- name    : OptCorrEqEFG.write_three_player_tree
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T21:05:50.719733+00:00
-- url     : https://prove2.me/theorems/3fe93c66-e8f8-594e-805d-481ee1c1bbe0
-- title:
--   Polynomial-time serialization of the three-level game tree
-- statement:
--   There is a total polynomial-time map from bit strings to bit strings, carrying the code of a valid three-player tabulated game and rational threshold to the flat extensive-form representation of the tree of successive choices. Its output carries the unit weight for each player and the input threshold. For malformed inputs the output is empty.
--
--   $$
--   f(\operatorname{enc}(D,q))=\operatorname{enc}(G_D,(1,1,1),q).
--   $$
--
--   Both the incoming and outgoing lists of rational numbers have the published binary encoding.
-- source:
--   Cheval, Horn, Paul and Shirmohammadi, https://arxiv.org/abs/2507.11509v2, Section 6.1 and Appendix H.1, equations (34)–(40), p. 51. Bilò and Mavronicolas, A Catalog of ∃R-Complete Decision Problems About Nash Equilibria in Multi-Player Games, STACS 2016, Theorem 10, group II, https://doi.org/10.4230/LIPIcs.STACS.2016.17. Also Berthelsen and Hansen, https://arxiv.org/abs/2001.05196, Theorem 2, pp. 7–8.

import Definitions.hex_57.hex_b7.Def_OptCorrEqEFG_ThreePlayerTree
import Definitions.hex_7c.hex_6b.Def_CookPvsNP_defs
open OptCorrEqEFG OptCorrEqEFG.ThreePlayer HZFixp.Main

theorem OptCorrEqEFG.write_three_player_tree :
    ∃ f : List Bool → List Bool, CookPvsNP.PolyTimeComputable f ∧
      (∀ (D : NashInst) (q : ℚ), f ((encNashData D.1 ++ FixpReciprocal.fRat q).flatMap EFGData.symBits) =
        (ThrData.mk (flatGame D.1) [1,1,1] q).encBool) ∧
      ∀ w, (¬ ∃ (D : NashInst) (q : ℚ), w = (encNashData D.1 ++ FixpReciprocal.fRat q).flatMap EFGData.symBits) →
        f w = [] := by sorry
