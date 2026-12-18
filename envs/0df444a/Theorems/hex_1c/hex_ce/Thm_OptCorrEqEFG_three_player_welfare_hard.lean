-- Prove2me | Theorems.hex_1c.hex_ce.Thm_OptCorrEqEFG_three_player_welfare_hard
-- name    : OptCorrEqEFG.three_player_welfare_hard
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T20:58:56.578021+00:00
-- url     : https://prove2.me/theorems/1cce82f7-1460-5313-a17e-8ae81893b699
-- title:
--   Existential-real hardness of the three-player welfare threshold
-- statement:
--   For explicitly tabulated three-player normal-form games with rational payoffs, deciding whether there is a mixed Nash equilibrium with total expected payoff at least a given rational threshold is hard for the existential theory of the reals.
--
--   $$
--   \mathrm{ETR}\ \le_p\ \mathrm{Threshold}_{\rm welfare}(\mathrm{Nash}_3).
--   $$
--
--   This is the hardness direction of the large-total-payoff classification for three-player games.
-- source:
--   Bilò and Mavronicolas, A Catalog of ∃R-Complete Decision Problems About Nash Equilibria in Multi-Player Games, STACS 2016, Theorem 10, group II, https://doi.org/10.4230/LIPIcs.STACS.2016.17. Also Berthelsen and Hansen, https://arxiv.org/abs/2001.05196, Theorem 2, pp. 7–8.

import Definitions.hex_57.hex_b7.Def_OptCorrEqEFG_ThreePlayerTree
import Definitions.hex_b9.hex_11.Def_QuasiStrictNE_Supplement_ERComplete
open OptCorrEqEFG ApproxPolySatCH.Main.Supplement

theorem OptCorrEqEFG.three_player_welfare_hard :
    CookPvsNP.PolyReducible ETRLanguage ThreePlayer.welfareLanguage := by sorry
