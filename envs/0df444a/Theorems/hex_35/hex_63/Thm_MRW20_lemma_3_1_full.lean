-- Prove2me | Theorems.hex_35.hex_63.Thm_MRW20_lemma_3_1_full
-- name    : MRW20.lemma_3_1_full
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-13T22:20:37.002874+00:00
-- url     : https://prove2.me/theorems/35633026-419e-4dd4-9812-51045b968ee4
-- title:
--   Lemma 3.1, repaired full form: pump or a conflict in the workspace
-- statement:
--   Let $\mathcal T=(T,\sigma,1)$, a producible path $P$ and a shield
--   $(i,j,k)$ for $P$ be as in Lemma 3.1, with cut $c$ and workspace $C$ (Definition 8). Then either $P$ is
--   pumpable with pumping vector $\overrightarrow{P_iP_j}$, or there is a finite sequence of tiles $Q$ such
--   that (a) the embedding of $Q$ (its tile centres and the unit segments joining consecutive ones) lies on
--   the closed workspace side of the cut $c$; (b) $P_0P_1\cdots P_iQ$ is a producible path; and (c) some tile
--   of $Q$ sits at the position of some $P_r$ with $i<r\le k$ and has a tile type different from that of
--   $P_r$.
--
--   The printed lemma states "pumpable with vector $\overrightarrow{P_iP_j}$, or fragile; moreover, if
--   fragile, a conflicting path $Q$ in the workspace exists". The "moreover" implication is false (S43); this
--   theorem is its true replacement: one of the two conclusions always holds, and the second one is the
--   printed workspace witness. Alternative (c) makes $P$ fragile, so `lemma_3_1` follows.
--
--   *Formalization Note.* "Entirely contained in the workspace" is read as: every embedding point of $Q$ is on
--   the closed right side of the cut, the same edge-aware closed-region encoding as Claim 3.13. Errata S43
--   (counterexample: a four-type system whose path is both pumpable with the shield vector and fragile, with
--   no workspace witness) is why the implication form is not stated. Visibility and anchoring as in
--   `lemma_3_1`.
-- source:
--   P.-É. Meunier, D. Regnault, D. Woods, The program-size complexity of self-assembled paths, STOC 2020, https://arxiv.org/abs/2002.04012, Lemma 3.1 including its "Moreover" sentence, repaired (Section 3; Definition 8). Lean source: github.com/xiangyazi24/tile at commit 6908db9385738a95b98fe98a5c1a4536b898e1aa, Tile.MRW20.lemma_3_1_full (Tile/MRW20/Headline.lean).

import Definitions.hex_8a.hex_66.Def_Tile_ATAM_System
import Definitions.hex_a4.hex_e4.Def_Tile_ATAM_Paths_Typed
import Definitions.hex_17.hex_b3.Def_Tile_MRW20_Visibility
import Definitions.hex_b4.hex_d2.Def_Tile_MRW20_Shield
import Definitions.hex_53.hex_33.Def_Tile_MRW20_Definitions
import Definitions.hex_b5.hex_db.Def_Tile_ATAM_Glue
import Definitions.hex_c3.hex_fc.Def_Tile_MRW20_RouteRegion
import Definitions.hex_a3.hex_ca.Def_Tile_ATAM_Paths_Anchored
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace MRW20
theorem lemma_3_1_full.{u} {Label : Type u} [DecidableEq Label] :
    ∀ (S : Tile.ATAM.System 2 Label), S.TemperatureOne →
      ∀ (P : Tile.ATAM.Paths.TypedPath 2 S.glue.interactionLaw), Tile.MRW20.ProduciblePath S P →
        ∀ (i j k : ℕ) (h : Tile.MRW20.IsShield S P i j k),
          (∃ (p q : ℕ) (hpq : p < q) (hq : q < P.nodes.length),
              Tile.MRW20.PumpsAt S P p q hpq hq ∧
                Tile.MRW20.pathPos P q - Tile.MRW20.pathPos P p =
                  Tile.MRW20.pathPos P j - Tile.MRW20.pathPos P i) ∨
            ∃ Q : Tile.ATAM.Paths.TypedWord 2 (Tile.ATAM.GluePort Label),
              (∀ x, Tile.MRW20.Route.EmbPt (Tile.ATAM.Paths.TypedWord.positions Q) x →
                  h.cut.ClosedRight x) ∧
              ∃ (parent : Tile.ATAM.Paths.Node 2 (Tile.ATAM.GluePort Label))
                (W : Tile.ATAM.Paths.TypedPath 2 S.glue.interactionLaw),
                Tile.ATAM.Paths.SeedAnchored S parent W ∧
                W.nodes = P.nodes.take (i + 1) ++ Q ∧
                ∃ z ∈ Q, ∃ r, i + 1 ≤ r ∧ r ≤ k ∧
                  z.1 = Tile.MRW20.pathPos P r ∧ z.2 ≠ (Tile.MRW20.pathNode P r).2 := by sorry
end MRW20
